//! Typed syscall ABIs, following cairo-lang-sierra 2.19.6 extensions/modules/starknet.
//! The selector is a protocol constant. Cell counts and gas follow from resolved
//! types. No debug name or invocation operand determines the syscall layout.

use super::{GenericArg, Kind, Libfunc, Spec, Specializer, TypeId, UintWidth, user_type};

#[derive(Clone, Copy)]
enum Abi {
    Felt,
    Domain,
    Block,
    Address,
    Storage,
    Hash,
    Span,
    Flag,
    Wide,
    Info(u8),
    Point(bool),
    OptionalPoint(bool),
    State,
    Block512,
}

type Call = (&'static str, &'static [Abi], &'static [Abi]);

fn call(name: &str) -> Option<Call> {
    use Abi::{
        Address, Block, Block512, Domain, Felt, Flag, Hash, Info, OptionalPoint, Point, Span,
        State, Storage, Wide,
    };
    Some(match name {
        "call_contract_syscall" => ("CallContract", &[Address, Felt, Span], &[Span]),
        "library_call_syscall" => ("LibraryCall", &[Hash, Felt, Span], &[Span]),
        "meta_tx_v0_syscall" => ("MetaTxV0", &[Address, Felt, Span, Span], &[Span]),
        "deploy_syscall" => ("Deploy", &[Hash, Felt, Span, Flag], &[Address, Span]),
        "get_class_hash_at_syscall" => ("GetClassHashAt", &[Address], &[Hash]),
        "replace_class_syscall" => ("ReplaceClass", &[Hash], &[]),
        "get_block_hash_syscall" => ("GetBlockHash", &[Block], &[Felt]),
        "emit_event_syscall" => ("EmitEvent", &[Span, Span], &[]),
        "send_message_to_l1_syscall" => ("SendMessageToL1", &[Felt, Span], &[]),
        "storage_read_syscall" => ("StorageRead", &[Domain, Storage], &[Felt]),
        "storage_write_syscall" => ("StorageWrite", &[Domain, Storage, Felt], &[]),
        "get_execution_info_syscall" => ("GetExecutionInfo", &[], &[Info(1)]),
        "get_execution_info_v2_syscall" => ("GetExecutionInfo", &[], &[Info(2)]),
        "get_execution_info_v3_syscall" => ("GetExecutionInfo", &[], &[Info(3)]),
        "sha512_process_block_syscall" => ("Sha512ProcessBlock", &[State, Block512], &[State]),
        "secp256k1_new_syscall" => ("Secp256k1New", &[Wide, Wide], &[OptionalPoint(false)]),
        "secp256k1_get_point_from_x_syscall" => {
            ("Secp256k1GetPointFromX", &[Wide, Flag], &[OptionalPoint(false)])
        }
        "secp256k1_get_xy_syscall" => ("Secp256k1GetXy", &[Point(false)], &[Wide, Wide]),
        "secp256k1_add_syscall" => ("Secp256k1Add", &[Point(false), Point(false)], &[Point(false)]),
        "secp256k1_mul_syscall" => ("Secp256k1Mul", &[Point(false), Wide], &[Point(false)]),
        "secp256r1_new_syscall" => ("Secp256r1New", &[Wide, Wide], &[OptionalPoint(true)]),
        "secp256r1_get_point_from_x_syscall" => {
            ("Secp256r1GetPointFromX", &[Wide, Flag], &[OptionalPoint(true)])
        }
        "secp256r1_get_xy_syscall" => ("Secp256r1GetXy", &[Point(true)], &[Wide, Wide]),
        "secp256r1_add_syscall" => ("Secp256r1Add", &[Point(true), Point(true)], &[Point(true)]),
        "secp256r1_mul_syscall" => ("Secp256r1Mul", &[Point(true), Wide], &[Point(true)]),
        _ => return None,
    })
}

pub(super) fn supports(name: &str) -> bool {
    call(name).is_some()
}

impl Specializer<'_> {
    pub(super) fn system_call(&self) -> Option<Spec<Libfunc>> {
        call(self.generic()).map(|(selector, ins, outs)| {
            self.no_args()?;
            let layout = |args: &[Abi]| -> Spec<(Vec<TypeId>, Vec<usize>)> {
                args.iter()
                    .map(|arg| {
                        let ty = self.abi(*arg)?;
                        let Some(width) = self.r.type_size(ty) else {
                            return self.bad("unsized syscall type");
                        };
                        Ok((ty, width))
                    })
                    .collect()
            };
            let (input, widths) = layout(ins)?;
            let (output, returns) = layout(outs)?;
            let Ok(cost) = i64::try_from(widths.iter().sum::<usize>()) else {
                return self.bad("oversize syscall");
            };
            Ok(Libfunc {
                generic: self.generic().to_owned(),
                kind: Kind::Syscall(selector, widths, returns, cost),
                sig: self.syscall_sig(&input, &output)?,
            })
        })
    }

    fn record(&self, tag: [u32; 8], members: &[TypeId]) -> Spec<TypeId> {
        let mut args = vec![user_type(tag)];
        args.extend(members.iter().copied().map(GenericArg::Type));
        self.concrete("Struct", args)
    }

    pub(super) fn felt_span(&self) -> Spec<TypeId> {
        self.record(FELT_SPAN, &[self.snapshot_of(self.array_of(self.felt()?)?)?])
    }

    fn abi(&self, what: Abi) -> Spec<TypeId> {
        match what {
            Abi::Felt => self.felt(),
            Abi::Flag => self.bool_ty(),
            Abi::Domain => self.uint_of(UintWidth::U32),
            Abi::Block => self.uint_of(UintWidth::U64),
            Abi::Wide => self.u256(),
            Abi::Address => self.concrete("ContractAddress", vec![]),
            Abi::Hash => self.concrete("ClassHash", vec![]),
            Abi::Storage => self.concrete("StorageAddress", vec![]),
            Abi::Span => self.felt_span(),
            Abi::Info(v) => self.execution_info(v),
            Abi::Point(r) => {
                self.concrete(if r { "Secp256r1Point" } else { "Secp256k1Point" }, vec![])
            }
            Abi::OptionalPoint(r) => {
                let point = self.abi(Abi::Point(r))?;
                let unit = self.concrete("Struct", vec![super::tuple_user_type()])?;
                self.concrete(
                    "Enum",
                    vec![
                        user_type(if r { OPTION_R } else { OPTION_K }),
                        GenericArg::Type(point),
                        GenericArg::Type(unit),
                    ],
                )
            }
            Abi::State => self.concrete("Sha512StateHandle", vec![]),
            Abi::Block512 => self.fixed_array_box(UintWidth::U64, 16),
        }
    }

    // ExecutionInfo's versions share one runtime selector but have distinct TxInfo layouts.
    fn execution_info(&self, version: u8) -> Spec<TypeId> {
        let (tx_tag, info_tag) = match version {
            1 => (TX, INFO),
            2 => (TX2, INFO2),
            3 => (TX3, INFO3),
            _ => return self.bad("unknown execution info version"),
        };
        let u64t = self.uint_of(UintWidth::U64)?;
        let u128t = self.uint_of(UintWidth::U128)?;
        let address = self.abi(Abi::Address)?;
        let f = self.felt()?;
        let span = self.felt_span()?;
        let block = self.box_of(self.record(BLOCK, &[u64t, u64t, address])?)?;
        let mut fields = vec![f, address, u128t, span, f, f, f];
        if version > 1 {
            let bounds = self.record(BOUNDS, &[f, u64t, u128t])?;
            let limits = self.record(BOUNDS_SPAN, &[self.snapshot_of(self.array_of(bounds)?)?])?;
            let mode = self.uint_of(UintWidth::U32)?;
            fields.extend([limits, u128t, span, mode, mode, span]);
        }
        if version == 3 {
            fields.push(span);
        }
        let tx = self.box_of(self.record(tx_tag, &fields)?)?;
        self.box_of(self.record(info_tag, &[block, tx, address, address, f])?)
    }
}

// UserTypeId limbs, little endian, for the canonical 2.19.6 core type names.
// core::array::Span::<core::felt252>
const FELT_SPAN: [u32; 8] = [
    3_300_335_458,
    1_649_952_866,
    1_586_379_173,
    11_667_290,
    4_275_777_335,
    629_657_412,
    779_741_659,
    29_027_239,
];
// core::array::Span::<core::starknet::info::v2::ResourceBounds>
const BOUNDS_SPAN: [u32; 8] = [
    3_275_463_916,
    2_204_584_633,
    3_817_029_685,
    2_573_116_663,
    1_266_274_150,
    1_911_708_002,
    535_737_868,
    22_641_539,
];
// core::starknet::info::v2::ResourceBounds
const BOUNDS: [u32; 8] = [
    2_559_948_040,
    1_166_861_391,
    768_888_690,
    3_115_389_235,
    508_463_579,
    2_040_238_187,
    4_011_242_466,
    53_748_760,
];
// core::starknet::info::BlockInfo
const BLOCK: [u32; 8] = [
    1_197_262_821,
    1_821_436_938,
    1_108_156_853,
    1_391_242_878,
    3_224_343_031,
    11_211_190,
    442_307_553,
    58_756_208,
];
// core::starknet::info::TxInfo
const TX: [u32; 8] = [
    3_630_479_719,
    964_469_688,
    589_680_080,
    3_527_145_114,
    1_504_305_525,
    1_017_308_646,
    1_362_188_423,
    48_649_639,
];
// core::starknet::info::ExecutionInfo
const INFO: [u32; 8] = [
    3_026_041_946,
    461_980_395,
    1_887_956_305,
    253_320_665,
    2_598_256_096,
    2_661_916_397,
    467_591_136,
    26_437_443,
];
// core::starknet::info::v2::TxInfo
const TX2: [u32; 8] = [
    854_428_473,
    1_497_185_685,
    907_707_668,
    3_207_810_791,
    3_627_694_785,
    1_046_603_912,
    2_050_539_623,
    55_092_779,
];
// core::starknet::info::v2::ExecutionInfo
const INFO2: [u32; 8] = [
    3_896_030_695,
    3_626_628_252,
    3_666_245_939,
    2_540_422_105,
    2_479_807_331,
    1_532_780_980,
    3_924_659_496,
    8_211_865,
];
// core::starknet::info::v3::TxInfo
const TX3: [u32; 8] = [
    3_657_327_691,
    3_194_250_027,
    1_281_646_504,
    164_214_826,
    2_501_518_279,
    3_383_499_540,
    2_952_684_013,
    47_943_398,
];
// core::starknet::info::v3::ExecutionInfo
const INFO3: [u32; 8] = [
    972_165_521,
    489_777_624,
    3_148_016_842,
    4_114_265_399,
    4_232_832_184,
    2_281_210_391,
    2_198_721_004,
    64_857_417,
];
// core::option::Option::<core::starknet::secp256k1::Secp256k1Point>
const OPTION_K: [u32; 8] = [
    3_065_603_930,
    3_260_731_821,
    3_917_394_180,
    1_086_947_686,
    33_804_014,
    2_972_481_793,
    701_603_426,
    51_879_544,
];
// core::option::Option::<core::starknet::secp256r1::Secp256r1Point>
const OPTION_R: [u32; 8] = [
    891_635_708,
    3_295_418_319,
    3_012_862_827,
    3_798_331_681,
    2_998_134_399,
    63_865_628,
    422_176_681,
    13_322_033,
];
