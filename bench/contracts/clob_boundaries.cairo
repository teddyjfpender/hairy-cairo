
#[cfg(test)]
mod hc_boundaries {
    use super::{hc_pow2, fast_power};
    use clober_cairo::utils::packed_felt252::{get_u62, sum_u62, update_62};
    use clober_cairo::utils::math::{divide, least_significant_bit};
    use clober_cairo::libraries::tick::TickImpl;

    #[test]
    fn bits() {
        let mut i: u256 = 0;
        while i < 256 {
            let single = hc_pow2(i);
            assert_eq!(single, fast_power(2_u256, i));
            let pos: u8 = i.try_into().unwrap();
            assert_eq!(least_significant_bit(single | hc_pow2(255)), pos);
            assert_eq!(least_significant_bit(single | 1), 0);
            i += 1;
        }
    }

    #[test]
    #[should_panic]
    fn overflow() {
        hc_pow2(256);
    }

    #[test]
    #[should_panic(expected: ('x must be non-zero',))]
    fn zero() {
        least_significant_bit(0);
    }

    #[test]
    fn packing_and_unused_high_bits() {
        let radix: felt252 = 0x4000000000000000;
        let mask: u64 = 0x3fffffffffffffff;
        let spare: felt252 = 4 * radix * radix * radix * radix;
        let full = spare + (radix * radix * radix * radix - 1);
        let mut n: u8 = 0;
        let mut scale: felt252 = 1;
        while n < 4 {
            assert_eq!(get_u62(full, n), mask);
            let changed = update_62(full, n, 0);
            assert_eq!(changed, full - scale * (radix - 1));
            assert_eq!(update_62(changed, n, mask), full);
            assert_eq!(update_62(spare, n, mask), spare + scale * (radix - 1));
            assert_eq!(sum_u62(changed, 0, 4), 3 * mask);
            scale *= radix;
            n += 1;
        }
        let mut start: u8 = 0;
        while start <= 5 {
            let mut end: u8 = 0;
            while end <= 4 {
                let width: u64 = if end > start { (end - start).into() } else { 0 };
                assert_eq!(sum_u62(full, start, end), width * mask);
                end += 1;
            }
            start += 1;
        }
    }

    #[test]
    #[should_panic(expected: ('Invalid value',))]
    fn lane_overflow() {
        update_62(0, 3, 0x4000000000000000);
    }

    #[test]
    fn rounding() {
        let big: u256 = 0x100000000000000000000000000000001;
        assert_eq!(divide(big, big, true), 1);
        assert_eq!(divide(big + 1, big, false), 1);
        assert_eq!(divide(big + 1, big, true), 2);
        assert_eq!(divide(0, big, true), 0);
        assert_eq!(divide(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 1, true), 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff);
    }

    #[test]
    #[should_panic]
    fn division_by_zero() {
        divide(4, 0, true);
    }
    #[test]
    fn selected_prices() {
        let quotes: Array<(i32, u256)> = array![
            (-524287, 0x149bbb),
            (-523574, 0x16219b),
            (-523427, 0x167580),
            (-510576, 0x512f4a),
            (-510429, 0x52630b),
            (-497578, 0x129cfda),
            (-484727, 0x434879b),
            (-484580, 0x4447885),
            (-471729, 0xf6d0f70),
            (-471582, 0xfa7898d),
            (-458731, 0x38966f43),
            (-445880, 0xcc8d85e4),
            (-445733, 0xcf94f15c),
            (-432882, 0x2ee5dbaf4),
            (-432735, 0x2f97a38c1),
            (-419884, 0xac0962263),
            (-407033, 0x26de0ab26d),
            (-406886, 0x2771615c7f),
            (-394035, 0x8e93fb5e84),
            (-381037, 0x20b05c7011f),
            (-368186, 0x7629ed9580f),
            (-368039, 0x77e9dd26a6a),
            (-355188, 0x1b1768d4254c),
            (-342337, 0x61ee19421f47),
            (-342190, 0x6361551aa494),
            (-329339, 0x1673d41bcaa32),
            (-329192, 0x16c8f100e9b00),
            (-316341, 0x525ce673cc6d2),
            (-303490, 0x129b9a348a776d),
            (-303343, 0x12e2241750cae6),
            (-290492, 0x4442706ed86469),
            (-290345, 0x4545329e25ecca),
            (-277494, 0xfa65e9c47c9f65),
            (-264643, 0x389236a3c9f0ff6),
            (-264496, 0x3968a9e1a16aefd),
            (-262144, 0x48a170391f7dc42),
            (-262143, 0x48a34c3714aa664),
            (-251645, 0xcf857549801453e),
            (-251498, 0xd2982184e990023),
            (-238647, 0x2f9416b3fa9d0b04),
            (-225796, 0xabfc8cdcacef7e6b),
            (-225649, 0xae88847e5b2ec1b7),
            (-212798, 0x276e70247f535588e),
            (-199800, 0x90a5ac9e4e2f89ab5),
            (-186949, 0x20adec322d9e26cbc2),
            (-186802, 0x2129cdc63103178871),
            (-173951, 0x77e0eb3ac8d37dd5e1),
            (-161100, 0x1b15637a868fcc99e95),
            (-160953, 0x1b7c0e999fa366834ea),
            (-148102, 0x6359eb4bce1b07174cd),
            (-147955, 0x64d28a506dfe7456785),
            (-135104, 0x16c73de4819d23a9058c),
            (-131072, 0x2216e584f5fa1ea92604),
            (-131071, 0x2217c4ed8cd63a5cedb9),
            (-122253, 0x5256c19d4cf11f7892f1),
            (-122106, 0x538ee30faa7fc20b56bf),
            (-109255, 0x12e0bb7c70ac14b2aad74),
            (-109108, 0x13284b6e2619806d61fcf),
            (-96257, 0x454007cd3ae7268df27c9),
            (-83406, 0xfa533c0e4030c93552497),
            (-83259, 0xfe082b13c8114c6ff1b39),
            (-70408, 0x39646193b30b2c67ed7e34),
            (-70261, 0x3a3df185f6b413a2a43be0),
            (-65536, 0x5d6af8dedb81196699c329),
            (-65535, 0x5d6d5d1804d83a9b4524e5),
            (-57410, 0xd2886beb398c34ce7f5b92),
            (-44559, 0x2f908a1faa692998c3c6a10),
            (-44412, 0x3044d9018b33d08561bb156),
            (-32768, 0x9aa508b5b7a84e1c677de54),
            (-32767, 0x9aa8fe3069291d94c73f024),
            (-31561, 0xae7b7f879adc02fcdcb2433),
            (-18563, 0x2800ee09104a8671dffd4c52),
            (-16384, 0x31be135f97d08fd981231505),
            (-16383, 0x31bf595da1a27a27bbf401d6),
            (-8192, 0x70d869a156d2a1b890bb3df6),
            (-8191, 0x70db4d2c70a96fd12f77445e),
            (-5712, 0x909ae25f69473797c7064517),
            (-5565, 0x92bf0dbae95fd8f637cdf740),
            (-4096, 0xa9f746462d870fdf8a65dc1f),
            (-4095, 0xa9fba029aa9d1dfafb06b06a),
            (-2048, 0xd097f3bdfd2022b8845ad8f7),
            (-2047, 0xd09d4ac7ea3b815782ef3bed),
            (-1024, 0xe7159475a2c29b7443b29c7f),
            (-1023, 0xe71b7ee4c0654a02b059d29a),
            (-512, 0xf3392b0822b70005940c7a39),
            (-511, 0xf33f65052426e3f04798aa07),
            (-256, 0xf987a7253ac413176f2b074c),
            (-255, 0xf98e0a76ec41b01299233987),
            (-128, 0xfcbe86c7900a88aedcffc83b),
            (-127, 0xfcc4ff2a0a4ba94fa61569fe),
            (-64, 0xfe5dee046a99a2a811c461f1),
            (-63, 0xfe64710947e5aec81611d797),
            (-32, 0xff2ea16466c96a3843ec78b3),
            (-31, 0xff3529c101ba6ef7668aad6e),
            (-16, 0xff973b41fa98c081472e6896),
            (-15, 0xff9dc64c18f52ee954523a40),
            (-8, 0xffcb9843d60f6159c9db5883),
            (-7, 0xffd224a51f7a080ac5313457),
            (-4, 0xffe5caca7e10e4e61c3624ea),
            (-3, 0xffec57d7775f140698112ee6),
            (-2, 0xfff2e50f5f656932ef12357c),
            (-1, 0xfff97272373d413259a46990),
            (0, 0x1000000000000000000000000),
            (1, 0x100068db8bac710cb295e9e1b),
            (2, 0x1000d1b9c68abe5f76b30fb76),
            (3, 0x10013a9ab0ac7f91cd855b922),
            (4, 0x1001a37e4a234cb0830516e52),
            (7, 0x1002de393335f2d8731f0918d),
            (8, 0x100347278ab0e92ada25ab460),
            (15, 0x100625f729d4d130a9aec3112),
            (16, 0x10068efb00a525480a5d7fdc3),
            (31, 0x100cb777588f0e5df9c739196),
            (32, 0x100d20a63b4173839df9daaa5),
            (63, 0x1019e28c97d5b5ff67b9ced65),
            (64, 0x101a4c11c742dd7729738df5f),
            (127, 0x10345929946e33383226c64ff),
            (128, 0x1034c35c31f64cfa6dc0d6de4),
            (255, 0x1069c926b9d5cd53b1275dce3),
            (256, 0x106a34b78c8aaffbf81bed5a4),
            (511, 0x10d6bc0f723b61a99e7a7c2a0),
            (512, 0x10d72a6a46ccd8bce9ae771b2),
            (1023, 0x11b92e320893de85b4157904d),
            (1024, 0x11b9a258e63928596dc757faa),
            (2047, 0x13a26210b8de3ca9244f3c387),
            (2048, 0x13a2e2bda04f8379f3cd17be6),
            (4095, 0x1818b6d320e3b2bc7b0af7a32),
            (4096, 0x181954be69e0da8fe77f2ab44),
            (7286, 0x212754792d1054da1aab62628),
            (8191, 0x244b387adffd3aa6817e6499d),
            (8192, 0x244c2655d185a029080252877),
            (16383, 0x5255fb5610a745e469d095869),
            (16384, 0x525816eeb9f935b1c616779f0),
            (20137, 0x77d7f9f9bc572e015055dc1a0),
            (20284, 0x799e47c5a113f7847d0302395),
            (32767, 0x1a7bdf702244a6dcaede31773a),
            (32768, 0x1a7c8d00b551684ff4d31ae301),
            (33135, 0x1b7a01bdfe6f24d13d8f583ec8),
            (33282, 0x1be22a49a2e078758dff2dd23a),
            (46133, 0x64cb04f70970974e7d6b847181),
            (58984, 0x16c58ae88e9c166c4058feab125),
            (59131, 0x171bdd90c2f095e7c7040c50327),
            (65535, 0x2bd7747ea9e56099f979c08d792),
            (65536, 0x2bd893d0b2df7c97884590d68ea),
            (71982, 0x5388a765e92cb510940d7651d3d),
            (72129, 0x54c550715d9e8050c5ae6252f34),
            (84980, 0x1326dd97969088125b887ed04106),
            (97831, 0x453add5efcf4f1b2299819fbd41e),
            (97978, 0x46414d49db80950ff127f09bcf9b),
            (110829, 0xfdf537f8fc65a1e3ce51e5d95eca),
            (110976, 0x101b7ec61cd4cbb6caf92e88d9d52),
            (123827, 0x3a39994f25a16720b5123247fee01),
            (131071, 0x78247ac06fe5840fbf9ee834a853d),
            (131072, 0x78278e1e19e448cf8b963486a6f3c),
            (136678, 0xd278b77d87c6aa9707a7e567573a9),
            (136825, 0xd59692c29f5a0d1f89441d7029187),
            (149676, 0x30413f3dc3604356bb3c18965e16a4),
            (162674, 0xb103b7f4aadcde1ad81009295b95bf),
            (175525, 0x27fdf21bc72cfa8944706c08893e3ae),
            (175672, 0x28958c29153aa9330682a1fdebc8d0a),
            (188523, 0x92b41b65fc65fab05f706d2edbb2912),
            (201374, 0x2124db5b66e7f10b50cb69c46e938e53),
            (201521, 0x21a27fcaa7638e147b363c902dce1d64),
            (214372, 0x7995354bc3199af6112796ba2aee3a3c),
            (214519, 0x7b621ae0fd60d8b12d6fbce3801d85e8),
            (227370, 0x1be015d01abd533e2cbf8e27fa1076f90),
            (240221, 0x64c3802d4432a812f98d5b1fdfc01944b),
            (240368, 0x664179e144a765f200735b7d95888e213),
            (253219, 0x171a2444ccf0ec0b2d555f9380b3054c1f),
            (253366, 0x1771b79fd3952ceee54cb248422f43ce13),
            (262143, 0x3863a9cb44487529e05ccabcf6d8bbbb26),
            (262144, 0x38651b58d4575017679935b114b3804106),
            (266217, 0x54befd9f8e24b18e676081f193a364b77d),
            (279068, 0x13256fdc513c1c620cf0de5841c9a53dfcb),
            (279215, 0x136e04401e0c1ad77aa4d0421d73ac6c35e),
            (292066, 0x463c0faaa5bad9b38e22c28f511aefdda98),
            (292213, 0x47464e90cb7057f693a049dc630b4273c77),
            (305064, 0x101a4b2e0a531de78694736ff98d943c8b1b),
            (317915, 0x3a35416b4be2dd79fc15b20b2f2605a84fac),
            (318062, 0x3b11e92addf10fde4fc9ad1f189c2a48a51a),
            (330913, 0xd586a3fc9da6ab9851112c7edfda1763e075),
            (343911, 0x30f484d87b7d966dfff2ffc985b3a4797c869),
            (356762, 0xb0f6839bd6c9d0ab975b45061c1dd55640e48),
            (356909, 0xb39558969fa02f5358646eb89c4ab2a85f57d),
            (369760, 0x28928525baa6d4f1555ac757995437ae36b3de),
            (382611, 0x92a929e21a1232d3117db5e7a375e572052c38),
            (382758, 0x94d5204345770a42c2e9d29675f1709abc588d),
            (395609, 0x219ffd7cc9784acb01acffd6a4a225b41666f90),
            (395756, 0x221f74b246e19cbb4c401881b6e2742b9644454),
            (408607, 0x7b58e6b2e46fb39e05b8901976dccfcd9af6296),
            (421458, 0x1bde017e4bb25c43c558ad8a1d252da1d1410b5f),
            (421605, 0x1c47a51d97bae46ba09f0080e7fa612c1d7c7720),
            (434456, 0x6639d928d3bf67da9315edd0ceadfe331a536582),
            (434603, 0x67bd5df0d998696b063d759f1626cc4bbc546210),
            (447454, 0x176ff7ec7beaf0d6c95a7337c8d68cc7545759618),
            (460305, 0x54b8ab4683cbd453d6c7912b6e3b8c950923bcbcf),
            (460452, 0x55f9d4c85b08cfa2fc06d7a42b1be5959c4203a78),
            (473303, 0x136c9136e57ef78fd1a19231764b0ddb2f81e36e20),
            (473450, 0x13b6333f347cf19767b43088d40c44b1eff4c72a83),
            (486301, 0x4740fd873a7409580184fdbc118e0c184281cb9772),
            (499152, 0x101917bcfa77c270bb4c5346c6903e9329cfeab0e8e),
            (499299, 0x10561df6f5564a6116cdb563b105ab62f62cb4aa602),
            (512150, 0x3b0d814f9c38af596f874ce07f8940bfd1222423a57),
            (524287, 0xc6c1313451aab317fb9b67e11777e9a5a6ccdb2ebae),
        ];
        for pair in quotes.span() {
            let (t, expected) = *pair;
            assert_eq!(TickImpl::to_price(t.into()), expected);
        }
    }
}
