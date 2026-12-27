//! Explicit address bindings for the local testing VM. For a registry, derive
//! each program from its pinned Sierra class and check the entire stock class
//! with the same 2.22.0 wrapper as hc-oracle class-casm.
use super::*;
use cairo_lang_starknet_classes::casm_contract_class::{CasmContractClass, ENTRY_POINT_COST};
use cairo_lang_starknet_classes::contract_class::ContractClass;
use sha2::Sha256;
use std::{cell::Cell, fs};

const FORMAT: &str = "o2-registry/v1";
const MAX_DEPTH: usize = 8;
const MAX_FRAMES: usize = 128;

pub(super) struct Registry {
    pub root: Contract,
    pub image: Option<Image>,
    pub report: Option<Value>,
    address: Option<Felt>,
    others: BTreeMap<Felt, Contract>,
}

struct Files {
    class: Vec<u8>,
    stock: Vec<u8>,
}

fn keys(row: &Value, allowed: &[&str]) -> Result<()> {
    for key in row.as_object().context("expected binding object")?.keys() {
        ensure!(
            allowed.contains(&key.as_str()),
            "unknown registry field {key}"
        );
    }
    Ok(())
}

fn check_hash(row: &Value, key: &str, bytes: &[u8]) -> Result<()> {
    let digest = format!("{:x}", Sha256::digest(bytes));
    ensure!(row[key] == digest, "missing or mismatched {key}");
    Ok(())
}

impl Files {
    fn read(class: &Path, stock: &Path) -> Result<Self> {
        Ok(Self {
            class: fs::read(class).with_context(|| class.display().to_string())?,
            stock: fs::read(stock).with_context(|| stock.display().to_string())?,
        })
    }

    fn check(&self, binding: &Value) -> Result<(Felt, Value)> {
        let address = scenario::word(&binding["address"], "address")?;
        ensure!(
            address.to_biguint().bits() <= 251,
            "contract address out of range"
        );
        check_hash(binding, "class_sha256", &self.class)?;
        check_hash(binding, "stock_sha256", &self.stock)?;
        Ok((
            address,
            json!({
                "address": address.to_string(),
                "class_sha256": binding["class_sha256"],
                "stock_sha256": binding["stock_sha256"],
            }),
        ))
    }

    fn bound(&self, supplied: Option<(Program, BTreeMap<usize, i32>)>) -> Result<Contract> {
        let source: Value = serde_json::from_slice(&self.class)?;
        let stock: Value = serde_json::from_slice(&self.stock)?;
        let mut raw = source.clone();
        // Network classes can carry a textual ABI. It is pinned as part of
        // the input bytes but never used to dispatch or to build a program.
        raw.as_object_mut()
            .context("expected Sierra class")?
            .remove("abi");
        let class: ContractClass = serde_json::from_value(raw)?;
        let extracted = class.extract_sierra_program(false)?;
        let program = extracted.program.clone();
        let table = &class.entry_points_by_type;
        let mut costs = BTreeMap::new();
        for entry in table
            .constructor
            .iter()
            .chain(&table.external)
            .chain(&table.l1_handler)
        {
            let func = program
                .funcs
                .get(entry.function_idx)
                .context("invalid class entry")?;
            costs.insert(func.entry_point.0, ENTRY_POINT_COST);
        }
        if let Some((decoded, charges)) = supplied {
            ensure!(decoded == program, "Sierra differs from the bound class");
            ensure!(charges == costs, "entry costs differ from the bound class");
        }
        let compiled = CasmContractClass::from_contract_class(class, extracted, false, usize::MAX)?;
        ensure!(
            compiled == serde_json::from_slice::<CasmContractClass>(&self.stock)?,
            "stock class differs from a fresh class-casm lowering"
        );
        Contract::new(program, &source, &stock, costs)
    }
}

impl Registry {
    pub fn load(
        path: &PathBuf,
        class: &Path,
        stock: &Path,
        costs: &Path,
        candidate: Option<&Path>,
        scenario: &Path,
        fixture: &Value,
    ) -> Result<Self> {
        let files = Files::read(class, stock)?;
        let program = load(path)?;
        let costs = serde_json::from_slice(&fs::read(costs)?)?;
        let ir = candidate.map(fs::read).transpose()?;
        let mut others = BTreeMap::new();
        let (root, address, report) = if let Some(registry) = fixture.get("registry") {
            ensure!(registry["format"] == FORMAT, "expected {FORMAT}");
            keys(registry, &["format", "root", "contracts"])?;
            ensure!(
                fixture["include_effects"] == true,
                "registry requires include_effects"
            );
            let main = &registry["root"];
            keys(
                main,
                &["address", "class_sha256", "stock_sha256", "casm_sha256"],
            )?;
            let (address, mut identity) = files.check(main).context("registry.root")?;
            if let Some(bytes) = &ir {
                check_hash(main, "casm_sha256", bytes).context("registry.root")?;
                identity["casm_sha256"] = main["casm_sha256"].clone();
            } else {
                ensure!(
                    main.get("casm_sha256").is_none(),
                    "casm_sha256 requires --casm"
                );
            }
            let root = files
                .bound(Some((program, costs)))
                .context("registry.root")?;
            let parent = scenario.parent().context("missing scenario parent")?;
            let contracts = registry["contracts"]
                .as_array()
                .context("missing registry.contracts")?;
            let mut identities = vec![];
            for (i, row) in contracts.iter().enumerate() {
                keys(
                    row,
                    &["address", "class", "stock", "class_sha256", "stock_sha256"],
                )?;
                let path = |field: &str| {
                    row[field]
                        .as_str()
                        .map(|file| parent.join(file))
                        .with_context(|| format!("registry.contracts[{i}].{field} missing path"))
                };
                let files = Files::read(&path("class")?, &path("stock")?)?;
                let label = || format!("registry.contracts[{i}]");
                let (key, identity) = files.check(row).with_context(label)?;
                ensure!(
                    key != address && !others.contains_key(&key),
                    "duplicate binding at {key}"
                );
                others.insert(key, files.bound(None).with_context(label)?);
                identities.push(identity);
            }
            let report = json!({"format": FORMAT, "root": identity, "contracts": identities});
            (root, Some(address), Some(report))
        } else {
            // Existing single-class scenarios can exercise multiple local addresses.
            let root = Contract::new(
                program,
                &serde_json::from_slice(&files.class)?,
                &serde_json::from_slice(&files.stock)?,
                costs,
            )?;
            (root, None, None)
        };
        let image = ir
            .map(|data| Image::parse(serde_json::from_slice(&data)?, &root.builder))
            .transpose()?;
        Ok(Self {
            root,
            image,
            report,
            address,
            others,
        })
    }

    pub fn execute(
        &self,
        step: &Request,
        prior: &mut StarknetState,
        candidate: bool,
        empty_deployments: bool,
        frames: Option<(usize, &mut Vec<Value>)>,
    ) -> Result<Value> {
        let tx = Transaction {
            registry: self,
            candidate,
            empty_deployments,
            remaining: Cell::new(MAX_FRAMES),
            measure: frames.is_some(),
        };
        let mut outcome = tx.call(step, prior, 0)?;
        if self.report.is_some() || empty_deployments {
            outcome.report["committed"] = json!(!outcome.failed && !step.isolated);
        }
        if let Some((index, rows)) = frames {
            let root = outcome.frame.context("missing frame resources")?;
            root.append(index, &mut Vec::new(), !step.isolated, rows);
        }
        Ok(outcome.report)
    }
}

pub(super) struct Transaction<'a> {
    registry: &'a Registry,
    pub(super) candidate: bool,
    pub(super) empty_deployments: bool,
    pub(super) measure: bool,
    remaining: Cell<usize>,
}

impl Transaction<'_> {
    pub(super) fn target(
        &self,
        address: Felt,
        selector: Felt,
        depth: usize,
    ) -> Result<(&Contract, Option<&Image>)> {
        let is_root = match self.registry.address {
            Some(bound) => address == bound,
            None => depth == 0,
        };
        let (contract, image) = if is_root {
            let image = if self.candidate {
                self.registry.image.as_ref()
            } else {
                None
            };
            (&self.registry.root, image)
        } else {
            let contract = self.registry.others.get(&address).with_context(|| {
                format!("unbound contract address {address} selector {selector}")
            })?;
            (contract, None)
        };
        Ok((contract, image))
    }

    pub fn call(&self, step: &Request, prior: &mut StarknetState, depth: usize) -> Result<Outcome> {
        ensure!(
            depth <= MAX_DEPTH,
            "CallContract depth limit {MAX_DEPTH} exceeded"
        );
        self.remaining.set(
            self.remaining
                .get()
                .checked_sub(1)
                .context("transaction frame limit exceeded")?,
        );
        let (contract, image) = self.target(step.address, step.selector, depth)?;
        contract.call(step, prior, image, self, depth)
    }
}
