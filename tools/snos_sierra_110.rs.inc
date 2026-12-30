        // This generator's in-process compiler stops at Sierra 1.9.5.
        // Preserve the original program and compiler versions in the serialized class.
        let (version, _) = cairo_lang_starknet_classes::contract_class::version_id_from_serialized_sierra_program(
            &cairo_lang_class.sierra_program,
        )
        .map_err(|e| ContractClassError::HashError(e.to_string()))?;
        if (version.major, version.minor, version.patch) == (1, 10, 0) {
            use std::io::Write;
            use std::process::{Command, Stdio};

            let oracle = std::env::var_os("HC_SNOS_ORACLE")
                .map(std::path::PathBuf::from)
                .filter(|path| path.is_absolute() && path.is_file())
                .ok_or_else(|| std::io::Error::other("set HC_SNOS_ORACLE to a trusted absolute hc-oracle path"))?;
            let input = serde_json::to_vec(&cairo_lang_class)?;
            let mut child = Command::new(oracle)
                .args(["class-casm", "/dev/stdin", "-o", "/dev/stdout"])
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .spawn()?;
            let written = child.stdin.take().expect("piped input").write_all(&input);
            let output = child.wait_with_output()?;
            written?;
            if !output.status.success() {
                return Err(std::io::Error::other("Sierra 1.10.0 compilation failed").into());
            }
            let class: CairoLangCasmClass = serde_json::from_slice(&output.stdout)?;
            if class.compiler_version != "2.22.0" || class.bytecode.len() > 180000 {
                return Err(std::io::Error::other("unexpected CASM compiler or bytecode length").into());
            }
            return Ok(GenericCasmContractClass::from(class));
        }
