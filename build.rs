use std::collections::HashSet;
use std::fs::{self, File};
use std::io::{self, Write};
use std::path::{Path, PathBuf};

fn main() -> io::Result<()> {
    println!("cargo:rerun-if-changed=tests");

    let root = Path::new("tests");
    let mut fixtures = Vec::new();
    collect_fixtures(root, &mut fixtures)?;
    fixtures.sort();

    let out_dir = PathBuf::from(std::env::var_os("OUT_DIR").expect("Cargo sets OUT_DIR"));
    let mut generated = File::create(out_dir.join("proof_tests.rs"))?;
    let mut used_names = HashSet::new();

    for fixture in fixtures {
        let relative = fixture.strip_prefix(root).expect("fixture is under tests");
        let base = test_name(relative);
        let mut name = base.clone();
        let mut suffix = 2;
        while !used_names.insert(name.clone()) {
            name = format!("{base}_{suffix}");
            suffix += 1;
        }

        let should_fail = relative
            .parent()
            .is_some_and(|parent| parent.iter().any(|component| component == "ShouldFail"));
        let expected = if should_fail { 2 } else { 0 };
        let path = path_expression(&fixture);
        writeln!(
            generated,
            "#[test]\nfn {name}() {{\n    check_fixture({path}, {expected});\n}}"
        )?;
    }
    Ok(())
}

fn path_expression(path: &Path) -> String {
    if let Some(path) = path.to_str() {
        return format!("Path::new({path:?})");
    }

    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        format!(
            "Path::new(<std::ffi::OsStr as std::os::unix::ffi::OsStrExt>::from_bytes(&{:?}))",
            path.as_os_str().as_bytes()
        )
    }
    #[cfg(windows)]
    {
        use std::os::windows::ffi::OsStrExt;
        let wide: Vec<_> = path.as_os_str().encode_wide().collect();
        format!(
            "Path::new(&<std::ffi::OsString as std::os::windows::ffi::OsStringExt>::from_wide(&{wide:?}))"
        )
    }
    #[cfg(not(any(unix, windows)))]
    {
        format!("Path::new({:?})", path.to_string_lossy())
    }
}

fn collect_fixtures(directory: &Path, fixtures: &mut Vec<PathBuf>) -> io::Result<()> {
    for entry in fs::read_dir(directory)? {
        let entry = entry?;
        let path = entry.path();
        if entry.file_type()?.is_dir() {
            collect_fixtures(&path, fixtures)?;
        } else if path.extension().is_some_and(|ext| ext == "8pus")
            && entry.file_name() != "temp.8pus"
        {
            fixtures.push(path);
        }
    }
    Ok(())
}

fn test_name(relative: &Path) -> String {
    let mut name = String::from("proof");
    for component in relative.with_extension("").iter() {
        name.push('_');
        name.extend(component.to_string_lossy().chars().map(|c| {
            if c.is_ascii_alphanumeric() {
                c.to_ascii_lowercase()
            } else {
                '_'
            }
        }));
    }
    name
}
