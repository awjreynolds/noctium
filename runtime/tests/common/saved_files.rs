use std::path::{Path, PathBuf};

pub fn swift_fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../sdk/swift/Tests/NoctiumTests/Fixtures")
        .join(name)
}

pub fn export_or_compare(variable: &str, directory: &Path, files: &[(&str, &[u8])]) {
    for (name, bytes) in files {
        let path = directory.join(name);
        if std::env::var_os(variable).is_some() {
            std::fs::create_dir_all(directory).unwrap();
            std::fs::write(&path, bytes).unwrap();
        }
        assert!(
            std::fs::read(&path).is_ok_and(|saved| saved == *bytes),
            "{} is not the output of this test",
            path.display()
        );
    }
}
