use std::fs;
use std::os::unix::fs::MetadataExt;
use std::path::PathBuf;

type Identity = (u64, u64, i64, i64);

fn identity(meta: &fs::Metadata) -> Identity {
    (meta.ino(), meta.size(), meta.mtime(), meta.mtime_nsec())
}

pub fn open_handles(paths: &[PathBuf]) -> usize {
    let wanted: Vec<Identity> = paths
        .iter()
        .map(|path| identity(&fs::metadata(path).unwrap_or_else(|e| panic!("{e:?}"))))
        .collect();
    fs::read_dir("/dev/fd")
        .unwrap_or_else(|e| panic!("{e:?}"))
        .filter_map(|entry| fs::metadata(entry.unwrap_or_else(|e| panic!("{e:?}")).path()).ok())
        .filter(|meta| wanted.contains(&identity(meta)))
        .count()
}
