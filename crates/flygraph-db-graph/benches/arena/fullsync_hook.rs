use std::ffi::{c_char, c_int};
use std::sync::atomic::{AtomicBool, Ordering};

use rusqlite::Connection;
use rusqlite::auto_extension::{cancel_auto_extension, init_auto_extension};
use rusqlite::ffi;

static ACTIVE: AtomicBool = AtomicBool::new(false);

#[allow(unsafe_code)]
unsafe extern "C" fn fullsync_on_open(
    db: *mut ffi::sqlite3,
    err: *mut *mut c_char,
    _: *const ffi::sqlite3_api_routines,
) -> c_int {
    unsafe {
        init_auto_extension(db, err, |conn: Connection| {
            conn.pragma_update(None, "fullfsync", "ON")?;
            conn.pragma_update(None, "checkpoint_fullfsync", "ON")?;
            for name in ["fullfsync", "checkpoint_fullfsync"] {
                let value: i64 = conn.query_row(&format!("PRAGMA {name}"), [], |row| row.get(0))?;
                if value != 1 {
                    return Err(rusqlite::Error::SqliteFailure(
                        ffi::Error::new(ffi::SQLITE_ERROR),
                        Some(format!(
                            "PRAGMA {name} did not take effect: read back {value}"
                        )),
                    ));
                }
            }
            Ok(())
        })
    }
}

#[allow(unsafe_code)]
pub fn enable_fullsync() {
    if ACTIVE.load(Ordering::SeqCst) {
        crate::die("fullsync auto extension is already registered");
    }
    let registered = unsafe { rusqlite::auto_extension::register_auto_extension(fullsync_on_open) };
    match registered {
        Ok(()) => ACTIVE.store(true, Ordering::SeqCst),
        Err(err) => crate::die(&format!("{err:?}")),
    }
}

pub fn disable_fullsync() {
    if !ACTIVE.load(Ordering::SeqCst) {
        return;
    }
    if !cancel_auto_extension(fullsync_on_open) {
        crate::die("fullsync auto extension was not registered");
    }
    ACTIVE.store(false, Ordering::SeqCst);
}

pub fn disable_fullsync_if_active() {
    if ACTIVE.load(Ordering::SeqCst) {
        let _ = cancel_auto_extension(fullsync_on_open);
        ACTIVE.store(false, Ordering::SeqCst);
    }
}

pub struct FullSyncSession;

impl FullSyncSession {
    pub fn start() -> Self {
        enable_fullsync();
        Self
    }
}

impl Drop for FullSyncSession {
    fn drop(&mut self) {
        disable_fullsync();
    }
}
