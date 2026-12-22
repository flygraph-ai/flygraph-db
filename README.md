# flygraph-db

## Corrupt graph snapshot recovery

Open of a store can fail with `StoreError::Storage`. The error text is `STORAGE: corrupt graph snapshot`.

This error occurs when `snapshot.fgsnap` has a valid CRC, but the graph payload is not valid. One cause is event ids that are not consecutive. Open does not rebuild from the log in this case. `EventLog::repair` keeps `snapshot.fgsnap`.

The log keeps every event that a snapshot covers. Snapshot write syncs the log and then publishes `snapshot.fgsnap`. Snapshot write does not remove log files. If `snapshot.fgsnap` is not in the store directory, open rebuilds the graph from the log. No committed event is lost.

Do this procedure:

1. Stop all processes that use the store.
2. Make a backup copy of the store directory.
3. Move `snapshot.fgsnap` out of the store directory. Do not delete the file.
4. Do not remove the files in the `log` directory.
5. Open the store again. The store rebuilds the graph from the log. This open can be slower, because the store has no snapshot.
6. Check that the data is correct.
7. If a snapshot is necessary, write a new snapshot.

This procedure does not repair a damaged log.
