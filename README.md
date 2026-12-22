# flygraph-db

## Corrupt graph snapshot recovery

When you open a store, the operation can fail with `StoreError::Storage`. The error text is `STORAGE: corrupt graph snapshot`.

This error occurs when `snapshot.fgsnap` has a valid CRC, but the graph payload is not valid. One cause is event ids that are not consecutive. In this case, the store does not rebuild the graph from the log. `EventLog::repair` keeps `snapshot.fgsnap`.

The log keeps every record that a snapshot covers. Snapshot write syncs the log and then publishes `snapshot.fgsnap`. Snapshot write does not remove log files. If `snapshot.fgsnap` is not in the store directory, the store rebuilds the graph from the log.

The rebuilt graph can be different from the graph in the snapshot. This can occur if a program added raw records to the log. An accepted claim or claim transfer can then be missing, and event ids can change.

Do not remove the files in the `log` directory.

Do this procedure:

1. Stop all processes that use the store.
2. Make a backup copy of the store directory. The backup copy also contains the bad snapshot.
3. Move `snapshot.fgsnap` out of the store directory. Do not delete the file.
4. Open the store again. The store rebuilds the graph from the log. This operation can be slower, because the store has no snapshot.
5. Check that the data is correct.
6. If a snapshot is necessary, write a new snapshot.

This procedure does not repair a damaged log.
