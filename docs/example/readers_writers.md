# Fair Readers-Writers Lock

[Open readers_writers.anm in the Playground](https://anima.anzupop.com/playground.html#example=readers_writers)

Classic LTSA/FSP concurrency model (Magee & Kramer, *Concurrency*, Ch. 7) verifying mutual exclusion between readers and writers, deadlock freedom, fair progress, and FLTL response.

## Run & Verify

```bash
anima check --explain examples/readers_writers.anm
anima run examples/readers_writers.anm
```

## Formal Properties Proved (`system FairReadersWriters`)

- **SPARK invariants**: `writing == 0 or readers == 0` and control-variable bounds across all `FairRWLock` transitions.
- **Safety & deadlock**: `deadlock_free` and `satisfies ReadWriteSafety` (no concurrent reader + writer).
- **Fairness & liveness**: `satisfies ReaderProgress`, `satisfies WriterProgress`, `ltl: always (reader_enter -> eventually reader_exit)`, and `ltl: always (writer_enter -> eventually writer_exit)`.
- **Negative counterparts**: `tests/bugs/lts_readers_writers_collision.anm` (safety violation) and `tests/bugs/lts_readers_writers_starvation.anm` (unfair reader-priority writer starvation lasso cycle).
