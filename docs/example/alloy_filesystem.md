# Alloy File System

[Open alloy_filesystem.anm in the Playground](https://anima.anzupop.com/playground.html#example=alloy_filesystem)

Classic Alloy relational model (adapted from Daniel Jackson, *Software Abstractions*) verified by Anima's bounded relational SAT kernel (`internal/verify/rel`).

## Run & Verify

```bash
anima check --explain examples/alloy_filesystem.anm
anima run examples/alloy_filesystem.anm
```

## Formal Properties Proved (`model FileSystem`, scope 4)

- **Facts**: `acyclic(Dir.subdirs)`, `lone(d.~subdirs)` (at most one parent directory), `one r: Dir => forall d: Dir => d in r.*subdirs` (unique root), `forall f: File => one(f.~files)` (every file belongs to exactly one directory).
- **Assertions**: `NoDirContainsSelf` (`d not in d.^subdirs`), `RootHasNoParent`, `RootReachesAllFiles`, and `DisjointSubtrees` (`forall a, b: Dir => (a != b => no(a.subdirs & b.subdirs))`).
- **Instance witness**: `run NonTrivialTree` confirms a non-empty multi-level directory tree with files exists.
- **Negative counterparts**: `tests/bugs/rel_filesystem_cycle.anm` (cycle counterexample), `tests/bugs/rel_tree_disconnected.anm` (disconnected forest counterexample), and `tests/bugs/rel_vacuous_facts.anm` (vacuity rejection).
