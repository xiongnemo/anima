# Alloy Role-Based Access Control (`examples/alloy_rbac.anm`)

Classic Alloy relational access-control model with transitive role inheritance (`^inherits`, `*inherits`) and reverse navigation (`~roles`, `~perms`).

## Run & Verify

```bash
anima check --explain examples/alloy_rbac.anm
anima run examples/alloy_rbac.anm
```

## Formal Properties Proved (`model RBAC`, scope User=3, Role=4, Perm=4)

- **Facts**: `acyclic(Role.inherits)` and `forall p: Perm => some(p.~perms)`.
- **Assertions**: `NoSelfInheritance`, `EffectivePermsIncludeDirect`, `ReverseRoleMatch`, and `InheritanceSound`.
- **Instance witness**: `run TransitiveGrant` synthesizes a concrete user who acquires a permission solely through transitive role inheritance.
- **Negative counterpart**: `tests/bugs/rel_rbac_escalation.anm` fails `OnlyDirectPerms` with a concrete privilege-escalation witness.
