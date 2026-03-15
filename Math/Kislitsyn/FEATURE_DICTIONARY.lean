/-!
# Kislitsyn 1/3-2/3 Proof — Feature Dictionary

## Overview

This file documents the architecture, sorry inventory, and API conventions
of the Lean 4 formalization accompanying the paper:

> *Causal Flow Equations and the 1/3-2/3 Conjecture:
> Exact Resolution for Low Bottleneck Count*

## Module DAG

```
SmallCases.lean        (native_decide for n=3..5; sorry'd for n=6,7)
    ↓
CombinatorialBasics.lean  (FinPoset API, majority tournament, core extraction,
                           pigeonhole, star graph, allskewed_le7_false)
    ↓
    ├→ CollisionAttack.lean  (geometric |S|≥4 cases — DEAD CODE, not on main path)
    ├→ Defs.lean             (buffer API: adj/nonadj/flex/rigid partition)
    │   ↓
    │   BackboneDichotomy.lean  (Flexible Involution, Skewness Equation,
    │                            Rigid Necessity, 1 sorry: allskewed_k_ge10_false)
    │       ↓
    │       TopologicalEndgame.lean  (bottleneck case router)
    │           ↓
    │           Assembly.lean  (MAIN THEOREM: kislitsyn_fredman)
    │
    └→ Computational.lean  (ORPHANED — permutohedron machinery, not imported)
```

## Sorry Inventory (as of 2026-03-15)

### Main proof path (1 sorry):

| File | Line | Theorem | Status |
|------|------|---------|--------|
| BackboneDichotomy.lean | 523 | `allskewed_k_ge10_false` | OPEN — the sole sorry on the main path |

This theorem states: AllSkewed + k ≥ 10 → False, for all n.
It handles the |S| ≥ 4 case via the Hypercube Squeeze (analytical,
not yet formalized in Lean).

### Off-path sorrys (not used by Assembly):

| File | Line | Theorem | Reason |
|------|------|---------|--------|
| SmallCases.lean | 299 | `poset6_one_third_two_thirds` | native_decide valid (~30 min); Rust-verified |
| SmallCases.lean | 359 | `poset7_one_third_two_thirds` | native_decide OOMs (>32 GB); Rust-verified |
| CollisionAttack.lean | 83 | `volume_exhaustion_absurd` | Dead code (geometric analysis, superseded) |
| CollisionAttack.lean | 326 | `demote_y_mem_Ma` | Dead code (N-shape injection, superseded) |

### Proved sorry-free (paper claims):

| Paper Claim | Lean Location | Status |
|-------------|---------------|--------|
| Adjacency Involution | Defs.lean: `adj_involution_card` | ✓ sorry-free |
| Flexible Buffer Involution | BackboneDichotomy.lean: `flexible_buffer_involution_card` | ✓ sorry-free |
| Skewness Equation | BackboneDichotomy.lean: `skewness_eq_rigid_diff` | ✓ sorry-free |
| Rigid Necessity | BackboneDichotomy.lean: `rigid_nonempty_of_allskewed` | ✓ sorry-free |
| |S| ≤ 2 → False | CombinatorialBasics.lean: `pigeonhole_two_bottlenecks` | ✓ sorry-free |
| |S| = 3 → False | CombinatorialBasics.lean: `star_graph_shattered` | ✓ sorry-free |
| n ≤ 5 exhaustion | SmallCases.lean: `poset3/4/5_one_third_two_thirds` | ✓ sorry-free |
| Core extraction | CombinatorialBasics.lean: `core_extraction` | ✓ sorry-free |

## Dead Code

- **CollisionAttack.lean**: Geometric |S| ≥ 4 analysis (superseded by algebraic
  bypass through `allskewed_k_ge10_false`). Header explicitly marks sorrys as
  "NO LONGER ON THE MAIN PROOF PATH." Retained for reference.

- **Computational.lean**: Permutohedron graph theory. Not imported by any module.
  Has known pre-existing errors. Retained for reference.

## FinPoset API Notes

The `FinPoset` structure uses `Prop`-valued `le`, which prevents direct
`native_decide`. The SmallCases file creates parallel `PosetN` types with
`Bool`-valued relations for kernel verification. A future refactor adding
`DecidableRel P.le` instances would eliminate this duplication.

## References

- Paper: `docs/proof_overview.pdf`
- Rust oracle: `lab/examples/exhaustive_n8.rs` (run record: `lab/exhaustive_n8_run_record.txt`)
- Rust small cases: `lab/src/smallcases.rs` (n=3..5 verified)
-/
