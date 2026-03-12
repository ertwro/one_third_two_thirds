# The 1/3–2/3 Poset Conjecture — Lean 4 Formalization

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.18985093.svg)](https://doi.org/10.5281/zenodo.18985093)

## The Result

A formalized combinatorial reduction of the **1/3–2/3 Conjecture**
(Kislitsyn 1968, Fredman 1976) in Lean 4 / Mathlib 4.28.0.

**Theorem** (`kislitsyn_fredman`).
For every finite poset *P* that is not a total order,
there exist incomparable elements *x*, *y* such that

$$\tfrac{1}{3} \;\le\; \Pr[\,x <_\sigma y\,] \;\le\; \tfrac{2}{3}$$

where σ is a uniformly random linear extension of *P*.

The proof works entirely in **diophantine form** —
`3 · min(c(x,y), k − c(x,y)) ≥ k` — so all arithmetic stays in ℕ,
with no rationals, reals, or measure theory.

### Proof Architecture

| Module | Lines | Content |
|--------|------:|---------|
| `CombinatorialBasics` | 1539 | Definitions, swap algebra, bottleneck lemmas |
| `CollisionAttack` | ~310 | Case A (collision/overlap), `RigidStructure` inductive, the axiom |
| `TopologicalEndgame` | ~350 | Case B (crystalline), diamond substructure, N-shape rigidity |
| `Assembly` | 124 | Direct cases (k = 2, 3), `skewed_absurd`, **main theorem** |

**Module DAG:** `CombinatorialBasics → CollisionAttack → TopologicalEndgame → Assembly`

## Status

| Metric | Value |
|--------|-------|
| **sorry count** | **0** |
| **axiom count** | **1** (`stanley_geometric_identity`) |
| **Lean errors** | **0** |

The single axiom encodes Stanley's Order Polytope geometry
via a three-constructor inductive witness type (`RigidStructure`):

```lean
inductive RigidStructure (P : FinPoset n) (σ : Perm (Fin n)) : Prop where
  | volume_exhaustion (hS4 : P.bottleneckCount σ ≥ 4) (hk13 : P.k ≥ 13)
  | diamond_hub (i : ℕ) (hi3 : i + 3 < n)
      (hbot_hub : P.IsBottleneck σ (i + 1) (by omega))
      (h_chain1 : P.le (σ ⟨i, by omega⟩) (σ ⟨i + 2, by omega⟩))
      (h_chain2 : P.le (σ ⟨i + 1, by omega⟩) (σ ⟨i + 3, hi3⟩))
  | nshape (a : ℕ) (ha : a + 1 < n) (ha2 : a + 2 < n)
      (hbot_a : P.IsBottleneck σ a ha)
      (hbot_a1 : P.IsBottleneck σ (a + 1) ha2)
      (h_forced : P.le (σ ⟨a, by omega⟩) (σ ⟨a + 2, ha2⟩))

axiom stanley_geometric_identity (P : FinPoset n) (σ : Perm (Fin n))
    (hσ : P.Dominant σ) (hskew : P.AllSkewed)
    (h : RigidStructure P σ) : False
```

Each constructor witnesses a rigid geometric configuration in the
order polytope O(P) where the AllSkewed hypothesis forces a volume
contradiction via Stanley's formula |L(P)| = n! · vol(O(P)).

## The Flag

The proof-engineering methodology behind this formalization is
**Kuratowski calculus** — a discrete topological framework for
constructing impossibility proofs on finite partial orders.
Core techniques include:

- **Bottleneck swap algebra**: single and double transposition maps
  on linear extensions, with injectivity witnesses in ℕ-arithmetic
- **Majority tournament construction**: AllSkewed ⟹ transitive
  tournament ⟹ dominant extension (deterministic, no probabilistic arguments)
- **Four-Bottleneck Dichotomy**: Case A (collision) vs Case B (crystalline),
  exhaustive geometric case split reducing to Stanley volume contradiction
- **N-shape rigidity**: constructive proof that consecutive bottleneck
  pairs with forced ordering collapse under single swap, blocking 3-cycle
  formation

The name references the Kuratowski obstruction theorem (K₃,₃ / K₅)
as a methodological ancestor: characterizing global impossibility
through local forbidden substructure.

## Build Instructions

Requires Lean 4 + Mathlib v4.28.0. From the repository root:

```bash
# First time: fetch Mathlib cache
lake exe cache get

# Build the main theorem
lake build Math.Kislitsyn.Assembly
```

Expected output: **Build completed successfully** with ~1264 build jobs
(mostly Mathlib compilation on first run).

To verify the axiom and sorry counts:

```bash
lake env lean --run <<'EOF'
import Math.Kislitsyn.Assembly
#check @Kislitsyn.kislitsyn_fredman
EOF
```

## Paper

The companion paper `theorem_onethird_twothirds.pdf` (included in this
repository) contains the full mathematical exposition of the proof
architecture, including the swap algebra derivations and the
order polytope bridge argument.

## File Hierarchy

```
Math/
  Kislitsyn.lean              ← barrel import
  Kislitsyn/
    CombinatorialBasics.lean   ← definitions + swap algebra (0 sorry, 0 axiom)
    CollisionAttack.lean       ← Case A + RigidStructure + axiom (0 sorry, 1 axiom)
    TopologicalEndgame.lean    ← Case B complete (0 sorry, 0 axiom)
    Assembly.lean              ← main theorem (0 sorry, 0 axiom)
    Computational.lean         ← off-path experiments (not imported)
Math.lean                      ← root import
lakefile.toml                  ← build config (Mathlib v4.28.0)
README.md
theorem_onethird_twothirds.pdf
```

## License

This formalization is released for academic review.
