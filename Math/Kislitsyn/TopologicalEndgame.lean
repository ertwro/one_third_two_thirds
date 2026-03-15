import Math.Kislitsyn.BackboneDichotomy

/-!
# The Topological Endgame — Assembly Router

Routes the |S| ≥ 4 bottleneck case through the algebraic bypass
(`allskewed_k_ge10_false` via core extraction + small cases).

**Sorry count: 0** — all cases route through BackboneDichotomy.
-/

open scoped Classical
open Finset Equiv

namespace Kislitsyn

variable {n : ℕ}

/-- **Four Bottleneck Absurd.** With ≥ 4 bottleneck positions and
    AllSkewed, derive False.
    Phase 1: k ≥ 10 from |M| ≥ 3 (small_k_absurd).
    Phase 2: algebraic bypass through allskewed_k_ge10_false. -/
lemma four_bottleneck_absurd (P : FinPoset n) (σ : Perm (Fin n))
    (hσ : P.Dominant σ) (hk : P.k ≥ 4)
    (hskew : P.AllSkewed)
    (hS4 : P.bottleneckCount σ ≥ 4) :
    False := by
  -- ═══ Phase 1: k > 9 (proved, zero sorry) ═══
  have hk10 : P.k ≥ 10 := by
    by_contra h_small; push_neg at h_small
    exact small_k_absurd P σ hσ hk hskew hS4 (by omega)
  -- ═══ Phase 2: Algebraic Bypass ═══
  -- Route through allskewed_k_ge10_false (core extraction + small cases)
  exact allskewed_k_ge10_false P hskew hk10

/-- Under AllSkewed with k ≥ 4, the dominant extension σ has at most 3 active
    bottleneck positions. -/
lemma bottleneck_limit_from_skewness (P : FinPoset n) (σ : Perm (Fin n))
    (hσ : P.Dominant σ) (hk : P.k ≥ 4)
    (hskew : P.AllSkewed) :
    P.bottleneckCount σ ≤ 3 := by
  by_contra h_ge4
  push_neg at h_ge4
  exact four_bottleneck_absurd P σ hσ hk hskew (by omega)

/-- |S| ≥ 4 is impossible under AllSkewed. -/
lemma geometric_collapse (P : FinPoset n) (σ : Perm (Fin n))
    (hσ : P.Dominant σ) (hk : P.k ≥ 4)
    (hskew : P.AllSkewed)
    (hS : P.bottleneckCount σ ≥ 4) :
    False := by
  have h_le := bottleneck_limit_from_skewness P σ hσ hk hskew
  omega

end Kislitsyn
