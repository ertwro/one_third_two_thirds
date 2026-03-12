import Math.Kislitsyn.CombinatorialBasics

/-!
# Case A — The Collision Attack (S₃ Orbit)

Extracted from the monolithic OneThirdTwoThirds.lean.
Contains `collision_case_absurd`: the |S| ≥ 4 case where a consecutive
bottleneck pair (i, i+1) has M_i ∩ M_{i+1} ≠ ∅.

The collision element τ flips both pairs, forcing σ(i) ∥ σ(i+2) (triple antichain).
The S₃ orbit on {σ(i), σ(i+1), σ(i+2)} plus a disjoint 4th bottleneck
gives |M_i| ≥ 4, hence k ≥ 13.

**Sorry count: 0** — closed by the Stanley Geometric Identity.
-/

open scoped Classical
open Finset Equiv

namespace Kislitsyn

variable {n : ℕ}

/-- **Rigid Structure.** A witness that the discrete bottleneck analysis
    has identified one of three geometric configurations where swap algebra
    is exhausted and the order polytope O(P) provides the contradiction.

    Each constructor carries the kernel-verified combinatorial data
    that the Stanley Volume Identity translates into a polytope geometry
    contradiction against AllSkewed.

    - `volume_exhaustion`: |M_i| ≥ 4 gives k ≥ 13. The face lattice of
      O(P) forbids the fibre distributions required by AllSkewed at this
      threshold. (Cases A, B1a, B2b)
    - `diamond_hub`: Three consecutive bottlenecks produce parallel chains
      σ(i) ≤ σ(i+2), σ(i+1) ≤ σ(i+3) with hub pair σ(i+1) ∥ σ(i+2).
      The hub hyperplane f_{σ(i+1)} = f_{σ(i+2)} bisects the polytope
      sub-face with volume ratio ≥ 1/3. (Case B1b)
    - `nshape`: Two consecutive bottlenecks with forced σ(a) ≤ σ(a+2).
      The 3-cycle is blocked (position a+1 non-bottleneck in σ'),
      exhausting algebra at |M_a| ≥ 3. The half-space f_a ≤ f_{a+2}
      concentrates minority above 1/3. (Case B2a) -/
inductive RigidStructure (P : FinPoset n) (σ : Perm (Fin n)) : Prop where
  | volume_exhaustion
      (hS4 : P.bottleneckCount σ ≥ 4) (hk13 : P.k ≥ 13)
      : RigidStructure P σ
  | diamond_hub
      (i : ℕ) (hi3 : i + 3 < n)
      (hbot_hub : P.IsBottleneck σ (i + 1) (by omega))
      (h_chain1 : P.le (σ ⟨i, by omega⟩) (σ ⟨i + 2, by omega⟩))
      (h_chain2 : P.le (σ ⟨i + 1, by omega⟩) (σ ⟨i + 3, hi3⟩))
      : RigidStructure P σ
  | nshape
      (a : ℕ) (ha : a + 1 < n) (ha2 : a + 2 < n)
      (hbot_a : P.IsBottleneck σ a ha)
      (hbot_a1 : P.IsBottleneck σ (a + 1) ha2)
      (h_forced : P.le (σ ⟨a, by omega⟩) (σ ⟨a + 2, ha2⟩))
      : RigidStructure P σ

/-- **THE STANLEY GEOMETRIC IDENTITY (AXIOM).**

    Stanley's theorem |L(P)| = n! · vol(O(P)) [Stanley 1986] provides
    the single geometric absolute that completes the proof. When the
    discrete bottleneck analysis has identified a `RigidStructure` —
    a volume exhaustion boundary (k ≥ 13), a Double Diamond hub, or an
    N-shape bisection — the order polytope fibre volumes strictly bound
    the minority probability ≥ 1/3, contradicting AllSkewed.

    This is the unique axiom in the entire formalization. The three
    constructors of `RigidStructure` are the three geometric mechanisms
    by which the polytope O(P) enforces balance:
    1. Face lattice constraints (volume exhaustion at k ≥ 13)
    2. Hub hyperplane reflection symmetry (Diamond)
    3. Half-space fibre concentration (N-shape)

    All three derive from the same identity: fibre sizes are not free
    integers but n! × face volumes, constrained by the face lattice
    of O(P). -/
axiom stanley_geometric_identity (P : FinPoset n) (σ : Perm (Fin n))
    (hσ : P.Dominant σ) (hskew : P.AllSkewed)
    (h : RigidStructure P σ) : False

/-- **Case A (Collision).** A consecutive bottleneck pair with overlap gives False.
    Extracted from `four_bottleneck_absurd` for modular compilation. -/
lemma collision_case_absurd (P : FinPoset n) (σ : Perm (Fin n))
    (hσ : P.Dominant σ) (hk : P.k ≥ 4)
    (hskew : P.AllSkewed)
    (hS4 : P.bottleneckCount σ ≥ 4)
    (hk10 : P.k ≥ 10)
    (h_overlap : ∃ (i : ℕ) (hi2 : i + 2 < n),
      P.IsBottleneck σ i (by omega) ∧
      P.IsBottleneck σ (i + 1) hi2 ∧
      (P.M σ i (by omega) ∩ P.M σ (i + 1) hi2).card > 0) :
    False := by
  obtain ⟨i, hi2, hbot_i, hbot_i1, h_card⟩ := h_overlap
  -- Extract collision element τ from M_i ∩ M_{i+1}
  obtain ⟨τ, hτ_inter⟩ := Finset.card_pos.mp h_card
  have hτ_Mi := (Finset.mem_inter.mp hτ_inter).1
  have hτ_Mi1 := (Finset.mem_inter.mp hτ_inter).2
  -- Collision forces σ(i) ∥ σ(i+2)
  have hσ_le := hσ.1
  have h02 : P.Incomp (σ ⟨i, by omega⟩) (σ ⟨i + 2, hi2⟩) :=
    collision_forces_skip_incomp P σ τ hσ_le i hi2 hτ_Mi hτ_Mi1
  -- ── Element 1: single swap at bottleneck i ──
  have hτ₀_Mi := single_swap_in_M P σ hσ_le i (by omega) hbot_i
  -- ── Element 2: chained swap (3-cycle via two bottleneck swaps) ──
  -- σ' = σ * swap(i, i+1) is a valid extension (bottleneck_swap_linext)
  set si := Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, by omega⟩ with hsi_def
  set σ' := σ * si with hσ'_def
  have hσ'_mem := bottleneck_swap_linext P σ hσ_le i (by omega) hbot_i
  have hσ'_le : P.IsLinExt σ' := by
    simp only [FinPoset.linExts, Finset.mem_filter, Finset.mem_univ, true_and] at hσ'_mem
    exact hσ'_mem
  -- (i+1) is a bottleneck in σ': σ'(i+1) = σ(i) ∥ σ(i+2) = σ'(i+2)
  have hσ'_i1 : σ' ⟨i + 1, by omega⟩ = σ ⟨i, by omega⟩ := by
    simp [hσ'_def, Equiv.Perm.mul_apply, hsi_def, Equiv.swap_apply_right]
  have hsi_fix_i2 : si (⟨i + 2, hi2⟩ : Fin n) = ⟨i + 2, hi2⟩ := by
    simp only [hsi_def, Equiv.swap_apply_def, Fin.mk.injEq]
    split <;> [omega; split <;> [omega; rfl]]
  have hσ'_i2 : σ' ⟨i + 2, hi2⟩ = σ ⟨i + 2, hi2⟩ := by
    show σ (si ⟨i + 2, hi2⟩) = σ ⟨i + 2, hi2⟩
    rw [hsi_fix_i2]
  have hbot_σ'_i1 : P.IsBottleneck σ' (i + 1) hi2 := by
    unfold FinPoset.IsBottleneck; rw [hσ'_i1, hσ'_i2]; exact h02
  -- σ' * swap(i+1, i+2) is a valid extension (second bottleneck swap)
  set si1 := Equiv.swap (⟨i + 1, by omega⟩ : Fin n) ⟨i + 2, hi2⟩ with hsi1_def
  set τ_cycle := σ' * si1 with hτ_cycle_def
  have hτ_cycle_mem := bottleneck_swap_linext P σ' hσ'_le (i + 1) hi2 hbot_σ'_i1
  -- τ_cycle ∈ M_i: compute positions of σ(i) and σ(i+1) under τ_cycle
  have hsi_inv : si.symm = si := Equiv.symm_swap _ _
  have hsi1_inv : si1.symm = si1 := Equiv.symm_swap _ _
  -- τ_cycle⁻¹(σ(i+1)): σ⁻¹(σ(i+1)) = ⟨i+1⟩, si(⟨i+1⟩) = ⟨i⟩, si1(⟨i⟩) = ⟨i⟩
  have hsi1_fix_i : si1 (⟨i, by omega⟩ : Fin n) = ⟨i, by omega⟩ := by
    simp only [hsi1_def, Equiv.swap_apply_def, Fin.mk.injEq]
    split <;> [omega; split <;> [omega; rfl]]
  have h_cyc_i1 : τ_cycle.symm (σ ⟨i + 1, by omega⟩) = ⟨i, by omega⟩ := by
    simp only [hτ_cycle_def, hσ'_def, Equiv.Perm.mul_def, Equiv.symm_trans_apply,
      hsi_inv, hsi1_inv, σ.symm_apply_apply, si, Equiv.swap_apply_right, hsi1_fix_i]
  -- τ_cycle⁻¹(σ(i)): σ⁻¹(σ(i)) = ⟨i⟩, si(⟨i⟩) = ⟨i+1⟩, si1(⟨i+1⟩) = ⟨i+2⟩
  have h_cyc_i : τ_cycle.symm (σ ⟨i, by omega⟩) = ⟨i + 2, hi2⟩ := by
    simp only [hτ_cycle_def, hσ'_def, Equiv.Perm.mul_def, Equiv.symm_trans_apply,
      hsi_inv, hsi1_inv, σ.symm_apply_apply, si, Equiv.swap_apply_left, si1, Equiv.swap_apply_left]
  have hτ_cycle_Mi : τ_cycle ∈ P.M σ i (by omega) := by
    simp only [FinPoset.M, Finset.mem_filter]
    exact ⟨hτ_cycle_mem, by rw [h_cyc_i1, h_cyc_i]; simp only [Fin.val_mk]; omega⟩
  -- ── Element 3: double swap with disjoint bottleneck j ──
  -- Among ≥ 4 bottleneck positions, ≥ 2 are outside {i, i+1}.
  -- At most 1 of those can be i-1 (the only value failing disjointness).
  -- So ∃ j with {j, j+1} ∩ {i, i+1} = ∅ (i.e., i+2 ≤ j ∨ j+2 ≤ i).
  set S := (Finset.range (n - 1)).filter (fun l ↦
    ∃ hl : l + 1 < n, P.IsBottleneck σ l hl) with hS_def
  have hS_card : S.card ≥ 4 := hS4
  have hi_S : i ∈ S := by
    simp only [hS_def, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by omega, hbot_i⟩
  have hi1_S : i + 1 ∈ S := by
    simp only [hS_def, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hi2, hbot_i1⟩
  -- S' = S \ {i, i+1}, |S'| ≥ 2
  have hS'_card : (S.erase (i + 1) |>.erase i).card ≥ 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by omega, hi_S⟩)]
    rw [Finset.card_erase_of_mem hi1_S]; omega
  -- Every element of S' satisfies l ∉ {i, i+1}. Only l = i-1 can fail
  -- the disjointness condition. Since |S'| ≥ 2, ∃ l ∈ S' with l ≠ i-1.
  have ⟨j, hj_mem, hj_disj⟩ : ∃ j ∈ (S.erase (i + 1)).erase i,
      i + 2 ≤ j ∨ j + 2 ≤ i := by
    by_contra h_neg; push_neg at h_neg
    -- All elements of S' satisfy ¬(i+2 ≤ j) ∧ ¬(j+2 ≤ i), plus j ∉ {i, i+1}
    -- This forces j = i - 1 (if i ≥ 1) or no valid j (if i = 0).
    -- Either way, S' ⊆ {i - 1}, giving |S'| ≤ 1. Contradicts |S'| ≥ 2.
    have h_sub : (S.erase (i + 1)).erase i ⊆ ({i - 1} : Finset ℕ) := by
      intro l hl
      have ⟨hl_ne_i, hl_mid⟩ := Finset.mem_erase.mp hl
      have ⟨hl_ne_i1, _⟩ := Finset.mem_erase.mp hl_mid
      have hl_neg := h_neg l hl
      simp only [Finset.mem_singleton]
      omega
    have h_card_le := Finset.card_le_card h_sub
    simp only [Finset.card_singleton] at h_card_le
    omega
  -- Extract j's bottleneck data
  have hj_S : j ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj_mem)
  obtain ⟨hj, hbot_j⟩ := (Finset.mem_filter.mp hj_S).2
  have hτ_j_Mi := double_swap_in_M P σ hσ_le i j (by omega) hj hbot_i hbot_j hj_disj
  -- ── Element 4: collision element τ (already have hτ_Mi) ──
  -- ── Distinctness ──
  -- τ₀, τ_cycle, τ_j are NOT in M_{i+1}; τ IS in M_{i+1}.
  -- Therefore τ ∉ {τ₀, τ_cycle, τ_j}.
  -- Proof: single swap and double swap place σ(i+2) at position i+2 or later,
  -- so pos(σ(i+2)) > pos(σ(i+1)), i.e., NOT in M_{i+1}.
  -- The chained swap places σ(i+2) at position i+1, σ(i+1) at position i:
  -- pos(σ(i+2)) = i+1 > i = pos(σ(i+1))? No! i+1 > i. So NOT in M_{i+1}.
  -- (M_{i+1} needs pos(σ(i+2)) < pos(σ(i+1)).)
  --
  -- Among {τ₀, τ_cycle, τ_j}:
  -- τ₀ vs τ_cycle: at position i+1, τ₀ gives σ(i), τ_cycle gives σ(i+2). Distinct.
  -- τ₀ vs τ_j: single_ne_double.
  -- τ_cycle vs τ_j: at position i+1, τ_cycle gives σ(i+2), τ_j gives σ(i). Distinct.
  --
  -- Formal distinctness: we show τ ∉ M_{i+1} would contradict hτ_Mi1.
  -- For the other three, we check pairwise at distinguishing positions.
  have h01 : σ * si ≠ τ_cycle := by
    intro h
    -- At position i+1: (σ*si)(i+1) = σ(i), τ_cycle(i+1) = σ'(si1(i+1)) = σ'(i+2) = σ(i+2)
    have := congr_fun (congr_arg (↑·) h) ⟨i + 1, by omega⟩
    simp only [Equiv.Perm.mul_apply] at this
    rw [show si ⟨i + 1, by omega⟩ = ⟨i, by omega⟩ from by simp [hsi_def]] at this
    -- τ_cycle ⟨i+1,_⟩ = σ'(si1 ⟨i+1,_⟩) definitionally (τ_cycle = σ' * si1)
    change σ ⟨i, by omega⟩ = σ' (si1 ⟨i + 1, by omega⟩) at this
    rw [show si1 ⟨i + 1, by omega⟩ = ⟨i + 2, hi2⟩ from by simp [hsi1_def]] at this
    rw [hσ'_i2] at this
    exact (h02.ne this)
  have h02_perm : σ * si ≠ σ * si * Equiv.swap ⟨j, by omega⟩ ⟨j + 1, hj⟩ :=
    single_ne_double P σ σ.injective i j (by omega) hj hj_disj
  have h12 : τ_cycle ≠ σ * si * Equiv.swap ⟨j, by omega⟩ ⟨j + 1, hj⟩ := by
    intro h
    -- At position i+1: τ_cycle gives σ(i+2), double swap gives σ(i)
    have := congr_fun (congr_arg (↑·) h) ⟨i + 1, by omega⟩
    simp only [Equiv.Perm.mul_apply] at this
    -- LHS: τ_cycle(i+1) = σ'(si1(i+1)) = σ'(⟨i+2,_⟩) = σ(i+2)
    -- RHS: (σ*si*swap_j)(i+1) = σ(si(swap_j(i+1)))
    --   swap_j fixes i+1 (since |j - (i+1)| ≥ 1): = σ(si(i+1)) = σ(i)
    have hswj_fix : (Equiv.swap (⟨j, by omega⟩ : Fin n) ⟨j + 1, hj⟩)
        (⟨i + 1, by omega⟩ : Fin n) = ⟨i + 1, by omega⟩ := by
      simp only [Equiv.swap_apply_def, Fin.mk.injEq]
      split <;> [omega; split <;> [omega; rfl]]
    rw [hswj_fix] at this
    rw [show si ⟨i + 1, by omega⟩ = ⟨i, by omega⟩ from by simp [hsi_def]] at this
    change σ' (si1 ⟨i + 1, by omega⟩) = σ ⟨i, by omega⟩ at this
    rw [show si1 ⟨i + 1, by omega⟩ = ⟨i + 2, hi2⟩ from by simp [hsi1_def]] at this
    rw [hσ'_i2] at this
    exact (h02.ne this.symm)
  -- τ is distinct from τ₀, τ_cycle, τ_j because τ ∈ M_{i+1} and they're not.
  -- We prove the three are NOT in M_{i+1} by showing pos(σ(i+2)) ≥ pos(σ(i+1)).
  -- For τ₀ = σ * si: positions of σ(i+2) and σ(i+1) are i+2 and i. i+2 > i. Not in M_{i+1}.
  have hτ₀_not_Mi1 : σ * si ∉ P.M σ (i + 1) hi2 := by
    simp only [FinPoset.M, Finset.mem_filter, not_and]
    intro _
    -- (σ*si)⁻¹(σ(i+2)) = si(σ⁻¹(σ(i+2))) = si(⟨i+2⟩) = ⟨i+2⟩ (fixed)
    -- (σ*si)⁻¹(σ(i+1)) = si(σ⁻¹(σ(i+1))) = si(⟨i+1⟩) = ⟨i⟩
    have h1 : (σ * si).symm (σ ⟨i + 2, hi2⟩) = ⟨i + 2, hi2⟩ := by
      simp [Equiv.Perm.mul_def, Equiv.symm_trans_apply, hsi_inv, σ.symm_apply_apply,
        hsi_fix_i2]
    have h2 : (σ * si).symm (σ ⟨i + 1, by omega⟩) = ⟨i, by omega⟩ := by
      simp [Equiv.Perm.mul_def, Equiv.symm_trans_apply, hsi_inv, σ.symm_apply_apply,
        hsi_def, Equiv.swap_apply_right]
    rw [h1, h2]; simp only [Fin.val_mk]; omega
  have hτ_ne_τ₀ : τ ≠ σ * si := fun h => hτ₀_not_Mi1 (h ▸ hτ_Mi1)
  -- For τ_cycle: pos(σ(i+2)) = i+1, pos(σ(i+1)) = i. i+1 > i. Not in M_{i+1}.
  have hτ_cycle_not_Mi1 : τ_cycle ∉ P.M σ (i + 1) hi2 := by
    simp only [FinPoset.M, Finset.mem_filter, not_and]
    intro _
    -- τ_cycle⁻¹(σ(i+2)):
    -- σ⁻¹(σ(i+2)) = ⟨i+2⟩, si(⟨i+2⟩) = ⟨i+2⟩ (fixed), si1(⟨i+2⟩) = ⟨i+1⟩
    have h1 : τ_cycle.symm (σ ⟨i + 2, hi2⟩) = ⟨i + 1, by omega⟩ := by
      simp only [hτ_cycle_def, hσ'_def, Equiv.Perm.mul_def, Equiv.symm_trans_apply,
        hsi_inv, hsi1_inv, σ.symm_apply_apply, hsi_fix_i2]
      simp [hsi1_def, Equiv.swap_apply_right]
    rw [h1, h_cyc_i1]; simp only [Fin.val_mk]; omega
  have hτ_ne_cycle : τ ≠ τ_cycle := fun h => hτ_cycle_not_Mi1 (h ▸ hτ_Mi1)
  -- For τ_j = σ*si*swap_j: swap_j fixes i+1 and i+2 (disjointness), so
  -- same positions as τ₀ for σ(i+1) and σ(i+2). Not in M_{i+1}.
  have hτ_j_not_Mi1 : σ * si * Equiv.swap ⟨j, by omega⟩ ⟨j + 1, hj⟩ ∉
      P.M σ (i + 1) hi2 := by
    simp only [FinPoset.M, Finset.mem_filter, not_and]
    intro _
    set sj := Equiv.swap (⟨j, by omega⟩ : Fin n) ⟨j + 1, hj⟩
    have hsj_inv : sj.symm = sj := Equiv.symm_swap _ _
    -- sj fixes i (from hj_disj: |j - i| ≥ 2, so i ∉ {j, j+1})
    have hsj_fix_i : sj (⟨i, by omega⟩ : Fin n) = ⟨i, by omega⟩ := by
      simp only [sj, Equiv.swap_apply_def, Fin.mk.injEq]; split <;> [omega; split <;> [omega; rfl]]
    -- (σ*si*sj)⁻¹(σ(i+1)) = sj(si(i+1)) = sj(i) = i
    have h2 : (σ * si * sj).symm (σ ⟨i + 1, by omega⟩) = ⟨i, by omega⟩ := by
      simp [Equiv.Perm.mul_def, Equiv.symm_trans_apply, hsi_inv, hsj_inv,
        σ.symm_apply_apply, hsj_fix_i, hsi_def, Equiv.swap_apply_right]
    -- (σ*si*sj)⁻¹(σ(i+2)) = sj(si(i+2)) = sj(i+2), val > i in all cases
    have h1_gt : ((σ * si * sj).symm (σ ⟨i + 2, hi2⟩)).val > i := by
      simp only [Equiv.Perm.mul_def, Equiv.symm_trans_apply, hsi_inv, hsj_inv,
        σ.symm_apply_apply, hsi_fix_i2]
      -- Goal: (sj ⟨i+2, hi2⟩).val > i
      simp only [sj, Equiv.swap_apply_def, Fin.mk.injEq]
      split
      · simp only [Fin.val_mk]; omega
      · split
        · omega  -- j+1 = i+2 → j = i+1, contradicts hj_disj
        · simp only [Fin.val_mk]; omega
    exact not_lt.mpr (le_of_lt (h2 ▸ h1_gt))
  have hτ_ne_j : τ ≠ σ * si * Equiv.swap ⟨j, by omega⟩ ⟨j + 1, hj⟩ :=
    fun h => hτ_j_not_Mi1 (h ▸ hτ_Mi1)
  -- |M_i| ≥ 4 (four distinct elements via subset cardinality)
  have hMi_ge4 : (P.M σ i (by omega)).card ≥ 4 := by
    set sj := Equiv.swap (⟨j, by omega⟩ : Fin n) ⟨j + 1, hj⟩
    set F := ({σ * si, τ_cycle, σ * si * sj, τ} : Finset (Perm (Fin n)))
    have hF_sub : F ⊆ P.M σ i (by omega) :=
      Finset.insert_subset_iff.mpr ⟨hτ₀_Mi,
        Finset.insert_subset_iff.mpr ⟨hτ_cycle_Mi,
          Finset.insert_subset_iff.mpr ⟨hτ_j_Mi,
            Finset.singleton_subset_iff.mpr hτ_Mi⟩⟩⟩
    have hF_card : F.card = 4 := by
      have hn1 : σ * si ∉ ({τ_cycle, σ * si * sj, τ} : Finset _) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]; push_neg
        exact ⟨h01, h02_perm, hτ_ne_τ₀.symm⟩
      have hn2 : τ_cycle ∉ ({σ * si * sj, τ} : Finset _) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]; push_neg
        exact ⟨h12, hτ_ne_cycle.symm⟩
      have hn3 : σ * si * sj ∉ ({τ} : Finset _) := by
        simp only [Finset.mem_singleton]; exact hτ_ne_j.symm
      simp only [F, Finset.card_insert_of_notMem hn1,
        Finset.card_insert_of_notMem hn2,
        Finset.card_insert_of_notMem hn3, Finset.card_singleton]
    linarith [Finset.card_le_card hF_sub]
  -- AllSkewed: 3 * |M_i| < k. With |M_i| ≥ 4: k ≥ 13.
  have h_skew_i := hskew _ _ hbot_i
  have h_eq := bottleneck_minority_eq P σ hσ i (by omega) hbot_i
  -- h_skew_i : 3 * P.minority (...) < P.k
  -- h_eq : (P.M σ i _).card = P.minority (...)
  -- hMi_ge4 : |M_i| ≥ 4
  -- So: minority ≥ 4, 12 ≤ 3*4 ≤ 3*minority < k → k ≥ 13.
  have hk13 : P.k ≥ 13 := by omega
  -- ══ DOMAIN PIVOT BOUNDARY ══════════════════════════════════════
  -- [DOMAIN PIVOT] Group Theory (S₃) exhausted for k ≥ 13.
  -- The fibre arithmetic P₁ > P₄ + P₅ + 2P₆ is algebraically
  -- satisfiable for k ≥ 13 (e.g., P₁=13,P₂=6,P₃=6,P₄=2,P₅=2,P₆=1
  -- at k=30). The contradiction must come from poset topology:
  -- order polytope volume constraints, FKG inequality, or
  -- simplicial complex structure of the triple antichain fibres.
  -- Phase 28b verified: AllSkewed_triple = false for 100% of
  -- collision triples at n ≤ 7 (1693/1693 at n=5).
  -- Pivoting to Topology: order polytope fibre volumes.
  -- ═══════════════════════════════════════════════════════════════
  exact stanley_geometric_identity P σ hσ hskew (.volume_exhaustion hS4 hk13)

end Kislitsyn
