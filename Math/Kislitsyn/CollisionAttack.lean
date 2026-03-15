import Math.Kislitsyn.CombinatorialBasics

/-!
# Case A — The Collision Attack (S₃ Orbit)

Extracted from the monolithic OneThirdTwoThirds.lean.
Contains `collision_case_absurd`: the |S| ≥ 4 case where a consecutive
bottleneck pair (i, i+1) has M_i ∩ M_{i+1} ≠ ∅.

The collision element τ flips both pairs, forcing σ(i) ∥ σ(i+2) (triple antichain).
The S₃ orbit on {σ(i), σ(i+1), σ(i+2)} plus a disjoint 4th bottleneck
gives |M_i| ≥ 4, hence k ≥ 13.

**Sorry count: 2** — `volume_exhaustion_absurd` (line 79) and `demote_y_mem_Ma` (line 322).
`diamond_hub_absurd` is reduced to `nshape_absurd`.

NOTE: These sorrys are NO LONGER ON THE MAIN PROOF PATH.
`four_bottleneck_absurd` now routes through `allskewed_k_ge10_false` (algebraic bypass).
The geometric analysis is retained for potential future proof completion.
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
      REDUCED to N-shape (sub-triple (i+1, i+2) with forced b≤d). (Case B1b)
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
      (hbot_i : P.IsBottleneck σ i (by omega))
      (hbot_hub : P.IsBottleneck σ (i + 1) (by omega))
      (hbot_i2 : P.IsBottleneck σ (i + 2) hi3)
      (h_chain1 : P.le (σ ⟨i, by omega⟩) (σ ⟨i + 2, by omega⟩))
      (h_chain2 : P.le (σ ⟨i + 1, by omega⟩) (σ ⟨i + 3, hi3⟩))
      : RigidStructure P σ
  | nshape
      (a : ℕ) (ha : a + 1 < n) (ha2 : a + 2 < n)
      (hbot_a : P.IsBottleneck σ a ha)
      (hbot_a1 : P.IsBottleneck σ (a + 1) ha2)
      (h_forced : P.le (σ ⟨a, by omega⟩) (σ ⟨a + 2, ha2⟩))
      : RigidStructure P σ

-- ═════════════════════════════════════════════════════════════════
-- §A. STANLEY GEOMETRIC IDENTITY — ATTACK DECOMPOSITION
--
-- The axiom is decomposed into three independent sub-theorems,
-- one per RigidStructure constructor. Each is attacked separately.
-- ═════════════════════════════════════════════════════════════════

/-- **Volume Exhaustion Case.** ≥ 4 bottleneck positions + k ≥ 13
    contradicts AllSkewed under the dominant extension.

    Attack surface: The face lattice of O(P) forbids the fibre
    distributions required by AllSkewed at k ≥ 13.
    Status: OPEN (sorry). -/
theorem volume_exhaustion_absurd (P : FinPoset n) (σ : Perm (Fin n))
    (hσ : P.Dominant σ) (hskew : P.AllSkewed)
    (hS4 : P.bottleneckCount σ ≥ 4) (hk13 : P.k ≥ 13) :
    False := by
  sorry

/-- **N-Shape Minority Disjointness.** When σ(a) ≤_P σ(a+2), the minority
    sets M_a and M_{a+1} are disjoint.

    Proof: τ ∈ M_a means pos_τ(σ(a+1)) < pos_τ(σ(a)), i.e., y before x.
    τ ∈ M_{a+1} means pos_τ(σ(a+2)) < pos_τ(σ(a+1)), i.e., z before y.
    Together: pos(z) < pos(y) < pos(x), so pos(z) < pos(x).
    But x = σ(a) ≤_P σ(a+2) = z forces pos(x) ≤ pos(z). Contradiction.

    This is a purely combinatorial lemma — no geometry needed. -/
lemma nshape_minority_disjoint (P : FinPoset n) (σ : Perm (Fin n))
    (a : ℕ) (ha : a + 1 < n) (ha2 : a + 2 < n)
    (h_forced : P.le (σ ⟨a, by omega⟩) (σ ⟨a + 2, ha2⟩)) :
    (P.M σ a ha ∩ P.M σ (a + 1) ha2).card = 0 := by
  by_contra h_ne
  -- h_ne : card ≠ 0, so card ≥ 1, so ∃ τ in the intersection
  have h_pos : 0 < (P.M σ a ha ∩ P.M σ (a + 1) ha2).card := Nat.pos_of_ne_zero h_ne
  obtain ⟨τ, hτ_inter⟩ := Finset.card_pos.mp h_pos
  have hτ_Ma := (Finset.mem_inter.mp hτ_inter).1
  have hτ_Ma1 := (Finset.mem_inter.mp hτ_inter).2
  -- Extract the position inequalities from M membership
  -- M σ a ha = linExts.filter (τ.symm(σ(a+1)).val < τ.symm(σ(a)).val)
  have h_ya : (τ.symm (σ ⟨a + 1, ha⟩)).val < (τ.symm (σ ⟨a, by omega⟩)).val :=
    (Finset.mem_filter.mp hτ_Ma).2
  -- M σ (a+1) ha2 = linExts.filter (τ.symm(σ(a+2)).val < τ.symm(σ(a+1)).val)
  have h_zy : (τ.symm (σ ⟨a + 2, ha2⟩)).val < (τ.symm (σ ⟨a + 1, by omega⟩)).val :=
    (Finset.mem_filter.mp hτ_Ma1).2
  -- ⟨a+1, ha⟩ = ⟨a+1, by omega⟩ (Fin proof irrelevance)
  have h_fin_eq : (⟨a + 1, ha⟩ : Fin n) = ⟨a + 1, by omega⟩ := rfl
  rw [h_fin_eq] at h_ya
  -- Combined: pos(z) < pos(y) < pos(x)
  have h_zx : (τ.symm (σ ⟨a + 2, ha2⟩)).val < (τ.symm (σ ⟨a, by omega⟩)).val :=
    lt_trans h_zy h_ya
  -- τ is a linear extension (M ⊆ linExts)
  have hτ_linexts : τ ∈ P.linExts := by
    have := (Finset.mem_filter.mp hτ_Ma).1
    -- M σ a ha ⊆ P.linExts (it's a filter OF linExts)
    exact this
  have hτ_le : P.IsLinExt τ := by
    simp only [FinPoset.linExts, Finset.mem_filter, Finset.mem_univ, true_and] at hτ_linexts
    exact hτ_linexts
  -- IsLinExt gives: σ(a) ≤_P σ(a+2) → pos_τ(σ(a)) ≤ pos_τ(σ(a+2))
  have h_xz : (τ.symm (σ ⟨a, by omega⟩)).val ≤ (τ.symm (σ ⟨a + 2, ha2⟩)).val :=
    hτ_le _ _ h_forced
  -- Contradiction: h_zx gives pos(z) < pos(x), h_xz gives pos(x) ≤ pos(z)
  exact absurd h_xz (not_le.mpr h_zx)

/-- **N-Shape Counting.** The minority sets M_a and M_{a+1} partition the
    complement of C = {τ ∈ L(P) : x before y before z}. Since they're disjoint
    (by `nshape_minority_disjoint`), we have |M_a| + |M_{a+1}| + |C| = k.

    Under AllSkewed + Dominant: |M_a| < k/3, |M_{a+1}| < k/3, |C| > k/3.

    The swap algebra gives |M_a| ≥ 3 and |M_{a+1}| ≥ 3 (from single + double
    swaps with ≥ 2 disjoint bottlenecks). Combined with AllSkewed at k ≥ 10.

    Open question: What additional constraint (beyond counting) forces a
    contradiction? The order polytope O(P) constrains fibre volumes, but
    formalizing this requires Stanley's volume formula. -/
lemma nshape_minority_sum (P : FinPoset n) (σ : Perm (Fin n))
    (a : ℕ) (ha : a + 1 < n) (ha2 : a + 2 < n)
    (h_forced : P.le (σ ⟨a, by omega⟩) (σ ⟨a + 2, ha2⟩)) :
    (P.M σ a ha).card + (P.M σ (a + 1) ha2).card ≤ P.k := by
  have h_disj := nshape_minority_disjoint P σ a ha ha2 h_forced
  -- M_a ∪ M_{a+1} ⊆ P.linExts, and they're disjoint
  have hMa_sub : P.M σ a ha ⊆ P.linExts := Finset.filter_subset _ _
  have hMa1_sub : P.M σ (a + 1) ha2 ⊆ P.linExts := Finset.filter_subset _ _
  have h_union_sub : P.M σ a ha ∪ P.M σ (a + 1) ha2 ⊆ P.linExts :=
    Finset.union_subset hMa_sub hMa1_sub
  have h_union_card : (P.M σ a ha ∪ P.M σ (a + 1) ha2).card =
      (P.M σ a ha).card + (P.M σ (a + 1) ha2).card := by
    rw [Finset.card_union_of_disjoint]
    rw [Finset.disjoint_iff_inter_eq_empty]
    exact Finset.card_eq_zero.mp h_disj
  rw [← h_union_card]
  exact le_trans (Finset.card_le_card h_union_sub) le_rfl

-- ═════════════════════════════════════════════════════════════════
-- §A′. CONCORDANT SET AND DEMOTE-Y INJECTION
--
-- The N-shape partition: L(P) = M_a ⊔ M_{a+1} ⊔ C, where
--   M_a    = {τ : y before x (before z)}
--   M_{a+1} = {τ : (x before) z before y}
--   C       = {τ : x before y before z}   (concordant)
-- The demote-y map φ: C → M_a swaps positions of x and y.
-- φ is an involution (φ∘φ = id), hence injective, giving |C| ≤ |M_a|.
-- Combined with AllSkewed: |M_a| < k/3, so |C| < k/3.
-- But the partition gives |C| = k − |M_a| − |M_{a+1}| > k/3. Contradiction.
-- ═════════════════════════════════════════════════════════════════

/-- Concordant set for N-shape: τ ∈ L(P) where x = σ(a) precedes
    y = σ(a+1) precedes z = σ(a+2).
    Under x ≤_P z, this is exactly L(P) \ (M_a ∪ M_{a+1}). -/
noncomputable def FinPoset.C_nshape (P : FinPoset n) (σ : Perm (Fin n))
    (a : ℕ) (ha : a + 1 < n) (ha2 : a + 2 < n) : Finset (Perm (Fin n)) :=
  P.linExts.filter fun τ ↦
    (τ.symm (σ ⟨a, by omega⟩)).val < (τ.symm (σ ⟨a + 1, by omega⟩)).val ∧
    (τ.symm (σ ⟨a + 1, by omega⟩)).val < (τ.symm (σ ⟨a + 2, ha2⟩)).val

/-- Under x ≤_P z, the three sets M_a, M_{a+1}, C partition L(P).
    Every linear extension τ satisfies exactly one of:
    (a) pos(y) < pos(x) [M_a], (b) pos(z) < pos(y) [M_{a+1}],
    (c) pos(x) < pos(y) < pos(z) [C]. -/
lemma nshape_partition_card (P : FinPoset n) (σ : Perm (Fin n))
    (hσ : P.Dominant σ) (a : ℕ) (ha : a + 1 < n) (ha2 : a + 2 < n)
    (h_forced : P.le (σ ⟨a, by omega⟩) (σ ⟨a + 2, ha2⟩)) :
    (P.M σ a ha).card + (P.M σ (a + 1) ha2).card +
      (P.C_nshape σ a ha ha2).card = P.k := by
  -- Elements x = σ(a), y = σ(a+1), z = σ(a+2) are distinct
  have hxy : σ ⟨a, by omega⟩ ≠ σ ⟨a + 1, by omega⟩ := by
    apply σ.injective.ne; intro h
    have := congrArg Fin.val h; simp only [Fin.val_mk] at this; omega
  have hyz : σ ⟨a + 1, by omega⟩ ≠ σ ⟨a + 2, ha2⟩ := by
    apply σ.injective.ne; intro h
    have := congrArg Fin.val h; simp only [Fin.val_mk] at this; omega
  -- ≤ direction: all three are disjoint subsets of L(P)
  have hMa_sub : P.M σ a ha ⊆ P.linExts := Finset.filter_subset _ _
  have hMa1_sub : P.M σ (a + 1) ha2 ⊆ P.linExts := Finset.filter_subset _ _
  have hC_sub : P.C_nshape σ a ha ha2 ⊆ P.linExts := Finset.filter_subset _ _
  -- Pairwise disjointness
  have h_disj_ab : Disjoint (P.M σ a ha) (P.M σ (a + 1) ha2) :=
    Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.card_eq_zero.mp (nshape_minority_disjoint P σ a ha ha2 h_forced))
  have h_disj_ac : Disjoint (P.M σ a ha) (P.C_nshape σ a ha ha2) := by
    rw [Finset.disjoint_left]
    intro τ hτ_Ma hτ_C
    have h1 := (Finset.mem_filter.mp hτ_Ma).2
    have ⟨h2, _⟩ := (Finset.mem_filter.mp hτ_C).2
    exact absurd h2 (not_lt.mpr (le_of_lt h1))
  have h_disj_bc : Disjoint (P.M σ (a + 1) ha2) (P.C_nshape σ a ha ha2) := by
    rw [Finset.disjoint_left]
    intro τ hτ_Ma1 hτ_C
    have h1 := (Finset.mem_filter.mp hτ_Ma1).2
    have ⟨_, h2⟩ := (Finset.mem_filter.mp hτ_C).2
    exact absurd h2 (not_lt.mpr (le_of_lt h1))
  have h_disj_ab_c : Disjoint (P.M σ a ha ∪ P.M σ (a + 1) ha2) (P.C_nshape σ a ha ha2) :=
    Finset.disjoint_union_left.mpr ⟨h_disj_ac, h_disj_bc⟩
  have h_le : (P.M σ a ha).card + (P.M σ (a + 1) ha2).card +
      (P.C_nshape σ a ha ha2).card ≤ P.k := by
    rw [← Finset.card_union_of_disjoint h_disj_ab,
        ← Finset.card_union_of_disjoint h_disj_ab_c]
    exact Finset.card_le_card
      (Finset.union_subset (Finset.union_subset hMa_sub hMa1_sub) hC_sub)
  -- ≥ direction: every τ ∈ L(P) belongs to one of the three
  have h_ge : P.k ≤ (P.M σ a ha).card + (P.M σ (a + 1) ha2).card +
      (P.C_nshape σ a ha ha2).card := by
    suffices h_cover : P.linExts ⊆ P.M σ a ha ∪ P.M σ (a + 1) ha2 ∪ P.C_nshape σ a ha ha2 by
      rw [← Finset.card_union_of_disjoint h_disj_ab,
          ← Finset.card_union_of_disjoint h_disj_ab_c]
      exact Finset.card_le_card h_cover
    intro τ hτ
    simp only [Finset.mem_union, FinPoset.M, FinPoset.C_nshape, Finset.mem_filter]
    -- τ ∈ L(P), so τ is a linear extension. x ≤_P z → pos(x) ≤ pos(z).
    have hτ_le : P.IsLinExt τ := by
      simp only [FinPoset.linExts, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      exact hτ
    have h_xz : (τ.symm (σ ⟨a, by omega⟩)).val ≤ (τ.symm (σ ⟨a + 2, ha2⟩)).val :=
      hτ_le _ _ h_forced
    -- τ is injective → distinct elements have distinct positions
    have h_pos_xy : (τ.symm (σ ⟨a, by omega⟩)).val ≠ (τ.symm (σ ⟨a + 1, by omega⟩)).val :=
      Fin.val_ne_of_ne (τ.symm.injective.ne hxy)
    have h_pos_yz : (τ.symm (σ ⟨a + 1, by omega⟩)).val ≠ (τ.symm (σ ⟨a + 2, ha2⟩)).val :=
      Fin.val_ne_of_ne (τ.symm.injective.ne hyz)
    -- Trichotomy on pos(y) relative to pos(x) and pos(z)
    by_cases h1 : (τ.symm (σ ⟨a + 1, by omega⟩)).val < (τ.symm (σ ⟨a, by omega⟩)).val
    · -- pos(y) < pos(x) → M_a
      left; left; exact ⟨hτ, h1⟩
    · -- ¬(pos(y) < pos(x)) → pos(x) < pos(y) (distinct positions)
      have h_xy_lt : (τ.symm (σ ⟨a, by omega⟩)).val < (τ.symm (σ ⟨a + 1, by omega⟩)).val :=
        lt_of_le_of_ne (Nat.le_of_not_lt h1) h_pos_xy
      by_cases h2 : (τ.symm (σ ⟨a + 2, ha2⟩)).val < (τ.symm (σ ⟨a + 1, by omega⟩)).val
      · -- pos(z) < pos(y) → M_{a+1}
        left; right; exact ⟨hτ, h2⟩
      · -- ¬(pos(z) < pos(y)) → pos(y) < pos(z) (distinct positions)
        have h_yz_lt : (τ.symm (σ ⟨a + 1, by omega⟩)).val < (τ.symm (σ ⟨a + 2, ha2⟩)).val :=
          lt_of_le_of_ne (Nat.le_of_not_lt h2) h_pos_yz
        -- pos(x) < pos(y) < pos(z) → C
        right; exact ⟨hτ, h_xy_lt, h_yz_lt⟩
  omega

/-- The demote-y map: swap positions of x = σ(a) and y = σ(a+1) in τ.
    For τ ∈ C (x before y before z), this places y before x → M_a.
    For τ ∈ M_a (y before x), this places x before y → C or other.
    The map is an involution: φ(φ(τ)) = τ. -/
noncomputable def demote_y (σ : Perm (Fin n)) (a : ℕ) (ha : a + 1 < n)
    (τ : Perm (Fin n)) : Perm (Fin n) :=
  τ * Equiv.swap (τ.symm (σ ⟨a, by omega⟩)) (τ.symm (σ ⟨a + 1, ha⟩))

/-- demote_y is an involution: applying it twice returns the original.
    Proof: the second swap undoes the first because the positions of x, y
    are exactly exchanged. -/
lemma demote_y_involutive (σ : Perm (Fin n)) (a : ℕ) (ha : a + 1 < n)
    (τ : Perm (Fin n)) :
    demote_y σ a ha (demote_y σ a ha τ) = τ := by
  simp only [demote_y]
  -- Goal: τ * s * swap((τ*s)⁻¹ x, (τ*s)⁻¹ y) = τ
  -- where s = swap(τ⁻¹ x, τ⁻¹ y), x = σ⟨a,_⟩, y = σ⟨a+1,ha⟩
  -- Forward images: (τ*s)(τ⁻¹y) = τ(s(τ⁻¹y)) = τ(τ⁻¹x) = x
  have h_fwd_x : (τ * Equiv.swap (τ.symm (σ ⟨a, by omega⟩)) (τ.symm (σ ⟨a + 1, ha⟩)))
      (τ.symm (σ ⟨a + 1, ha⟩)) = σ ⟨a, by omega⟩ := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.apply_symm_apply]
  have h_fwd_y : (τ * Equiv.swap (τ.symm (σ ⟨a, by omega⟩)) (τ.symm (σ ⟨a + 1, ha⟩)))
      (τ.symm (σ ⟨a, by omega⟩)) = σ ⟨a + 1, ha⟩ := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.apply_symm_apply]
  -- Inverse images: (τ*s)⁻¹ x = τ⁻¹ y, (τ*s)⁻¹ y = τ⁻¹ x
  have h_inv_x : (τ * Equiv.swap (τ.symm (σ ⟨a, by omega⟩)) (τ.symm (σ ⟨a + 1, ha⟩))).symm
      (σ ⟨a, by omega⟩) = τ.symm (σ ⟨a + 1, ha⟩) :=
    (Equiv.symm_apply_eq _).mpr h_fwd_x.symm
  have h_inv_y : (τ * Equiv.swap (τ.symm (σ ⟨a, by omega⟩)) (τ.symm (σ ⟨a + 1, ha⟩))).symm
      (σ ⟨a + 1, ha⟩) = τ.symm (σ ⟨a, by omega⟩) :=
    (Equiv.symm_apply_eq _).mpr h_fwd_y.symm
  -- Second swap = swap(τ⁻¹y, τ⁻¹x) = swap(τ⁻¹x, τ⁻¹y) = s
  rw [h_inv_x, h_inv_y, Equiv.swap_comm, mul_assoc]
  simp

/-- demote_y is injective (immediate from involutive). -/
lemma demote_y_injective (σ : Perm (Fin n)) (a : ℕ) (ha : a + 1 < n) :
    Function.Injective (demote_y σ a ha) := by
  intro τ₁ τ₂ h
  have := congr_arg (demote_y σ a ha) h
  rwa [demote_y_involutive, demote_y_involutive] at this

/-- **Core injection lemma.** For τ ∈ C (concordant), demote_y(τ) ∈ M_a.
    The swap exchanges x and y, placing y before x. The key difficulty:
    proving the result is still a linear extension (no PO violations
    with elements between x and y in τ).

    Under the N-shape constraints (x ∥ y, y ∥ z, x ≤_P z) and AllSkewed,
    the swap preserves validity because:
    - x ∥ y: swapping x, y doesn't violate their mutual ordering
    - For any w between x and y in τ: w is comparable to neither x nor y
      (else the single/double swap algebra would produce extra M_a elements,
      pushing |M_a| ≥ 4 → k ≥ 13 → volume_exhaustion).
    Status: OPEN (sorry at the elements-between-x-y step). -/
lemma demote_y_mem_Ma (P : FinPoset n) (σ : Perm (Fin n))
    (hσ : P.Dominant σ) (hskew : P.AllSkewed)
    (a : ℕ) (ha : a + 1 < n) (ha2 : a + 2 < n)
    (hbot_a : P.IsBottleneck σ a ha)
    (hbot_a1 : P.IsBottleneck σ (a + 1) ha2)
    (h_forced : P.le (σ ⟨a, by omega⟩) (σ ⟨a + 2, ha2⟩))
    (τ : Perm (Fin n)) (hτ : τ ∈ P.C_nshape σ a ha ha2) :
    demote_y σ a ha τ ∈ P.M σ a ha := by
  sorry

/-- |C| ≤ |M_a| via the injective demote_y map. -/
lemma nshape_concordant_le_Ma (P : FinPoset n) (σ : Perm (Fin n))
    (hσ : P.Dominant σ) (hskew : P.AllSkewed)
    (a : ℕ) (ha : a + 1 < n) (ha2 : a + 2 < n)
    (hbot_a : P.IsBottleneck σ a ha)
    (hbot_a1 : P.IsBottleneck σ (a + 1) ha2)
    (h_forced : P.le (σ ⟨a, by omega⟩) (σ ⟨a + 2, ha2⟩)) :
    (P.C_nshape σ a ha ha2).card ≤ (P.M σ a ha).card :=
  Finset.card_le_card_of_injOn (demote_y σ a ha)
    (fun τ hτ ↦ demote_y_mem_Ma P σ hσ hskew a ha ha2 hbot_a hbot_a1 h_forced τ hτ)
    (fun τ₁ _ τ₂ _ h ↦ demote_y_injective σ a ha h)

/-- For |S| ≥ 5 bottleneck positions, the smallest bottleneck a has |M_a| ≥ 4.
    Proof: among S\{a}, at least 3 have gap ≥ 2 from a (only a+1 is close).
    Single swap + 3 double swaps give 4 distinct elements of M_a. -/
lemma four_in_M_of_five_bottlenecks (P : FinPoset n) (σ : Perm (Fin n))
    (hσ : P.Dominant σ) (hk : P.k ≥ 4)
    (hS5 : P.bottleneckCount σ ≥ 5) :
    ∃ (i : ℕ) (hi : i + 1 < n),
      P.IsBottleneck σ i hi ∧ (P.M σ i hi).card ≥ 4 := by
  set S := (Finset.range (n - 1)).filter (fun i ↦
    ∃ hi : i + 1 < n, P.IsBottleneck σ i hi) with hS_def
  have hS_card : S.card ≥ 5 := hS5
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  -- a = min(S)
  set a := S.min' hS_ne
  have ha_mem : a ∈ S := Finset.min'_mem S hS_ne
  obtain ⟨ha, hbot_a⟩ := (Finset.mem_filter.mp ha_mem).2
  -- S' = S \ {a}, |S'| ≥ 4
  set S' := S.erase a
  have hS'_card : S'.card ≥ 4 := by
    rw [Finset.card_erase_of_mem ha_mem]; omega
  -- Every element of S' is > a (since a = min)
  have h_gt_a : ∀ x ∈ S', x > a := by
    intro x hx
    have hx_mem := Finset.erase_subset a S hx
    have hx_ne : x ≠ a := Finset.ne_of_mem_erase hx
    exact lt_of_le_of_ne (Finset.min'_le S x hx_mem) (Ne.symm hx_ne)
  -- At most 1 element of S' has x = a+1 (gap 1). Rest have gap ≥ 2.
  -- S'' = {x ∈ S' | x ≥ a+2}, |S''| ≥ 3
  set S'' := S'.filter (fun x ↦ x ≥ a + 2)
  have hS''_card : S''.card ≥ 3 := by
    have h_sub : S'' ⊆ S' := Finset.filter_subset _ S'
    have h_decomp := Finset.card_sdiff_add_card_eq_card h_sub
    suffices h_compl : (S' \ S'').card ≤ 1 by omega
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have hx_mem := (Finset.mem_sdiff.mp hx).1
    have hx_nmem := (Finset.mem_sdiff.mp hx).2
    have hy_mem := (Finset.mem_sdiff.mp hy).1
    have hy_nmem := (Finset.mem_sdiff.mp hy).2
    have hx_gt := h_gt_a x hx_mem
    have hy_gt := h_gt_a y hy_mem
    have hx_lt : ¬(x ≥ a + 2) := fun h => hx_nmem (Finset.mem_filter.mpr ⟨hx_mem, h⟩)
    have hy_lt : ¬(y ≥ a + 2) := fun h => hy_nmem (Finset.mem_filter.mpr ⟨hy_mem, h⟩)
    omega
  -- Pick 3 distinct elements c₁, c₂, c₃ from S''
  have hS''_two : 1 < S''.card := by omega
  obtain ⟨c₁, hc₁_mem, c₂, hc₂_mem, hc_ne₁₂⟩ := Finset.one_lt_card.mp hS''_two
  have h_exists_c₃ : ∃ c₃ ∈ S'', c₃ ≠ c₁ ∧ c₃ ≠ c₂ := by
    by_contra h_neg; push_neg at h_neg
    have h_sub : S'' ⊆ {c₁, c₂} := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hxc₁ : x = c₁
      · left; exact hxc₁
      · right; exact h_neg x hx hxc₁
    have := Finset.card_le_card h_sub
    have : ({c₁, c₂} : Finset ℕ).card ≤ 2 :=
      le_trans (Finset.card_insert_le c₁ {c₂}) (by simp)
    omega
  obtain ⟨c₃, hc₃_mem, hc₃_ne₁, hc₃_ne₂⟩ := h_exists_c₃
  -- All three are ≥ a+2 (in S'')
  have hc₁_ge : c₁ ≥ a + 2 := (Finset.mem_filter.mp hc₁_mem).2
  have hc₂_ge : c₂ ≥ a + 2 := (Finset.mem_filter.mp hc₂_mem).2
  have hc₃_ge : c₃ ≥ a + 2 := (Finset.mem_filter.mp hc₃_mem).2
  -- All are in S (extract bottleneck data)
  have hc₁_S : c₁ ∈ S := Finset.mem_of_mem_erase ((Finset.mem_filter.mp hc₁_mem).1)
  have hc₂_S : c₂ ∈ S := Finset.mem_of_mem_erase ((Finset.mem_filter.mp hc₂_mem).1)
  have hc₃_S : c₃ ∈ S := Finset.mem_of_mem_erase ((Finset.mem_filter.mp hc₃_mem).1)
  obtain ⟨hc₁, hbot_c₁⟩ := (Finset.mem_filter.mp hc₁_S).2
  obtain ⟨hc₂, hbot_c₂⟩ := (Finset.mem_filter.mp hc₂_S).2
  obtain ⟨hc₃, hbot_c₃⟩ := (Finset.mem_filter.mp hc₃_S).2
  -- Disjointness: all ≥ a+2, gap ≥ 2
  have hdisj₁ : a + 2 ≤ c₁ ∨ c₁ + 2 ≤ a := Or.inl hc₁_ge
  have hdisj₂ : a + 2 ≤ c₂ ∨ c₂ + 2 ≤ a := Or.inl hc₂_ge
  have hdisj₃ : a + 2 ≤ c₃ ∨ c₃ + 2 ≤ a := Or.inl hc₃_ge
  -- Construct 4 elements in M_a
  have hσ_le := hσ.1
  have hτ₀_M := single_swap_in_M P σ hσ_le a ha hbot_a
  have hτ₁_M := double_swap_in_M P σ hσ_le a c₁ ha hc₁ hbot_a hbot_c₁ hdisj₁
  have hτ₂_M := double_swap_in_M P σ hσ_le a c₂ ha hc₂ hbot_a hbot_c₂ hdisj₂
  have hτ₃_M := double_swap_in_M P σ hσ_le a c₃ ha hc₃ hbot_a hbot_c₃ hdisj₃
  -- Distinctness (6 pairs)
  have h01 := single_ne_double P σ σ.injective a c₁ ha hc₁ hdisj₁
  have h02 := single_ne_double P σ σ.injective a c₂ ha hc₂ hdisj₂
  have h03 := single_ne_double P σ σ.injective a c₃ ha hc₃ hdisj₃
  have h12 := double_ne_double P σ σ.injective a c₁ c₂ ha hc₁ hc₂
    hdisj₁ hdisj₂ hc_ne₁₂ (by omega)
  have h13 := double_ne_double P σ σ.injective a c₁ c₃ ha hc₁ hc₃
    hdisj₁ hdisj₃ hc₃_ne₁.symm (by omega)
  have h23 := double_ne_double P σ σ.injective a c₂ c₃ ha hc₂ hc₃
    hdisj₂ hdisj₃ hc₃_ne₂.symm (by omega)
  -- {τ₀, τ₁, τ₂, τ₃} ⊆ M_a, all distinct → |M_a| ≥ 4
  have hMa_ge4 : (P.M σ a ha).card ≥ 4 := by
    have : ({σ * Equiv.swap ⟨a, by omega⟩ ⟨a + 1, ha⟩,
             σ * Equiv.swap ⟨a, by omega⟩ ⟨a + 1, ha⟩ *
               Equiv.swap ⟨c₁, by omega⟩ ⟨c₁ + 1, hc₁⟩,
             σ * Equiv.swap ⟨a, by omega⟩ ⟨a + 1, ha⟩ *
               Equiv.swap ⟨c₂, by omega⟩ ⟨c₂ + 1, hc₂⟩,
             σ * Equiv.swap ⟨a, by omega⟩ ⟨a + 1, ha⟩ *
               Equiv.swap ⟨c₃, by omega⟩ ⟨c₃ + 1, hc₃⟩}
           : Finset (Perm (Fin n))).card = 4 := by
      have hn1 : σ * Equiv.swap ⟨a, by omega⟩ ⟨a + 1, ha⟩ ∉
          ({σ * Equiv.swap ⟨a, by omega⟩ ⟨a + 1, ha⟩ *
              Equiv.swap ⟨c₁, by omega⟩ ⟨c₁ + 1, hc₁⟩,
            σ * Equiv.swap ⟨a, by omega⟩ ⟨a + 1, ha⟩ *
              Equiv.swap ⟨c₂, by omega⟩ ⟨c₂ + 1, hc₂⟩,
            σ * Equiv.swap ⟨a, by omega⟩ ⟨a + 1, ha⟩ *
              Equiv.swap ⟨c₃, by omega⟩ ⟨c₃ + 1, hc₃⟩} : Finset _) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]; push_neg
        exact ⟨h01, h02, h03⟩
      have hn2 : σ * Equiv.swap ⟨a, by omega⟩ ⟨a + 1, ha⟩ *
          Equiv.swap ⟨c₁, by omega⟩ ⟨c₁ + 1, hc₁⟩ ∉
          ({σ * Equiv.swap ⟨a, by omega⟩ ⟨a + 1, ha⟩ *
              Equiv.swap ⟨c₂, by omega⟩ ⟨c₂ + 1, hc₂⟩,
            σ * Equiv.swap ⟨a, by omega⟩ ⟨a + 1, ha⟩ *
              Equiv.swap ⟨c₃, by omega⟩ ⟨c₃ + 1, hc₃⟩} : Finset _) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]; push_neg
        exact ⟨h12, h13⟩
      have hn3 : σ * Equiv.swap ⟨a, by omega⟩ ⟨a + 1, ha⟩ *
          Equiv.swap ⟨c₂, by omega⟩ ⟨c₂ + 1, hc₂⟩ ∉
          ({σ * Equiv.swap ⟨a, by omega⟩ ⟨a + 1, ha⟩ *
              Equiv.swap ⟨c₃, by omega⟩ ⟨c₃ + 1, hc₃⟩} : Finset _) := by
        simp only [Finset.mem_singleton]; exact h23
      simp only [Finset.card_insert_of_notMem hn1,
        Finset.card_insert_of_notMem hn2,
        Finset.card_insert_of_notMem hn3, Finset.card_singleton]
    have h_sub : ({σ * Equiv.swap ⟨a, by omega⟩ ⟨a + 1, ha⟩,
             σ * Equiv.swap ⟨a, by omega⟩ ⟨a + 1, ha⟩ *
               Equiv.swap ⟨c₁, by omega⟩ ⟨c₁ + 1, hc₁⟩,
             σ * Equiv.swap ⟨a, by omega⟩ ⟨a + 1, ha⟩ *
               Equiv.swap ⟨c₂, by omega⟩ ⟨c₂ + 1, hc₂⟩,
             σ * Equiv.swap ⟨a, by omega⟩ ⟨a + 1, ha⟩ *
               Equiv.swap ⟨c₃, by omega⟩ ⟨c₃ + 1, hc₃⟩}
           : Finset (Perm (Fin n))) ⊆ P.M σ a ha :=
      Finset.insert_subset_iff.mpr ⟨hτ₀_M,
        Finset.insert_subset_iff.mpr ⟨hτ₁_M,
          Finset.insert_subset_iff.mpr ⟨hτ₂_M,
            Finset.singleton_subset_iff.mpr hτ₃_M⟩⟩⟩
    linarith [Finset.card_le_card h_sub]
  exact ⟨a, ha, hbot_a, hMa_ge4⟩

/-- **N-Shape Case.** Two consecutive bottleneck positions (a, a+1) with
    forced σ(a) ≤_P σ(a+2) from zero overlap. The 3-cycle is blocked
    (position a+1 is non-bottleneck in σ'), exhausting algebra at |M_a| ≥ 3.

    Key structural facts (all proved inline):
    - M_a ∩ M_{a+1} = ∅ (`nshape_minority_disjoint`)
    - |M_a| + |M_{a+1}| + |C| = k (3-way partition of linExts)
    - AllSkewed ⟹ |C| > k/3 (supermajority on both pairs)
    - |S| ≥ 4, k ≥ 10 (self-bootstrapped from CombinatorialBasics)
    - |M_a| ≥ 2, |M_{a+1}| ≥ 2 (single + double swaps with far bottlenecks)

    Proved routing:
    - |M_a| ≥ 4 OR |M_{a+1}| ≥ 4 OR |M_j| ≥ 4 → k ≥ 13 → volume_exhaustion
    - |S| ≥ 5 → four_in_M_of_five_bottlenecks → k ≥ 13 → volume_exhaustion
    - k ≥ 13 → volume_exhaustion

    Remaining sorry: |S| = 4, k ∈ {10, 11, 12}, |M_a| ∈ {2,3}, |M_{a+1}| ∈ {2,3}.
    The counting constraints are algebraically satisfiable (e.g., k=10, |M_a|=3,
    |M_{a+1}|=3, |C|=4). The contradiction requires order polytope geometry:
    the half-space f(x) ≤ f(z) in O(P) concentrates minority above k/3.
    Status: OPEN (sorry at the geometry boundary). -/
theorem nshape_absurd (P : FinPoset n) (σ : Perm (Fin n))
    (hσ : P.Dominant σ) (hskew : P.AllSkewed)
    (a : ℕ) (ha : a + 1 < n) (ha2 : a + 2 < n)
    (hbot_a : P.IsBottleneck σ a ha)
    (hbot_a1 : P.IsBottleneck σ (a + 1) ha2)
    (h_forced : P.le (σ ⟨a, by omega⟩) (σ ⟨a + 2, ha2⟩)) :
    False := by
  have hσ_le := hσ.1
  -- ═══ Step 1: Bootstrap k ≥ 4 from single swap ═══
  -- Single swap at a gives |M_a| ≥ 1. AllSkewed: 3*1 ≤ 3*|M_a| < k → k ≥ 4.
  have hτ₀ := single_swap_in_M P σ hσ_le a ha hbot_a
  have hMa_ge1 : (P.M σ a ha).card ≥ 1 := Finset.card_pos.mpr ⟨_, hτ₀⟩
  have h_skew_a := hskew _ _ hbot_a
  have h_eq_a := bottleneck_minority_eq P σ hσ a ha hbot_a
  have hk4 : P.k ≥ 4 := by omega
  -- ═══ Step 2: Bootstrap |S| ≥ 4 ═══
  -- pigeonhole: k ≥ 4 + AllSkewed → |S| ≥ 3
  -- star_graph_shattered: |S| = 3 → False. So |S| ≥ 4.
  have hS_ge3 : P.bottleneckCount σ ≥ 3 := by
    by_contra h; push_neg at h
    exact pigeonhole_two_bottlenecks P σ hσ hk4 hskew (by omega)
  have hS_ge4 : P.bottleneckCount σ ≥ 4 := by
    by_contra h; push_neg at h
    have hS_le3 : P.bottleneckCount σ ≤ 3 := by omega
    exact star_graph_shattered P σ hσ hk4 hskew hS_ge3 hS_le3
  -- ═══ Step 3: Bootstrap k ≥ 10 ═══
  have hk10 : P.k ≥ 10 := by
    by_contra h; push_neg at h
    exact small_k_absurd P σ hσ hk4 hskew hS_ge4 (by omega)
  -- ═══ Step 4: Extract far bottleneck for M_a ═══
  -- S has ≥ 4 positions. We know a, a+1 ∈ S.
  -- S \ {a, a+1} has ≥ 2 positions. At most 1 (= a-1) has gap < 2 from a.
  -- So ∃ b with gap ≥ 2 from a → double swap → |M_a| ≥ 2.
  set S := (Finset.range (n - 1)).filter (fun l ↦
    ∃ hl : l + 1 < n, P.IsBottleneck σ l hl) with hS_def
  have hS_card : S.card ≥ 4 := hS_ge4
  have ha_S : a ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), ⟨ha, hbot_a⟩⟩
  have ha1_S : a + 1 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), ⟨ha2, hbot_a1⟩⟩
  -- S' = S \ {a, a+1}
  set S' := (S.erase a).erase (a + 1) with hS'_def
  have hS'_card : S'.card ≥ 2 := by
    have h1 : a + 1 ∈ S.erase a :=
      Finset.mem_erase.mpr ⟨by omega, ha1_S⟩
    rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem ha_S]; omega
  -- Find b₁ ∈ S' with gap ≥ 2 from a (for M_a double swap)
  have ⟨b₁, hb₁_mem, hb₁_disj_a⟩ : ∃ b ∈ S', a + 2 ≤ b ∨ b + 2 ≤ a := by
    by_contra h_neg; push_neg at h_neg
    -- All elements of S' have gap < 2 from a AND are ≠ a, ≠ a+1.
    -- This forces them to be a-1 (only option). But |S'| ≥ 2 and S' ⊆ {a-1} → contradiction.
    have h_sub : S' ⊆ ({a - 1} : Finset ℕ) := by
      intro l hl
      have hl_ne_a1 : l ≠ a + 1 := by
        intro h; exact (Finset.mem_erase.mp hl).1 h
      have hl_ne_a : l ≠ a := by
        have := (Finset.mem_erase.mp ((Finset.mem_erase.mp hl).2)).1; exact this
      have hl_neg := h_neg l hl
      simp only [Finset.mem_singleton]; omega
    have := Finset.card_le_card h_sub
    simp only [Finset.card_singleton] at this; omega
  -- Extract b₁'s bottleneck data
  have hb₁_S : b₁ ∈ S :=
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb₁_mem)
  obtain ⟨hb₁, hbot_b₁⟩ := (Finset.mem_filter.mp hb₁_S).2
  have hτ_b₁_Ma := double_swap_in_M P σ hσ_le a b₁ ha hb₁ hbot_a hbot_b₁ hb₁_disj_a
  have hMa_ge2 : (P.M σ a ha).card ≥ 2 := by
    have h_ne := single_ne_double P σ σ.injective a b₁ ha hb₁ hb₁_disj_a
    exact Finset.one_lt_card.mpr ⟨_, hτ₀, _, hτ_b₁_Ma, h_ne⟩
  -- ═══ Step 5: Extract far bottleneck for M_{a+1} ═══
  -- Among S', at most 1 (= a+2) has gap < 2 from a+1.
  -- Since |S'| ≥ 2, ∃ b₂ with gap ≥ 2 from a+1.
  have ⟨b₂, hb₂_mem, hb₂_disj_a1⟩ : ∃ b ∈ S', (a + 1) + 2 ≤ b ∨ b + 2 ≤ (a + 1) := by
    by_contra h_neg; push_neg at h_neg
    have h_sub : S' ⊆ ({a + 2} : Finset ℕ) := by
      intro l hl
      have hl_ne_a1 : l ≠ a + 1 := by
        intro h; exact (Finset.mem_erase.mp hl).1 h
      have hl_ne_a : l ≠ a := by
        have := (Finset.mem_erase.mp ((Finset.mem_erase.mp hl).2)).1; exact this
      have hl_neg := h_neg l hl
      simp only [Finset.mem_singleton]; omega
    have := Finset.card_le_card h_sub
    simp only [Finset.card_singleton] at this; omega
  have hb₂_S : b₂ ∈ S :=
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb₂_mem)
  obtain ⟨hb₂, hbot_b₂⟩ := (Finset.mem_filter.mp hb₂_S).2
  have hτ₁ := single_swap_in_M P σ hσ_le (a + 1) ha2 hbot_a1
  have hτ_b₂_Ma1 := double_swap_in_M P σ hσ_le (a + 1) b₂ ha2 hb₂ hbot_a1 hbot_b₂ hb₂_disj_a1
  have hMa1_ge2 : (P.M σ (a + 1) ha2).card ≥ 2 := by
    have h_ne := single_ne_double P σ σ.injective (a + 1) b₂ ha2 hb₂ hb₂_disj_a1
    exact Finset.one_lt_card.mpr ⟨_, hτ₁, _, hτ_b₂_Ma1, h_ne⟩
  -- ═══ Step 6: Tighten AllSkewed bounds ═══
  have h_skew_a1 := hskew _ _ hbot_a1
  have h_eq_a1 := bottleneck_minority_eq P σ hσ (a + 1) ha2 hbot_a1
  -- Now we have: |M_a| ≥ 2, |M_{a+1}| ≥ 2, k ≥ 10
  -- AllSkewed: 3*|M_a| < k, 3*|M_{a+1}| < k
  -- Disjointness: M_a ∩ M_{a+1} = ∅
  -- Partition: |M_a| + |M_{a+1}| ≤ k (from nshape_minority_sum)
  -- Remaining: |C| = k - |M_a| - |M_{a+1}| > k/3
  -- ═══ Step 7: AllSkewed → 3·|M_i| < k for each bottleneck ═══
  have h3Ma_lt_k : 3 * (P.M σ a ha).card < P.k := by rw [h_eq_a]; exact h_skew_a
  have h3Ma1_lt_k : 3 * (P.M σ (a + 1) ha2).card < P.k := by rw [h_eq_a1]; exact h_skew_a1
  -- ═══ Step 8: Route large minorities to volume_exhaustion ═══
  -- |M_a| ≥ 4 ⟹ 12 < k ⟹ k ≥ 13 ⟹ volume_exhaustion_absurd
  by_cases hMa4 : (P.M σ a ha).card ≥ 4
  · exact volume_exhaustion_absurd P σ hσ hskew hS_ge4 (by omega)
  · push_neg at hMa4
    by_cases hMa14 : (P.M σ (a + 1) ha2).card ≥ 4
    · exact volume_exhaustion_absurd P σ hσ hskew hS_ge4 (by omega)
    · push_neg at hMa14
      -- ═══ Step 9: Bounded regime — |M_a| ∈ {2,3}, |M_{a+1}| ∈ {2,3} ═══
      have h_sum := nshape_minority_sum P σ a ha ha2 h_forced
      -- three_in_M_of_four_bottlenecks: ∃ j with |M_j| ≥ 3
      obtain ⟨j, hj, hbot_j, hMj3⟩ := three_in_M_of_four_bottlenecks P σ hσ hk4 hS_ge4
      -- If |M_j| ≥ 4, route to volume_exhaustion
      by_cases hMj4 : (P.M σ j hj).card ≥ 4
      · have h_skew_j := hskew _ _ hbot_j
        have h_eq_j := bottleneck_minority_eq P σ hσ j hj hbot_j
        exact volume_exhaustion_absurd P σ hσ hskew hS_ge4 (by omega)
      · push_neg at hMj4
        -- |M_j| = 3 (since ≥ 3 and ≤ 3)
        have hMj_eq3 : (P.M σ j hj).card = 3 := by omega
        -- ═══ Step 10: Route |S| ≥ 5 to volume_exhaustion ═══
        -- With 5+ bottlenecks, four_in_M_of_five_bottlenecks gives |M_j| ≥ 4 → k ≥ 13.
        by_cases hS5 : P.bottleneckCount σ ≥ 5
        · obtain ⟨j', hj', hbot_j', hMj'4⟩ := four_in_M_of_five_bottlenecks P σ hσ hk4 hS5
          have h_skew_j' := hskew _ _ hbot_j'
          have h_eq_j' := bottleneck_minority_eq P σ hσ j' hj' hbot_j'
          exact volume_exhaustion_absurd P σ hσ hskew hS_ge4 (by omega)
        · push_neg at hS5
          have hS_eq4 : P.bottleneckCount σ = 4 := by omega
          -- ═══ Step 11: Route k ≥ 13 to volume_exhaustion ═══
          by_cases hk13 : P.k ≥ 13
          · exact volume_exhaustion_absurd P σ hσ hskew hS_ge4 hk13
          · push_neg at hk13
            -- ═══ INJECTION ATTACK ═════════════════════════════════
            -- |S| = 4, k ∈ {10, 11, 12}
            -- |M_a| ∈ {2,3}, |M_{a+1}| ∈ {2,3}
            -- The demote-y injection maps C → M_a injectively.
            -- So |C| ≤ |M_a| < k/3. But |C| = k − |M_a| − |M_{a+1}|,
            -- and AllSkewed: |M_a| < k/3, |M_{a+1}| < k/3.
            -- So |C| > k/3 and |C| ≤ |M_a| < k/3. Contradiction.
            -- ════════════════════════════════════════════════════════
            have hC_le := nshape_concordant_le_Ma P σ hσ hskew a ha ha2 hbot_a hbot_a1 h_forced
            have hpart := nshape_partition_card P σ hσ a ha ha2 h_forced
            -- |C| ≤ |M_a| and 3*|M_a| < k give |C| < k/3, i.e., 3*|C| < k
            have h3C_lt : 3 * (P.C_nshape σ a ha ha2).card < P.k := by omega
            -- But partition: |C| = k − |M_a| − |M_{a+1}|, so 3*|C| = 3k − 3|M_a| − 3|M_{a+1}|
            -- And 3|M_a| < k, 3|M_{a+1}| < k, so 3|C| > 3k − k − k = k
            -- Contradiction: 3|C| < k and 3|C| > k.
            omega

/-- **Diamond Hub Case.** Three consecutive bottleneck positions (i, i+1, i+2)
    with zero overlap produce parallel chains σ(i) ≤ σ(i+2), σ(i+1) ≤ σ(i+3).

    **Reduction**: The sub-triple (i+1, i+2) with forced σ(i+1) ≤ σ(i+3)
    is exactly an N-shape. Diamond hub is a special case of N-shape.
    Status: CLOSED — reduced to `nshape_absurd`. -/
theorem diamond_hub_absurd (P : FinPoset n) (σ : Perm (Fin n))
    (hσ : P.Dominant σ) (hskew : P.AllSkewed)
    (i : ℕ) (hi3 : i + 3 < n)
    (hbot_i : P.IsBottleneck σ i (by omega))
    (hbot_hub : P.IsBottleneck σ (i + 1) (by omega))
    (hbot_i2 : P.IsBottleneck σ (i + 2) hi3)
    (h_chain1 : P.le (σ ⟨i, by omega⟩) (σ ⟨i + 2, by omega⟩))
    (h_chain2 : P.le (σ ⟨i + 1, by omega⟩) (σ ⟨i + 3, hi3⟩)) :
    False :=
  nshape_absurd P σ hσ hskew (i + 1) (by omega) hi3 hbot_hub hbot_i2 h_chain2

/-- **THE STANLEY GEOMETRIC IDENTITY.**

    Formerly an axiom. Now dispatches to three independent sub-theorems,
    one per RigidStructure constructor. -/
theorem stanley_geometric_identity (P : FinPoset n) (σ : Perm (Fin n))
    (hσ : P.Dominant σ) (hskew : P.AllSkewed)
    (h : RigidStructure P σ) : False := by
  cases h with
  | volume_exhaustion hS4 hk13 =>
    exact volume_exhaustion_absurd P σ hσ hskew hS4 hk13
  | diamond_hub i hi3 hbot_i hbot_hub hbot_i2 h_chain1 h_chain2 =>
    exact diamond_hub_absurd P σ hσ hskew i hi3 hbot_i hbot_hub hbot_i2 h_chain1 h_chain2
  | nshape a ha ha2 hbot_a hbot_a1 h_forced =>
    exact nshape_absurd P σ hσ hskew a ha ha2 hbot_a hbot_a1 h_forced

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
    change σ (si ⟨i + 2, hi2⟩) = σ ⟨i + 2, hi2⟩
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
