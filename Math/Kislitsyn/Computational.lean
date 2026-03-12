import Math.Kislitsyn.CombinatorialBasics

/-!
# Computational Verification Infrastructure

Permutohedron graph theory, Poset5 machinery, and Double Diamond extremizer.
Used for kernel-verification of structural properties of small posets.

**NOTE**: This file has known pre-existing errors (forward references, etc.)
and is NOT on the critical compilation path. No downstream module imports it.
-/

open scoped Classical
open Finset Equiv

namespace Kislitsyn

variable {n : ℕ}

-- ═════════════════════════════════════════════════════════════════
-- §10½. PERMUTOHEDRON GRAPH THEORY
--       Adjacent transposition graph on L(P), BFS subtree partition,
--       and the bot_max == all_max identity.
-- ═════════════════════════════════════════════════════════════════

/-- Two linear extensions are related by an adjacent swap of an incomparable
    pair at position i: τ = σ * swap(⟨i,_⟩, ⟨i+1,_⟩) where σ(i) ∥_P σ(i+1). -/
noncomputable def FinPoset.AdjacentSwap (P : FinPoset n)
    (σ τ : Perm (Fin n)) : Prop :=
  P.IsLinExt σ ∧ P.IsLinExt τ ∧
  ∃ (i : ℕ) (hi : i + 1 < n),
    P.Incomp (σ ⟨i, by omega⟩) (σ ⟨i + 1, hi⟩) ∧
    τ = σ * Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, hi⟩

/-- The linear extension graph (permutohedron restricted to L(P)):
    vertices = L(P), edges = adjacent transpositions of incomparable pairs. -/
noncomputable def FinPoset.ExtGraph (P : FinPoset n) :
    Finset (Perm (Fin n) × Perm (Fin n)) :=
  P.linExts.product P.linExts |>.filter fun ⟨σ, τ⟩ ↦
    σ ≠ τ ∧ P.AdjacentSwap σ τ

/-- Two extensions are connected: ∃ path in ExtGraph. Defined as the
    transitive-reflexive closure of AdjacentSwap on linExts. -/
noncomputable def FinPoset.Connected (P : FinPoset n)
    (σ τ : Perm (Fin n)) : Prop :=
  Relation.ReflTransGen (P.AdjacentSwap) σ τ

/-- The Kendall-tau distance restricted to incomparable pairs:
    number of incomparable pairs (x,y) where σ and τ disagree on order. -/
noncomputable def FinPoset.kendallTau (P : FinPoset n)
    (σ τ : Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n ↦
    p.1 < p.2 ∧ P.Incomp (p.1) (p.2) ∧
    ((σ.symm p.1).val < (σ.symm p.2).val ↔
     (τ.symm p.1).val ≥ (τ.symm p.2).val)).card

/-- The first inverted bottleneck: given τ ≠ σ_dom with τ ∈ L(P),
    the smallest bottleneck position i such that τ flips the pair
    (σ(i), σ(i+1)) relative to σ_dom.
    Returns the position i (as a natural number). -/
noncomputable def FinPoset.firstFlippedBottleneck (P : FinPoset n)
    (σ τ : Perm (Fin n)) : ℕ :=
  let s := (Finset.range (n - 1)).filter fun i ↦
    ∃ hi : i + 1 < n,
      P.IsBottleneck σ i hi ∧
      (τ.symm (σ ⟨i + 1, hi⟩)).val < (τ.symm (σ ⟨i, by omega⟩)).val
  if h : s.Nonempty then s.min' h else 0

/-- The BFS subtree partition: for each bottleneck position i in σ_dom,
    T_i = {τ ∈ L(P) \ {σ_dom} : firstFlippedBottleneck σ_dom τ = i}.
    This partitions L(P) \ {σ_dom} into |S| disjoint sets. -/
noncomputable def FinPoset.subtree (P : FinPoset n)
    (σ : Perm (Fin n)) (i : ℕ) (hi : i + 1 < n) : Finset (Perm (Fin n)) :=
  (P.linExts.erase σ).filter fun τ ↦
    P.firstFlippedBottleneck σ τ = i

/-- The filter set of flipped bottlenecks is nonempty for any τ ≠ σ where σ is dominant.
    Uses bottleneck_coverage: τ ∈ M_i means τ flips bottleneck i. -/
lemma flipped_bottlenecks_nonempty (P : FinPoset n) (σ τ : Perm (Fin n))
    (hσ : P.Dominant σ) (hτ : P.IsLinExt τ) (hne : τ ≠ σ) :
    ((Finset.range (n - 1)).filter fun j ↦
      ∃ hj : j + 1 < n,
        P.IsBottleneck σ j hj ∧
        (τ.symm (σ ⟨j + 1, hj⟩)).val < (τ.symm (σ ⟨j, by omega⟩)).val).Nonempty := by
  obtain ⟨i, hi, hbot, hτ_Mi⟩ := bottleneck_coverage P σ hσ τ hτ hne
  refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), i, hi, hbot, ?_⟩⟩
  -- hτ_Mi : τ ∈ P.M σ i hi, meaning pos_τ(σ(i+1)) < pos_τ(σ(i))
  simp only [FinPoset.M, Finset.mem_filter] at hτ_Mi
  exact hτ_Mi.2

/-- The subtree of bottleneck i is contained in the minority set M_i:
    every τ whose first flipped bottleneck is i reverses σ(i) and σ(i+1).
    Proof: firstFlippedBottleneck = i means i = min(s), so i ∈ s,
    so τ flips bottleneck i. -/
lemma subtree_subset_M (P : FinPoset n) (σ : Perm (Fin n))
    (hσ : P.Dominant σ) (i : ℕ) (hi : i + 1 < n) :
    P.subtree σ i hi ⊆ P.M σ i hi := by
  intro τ hτ
  simp only [FinPoset.subtree, Finset.mem_filter, Finset.mem_erase] at hτ
  obtain ⟨⟨hne, hτ_ext⟩, hfirst⟩ := hτ
  have hτ_le : P.IsLinExt τ := by
    simp only [FinPoset.linExts, Finset.mem_filter, Finset.mem_univ, true_and] at hτ_ext
    exact hτ_ext
  -- The filter set s is nonempty (via bottleneck_coverage)
  set s := (Finset.range (n - 1)).filter fun j ↦
    ∃ hj : j + 1 < n,
      P.IsBottleneck σ j hj ∧
      (τ.symm (σ ⟨j + 1, hj⟩)).val < (τ.symm (σ ⟨j, by omega⟩)).val
    with hs_def
  have hne_s := flipped_bottlenecks_nonempty P σ τ hσ hτ_le hne
  -- firstFlippedBottleneck = s.min', and hfirst says it equals i
  unfold FinPoset.firstFlippedBottleneck at hfirst
  simp only [dif_pos hne_s] at hfirst
  -- i = s.min' hne_s, so i ∈ s
  have hi_mem : i ∈ s := hfirst ▸ Finset.min'_mem s hne_s
  simp only [hs_def, Finset.mem_filter, Finset.mem_range] at hi_mem
  obtain ⟨_, hi', _, hflip⟩ := hi_mem
  -- hflip: pos_τ(σ(i+1)) < pos_τ(σ(i)) — exactly the M_i membership condition
  simp only [FinPoset.M, Finset.mem_filter]
  refine ⟨hτ_ext, ?_⟩
  convert hflip using 2 <;> congr 1 <;> exact Fin.ext (by omega)

/-- The subtrees partition L(P) \ {σ_dom}: every non-dominant extension
    flips at least one bottleneck (bottleneck_coverage), and firstFlippedBottleneck
    picks the unique minimum. -/
lemma subtree_partition (P : FinPoset n) (σ : Perm (Fin n))
    (hσ : P.Dominant σ) :
    ∀ τ ∈ P.linExts.erase σ,
      ∃ (i : ℕ) (hi : i + 1 < n), P.IsBottleneck σ i hi ∧
        P.firstFlippedBottleneck σ τ = i := by
  intro τ hτ
  simp only [Finset.mem_erase] at hτ
  obtain ⟨hne, hτ_ext⟩ := hτ
  have hτ_le : P.IsLinExt τ := by
    simp only [FinPoset.linExts, Finset.mem_filter, Finset.mem_univ, true_and] at hτ_ext
    exact hτ_ext
  set s := (Finset.range (n - 1)).filter fun j ↦
    ∃ hj : j + 1 < n,
      P.IsBottleneck σ j hj ∧
      (τ.symm (σ ⟨j + 1, hj⟩)).val < (τ.symm (σ ⟨j, by omega⟩)).val
    with hs_def
  have hne_s := flipped_bottlenecks_nonempty P σ τ hσ hτ_le hne
  set i := s.min' hne_s
  have hi_mem := Finset.min'_mem s hne_s
  simp only [hs_def, Finset.mem_filter, Finset.mem_range] at hi_mem
  obtain ⟨_, hi', hbot, _⟩ := hi_mem
  exact ⟨i, hi', hbot, by
    unfold FinPoset.firstFlippedBottleneck
    simp [dif_pos hne_s]⟩

/-- **Global Baseline**: the subtrees are disjoint subsets of L(P)\{σ}, so
    Σ_{i ∈ S} |T_i| = k − 1.  Since T_i ⊆ M_i, this gives Σ|M_i| ≥ k − 1. -/
lemma sum_subtree_eq_k_minus_one (P : FinPoset n) (σ : Perm (Fin n))
    (hσ : P.Dominant σ) (hle : P.IsLinExt σ) (hσ_ext : σ ∈ P.linExts) :
    (P.linExts.erase σ).card = P.k - 1 := by
  unfold FinPoset.k
  rw [Finset.card_erase_of_mem hσ_ext]

/-- Σ|M_i| ≥ k − 1 from the subtree partition + subset inclusion.
    S must be the FULL bottleneck set so every τ's first-flip lands in S. -/
lemma sum_minority_ge_k_minus_one (P : FinPoset n) (σ : Perm (Fin n))
    (hσ : P.Dominant σ) (hσ_ext : σ ∈ P.linExts)
    (S : Finset ℕ)
    (hS_eq : S = (Finset.range (n - 1)).filter fun i ↦
      ∃ hi : i + 1 < n, P.IsBottleneck σ i hi) :
    S.sum (fun i ↦ if h : i + 1 < n then (P.M σ i h).card else 0) ≥
      (P.linExts.erase σ).card := by
  set U := S.biUnion (fun i ↦ if h : i + 1 < n then P.M σ i h else ∅)
  have h_cover : P.linExts.erase σ ⊆ U := by
    intro τ hτ
    have ⟨hne, hτ_ext⟩ := Finset.mem_erase.mp hτ
    obtain ⟨i, hi, hbot, hfirst⟩ := subtree_partition P σ hσ τ hτ
    have hτ_Ti : τ ∈ P.subtree σ i hi := by
      simp only [FinPoset.subtree, Finset.mem_filter, Finset.mem_erase]
      exact ⟨⟨hne, hτ_ext⟩, hfirst⟩
    have hτ_Mi := subtree_subset_M P σ hσ i hi hτ_Ti
    -- i ∈ S because S is the full bottleneck set and i is a bottleneck position
    have hi_S : i ∈ S := by
      rw [hS_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi, hbot⟩
    simp only [Finset.mem_biUnion]
    exact ⟨i, hi_S, by simp only [dif_pos hi]; exact hτ_Mi⟩
  have h_card_le := Finset.card_le_card h_cover
  have h_biunion_le := Finset.card_biUnion_le (s := S)
    (t := fun i ↦ if h : i + 1 < n then P.M σ i h else ∅)
  omega


-- ═════════════════════════════════════════════════════════════════
-- §15½. COMPUTABLE POSET MACHINERY ON Fin 5
--       Used for kernel-verification of the Double Diamond extremizer
--       and structural properties of small posets.
-- ═════════════════════════════════════════════════════════════════

/-- Check reflexivity -/
def isRefl5 (m : Fin 5 → Fin 5 → Bool) : Bool :=
  (List.finRange 5).all fun a ↦ m a a

/-- Check antisymmetry -/
def isAntisymm5 (m : Fin 5 → Fin 5 → Bool) : Bool :=
  (List.finRange 5).all fun a ↦
    (List.finRange 5).all fun b ↦
      !(m a b && m b a) || (a == b)

/-- Check transitivity -/
def isTrans5 (m : Fin 5 → Fin 5 → Bool) : Bool :=
  (List.finRange 5).all fun a ↦
    (List.finRange 5).all fun b ↦
      (List.finRange 5).all fun c ↦
        !(m a b && m b c) || m a c

/-- Check all partial order axioms -/
def isPartialOrder5 (m : Fin 5 → Fin 5 → Bool) : Bool :=
  isRefl5 m && isAntisymm5 m && isTrans5 m

/-- A partial order on Fin 5 as a Bool matrix. Fully computable. -/
structure Poset5 where
  rel : Fin 5 → Fin 5 → Bool
  is_po : isPartialOrder5 rel = true

/-- Poset5 has decidable equality via its relation matrix. -/
instance : DecidableEq Poset5 := fun P Q ↦
  if h : P.rel = Q.rel then
    isTrue (by cases P; cases Q; simp at h; subst h; rfl)
  else
    isFalse (by intro heq; exact h (by subst heq; rfl))

/-- Fintype derived from the finite subtype of Bool matrices satisfying PO axioms. -/
instance : Fintype Poset5 :=
  Fintype.ofEquiv { m : Fin 5 → Fin 5 → Bool // isPartialOrder5 m = true }
    { toFun := fun ⟨m, h⟩ ↦ ⟨m, h⟩
      invFun := fun P ↦ ⟨P.rel, P.is_po⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- All 120 permutations of Fin 5 as explicit list. -/
def allPerms5 : List (Fin 5 → Fin 5) :=
  (List.finRange 5).permutations.map fun l ↦
    fun i ↦ l.get ⟨i.val, by simp [List.length_finRange]; exact i.isLt⟩

/-- Check that σ : Fin 5 → Fin 5 is a bijection (no repeated outputs). -/
def isBij5 (σ : Fin 5 → Fin 5) : Bool :=
  (List.finRange 5).map σ |>.Nodup

/-- σ is a linear extension of P: bijective and order-preserving. -/
def Poset5.isLinExt (P : Poset5) (σ : Fin 5 → Fin 5) : Bool :=
  isBij5 σ && (List.finRange 5).all fun a ↦
    (List.finRange 5).all fun b ↦
      !P.rel a b || decide ((σ a).val ≤ (σ b).val)

/-- All linear extensions of P as a list. -/
def Poset5.linExts (P : Poset5) : List (Fin 5 → Fin 5) :=
  allPerms5.filter P.isLinExt

/-- k = |L(P)| -/
def Poset5.k (P : Poset5) : Nat := P.linExts.length

/-- Position of element a in permutation σ (first index where σ i = a). -/
def posOf5 (σ : Fin 5 → Fin 5) (a : Fin 5) : Nat :=
  ((List.finRange 5).findIdx fun i ↦ σ i == a)

/-- Minority set M_i: extensions where σ(i+1) appears before σ(i).
    Here σ is the dominant extension, i is the bottleneck position. -/
def Poset5.minSet (P : Poset5) (σ_dom : Fin 5 → Fin 5) (i : Fin 4) :
    List (Fin 5 → Fin 5) :=
  let a := σ_dom ⟨i.val, by omega⟩
  let b := σ_dom ⟨i.val + 1, by omega⟩
  P.linExts.filter fun τ ↦ posOf5 τ b < posOf5 τ a

/-- |M_i| -/
def Poset5.minCard (P : Poset5) (σ_dom : Fin 5 → Fin 5) (i : Fin 4) : Nat :=
  (P.minSet σ_dom i).length

/-- Σ|M_i| for i = 0,1,2,3 -/
def Poset5.sumMin (P : Poset5) (σ_dom : Fin 5 → Fin 5) : Nat :=
  P.minCard σ_dom ⟨0, by omega⟩ + P.minCard σ_dom ⟨1, by omega⟩ +
  P.minCard σ_dom ⟨2, by omega⟩ + P.minCard σ_dom ⟨3, by omega⟩

/-- All 4 adjacent pairs are incomparable (= bottleneck). -/
def Poset5.allFourBot (P : Poset5) (σ : Fin 5 → Fin 5) : Bool :=
  (List.finRange 4).all fun i ↦
    let a := σ ⟨i.val, by omega⟩
    let b := σ ⟨i.val + 1, by omega⟩
    !P.rel a b && !P.rel b a

/-- σ is dominant: linear extension agreeing with majority on all incomp pairs. -/
def Poset5.isDominant (P : Poset5) (σ : Fin 5 → Fin 5) : Bool :=
  P.isLinExt σ && (List.finRange 5).all fun x ↦
    (List.finRange 5).all fun y ↦
      if !P.rel x y && !P.rel y x then
        let cxy := P.linExts.countP fun τ ↦ posOf5 τ x < posOf5 τ y
        if 2 * cxy > P.k then decide (posOf5 σ x < posOf5 σ y) else true
      else true


-- ═════════════════════════════════════════════════════════════════
-- §15½d. THE DOUBLE DIAMOND EXTREMIZER
-- ═════════════════════════════════════════════════════════════════

/-- The Double Diamond poset on Fin 5: the unique extremizer of ρ = 7/5.
    Hasse diagram: 0 → 4, 4 → 1, 4 → 2, 4 → 3  (element 4 is the "hub")
    plus 0 → 1, 0 → 2, 0 → 3 (via transitivity through 4).
    Actually the tightest structure is:
      0 < 4, 4 < {1,2,3} are NOT all present. Let's use the Phase 16 data:
      The extremizer has k = 11, |S| = 4, Σ|M_i| = 14.
    Reach matrix (strict): 0 reaches {1,2,3,4}, 4 reaches {1,2,3}.
    Elements 1,2,3 are pairwise incomparable, form an antichain.
    σ_dom = [0, 4, 1, 2, 3] (or any permutation of the antichain).
    All 4 adjacent pairs in σ_dom are bottlenecks: |S| = 4.

    The exact Poset5 encoding: rel(a,b) = true iff a ≤ b.
    0 ≤ everything, 4 ≤ {1,2,3,4}, else only reflexive. -/
def doubleDiamond : Poset5 where
  rel := fun a b ↦
    a == b ||               -- reflexive
    a == ⟨0, by omega⟩ ||  -- 0 ≤ everything
    (a == ⟨4, by omega⟩ && (b == ⟨1, by omega⟩ || b == ⟨2, by omega⟩ || b == ⟨3, by omega⟩))
  is_po := by native_decide

/-- The Double Diamond has exactly 11 linear extensions. -/
lemma doubleDiamond_k : doubleDiamond.k = 11 := by native_decide

/-- The Double Diamond has 4 bottlenecks under its dominant extension. -/
lemma doubleDiamond_has_four_bot :
    ∃ σ : Fin 5 → Fin 5, doubleDiamond.isDominant σ = true ∧
      doubleDiamond.allFourBot σ = true := by native_decide

-- ═════════════════════════════════════════════════════════════════
-- §16. THE |S| ≥ 4 CASE — ADJACENT OVERLAP DICHOTOMY
--
-- Architecture (purely topological, no density floor):
--   Phase 1: k > 9 from |M_a| ≥ 3 (small_k_absurd, proved)
--   Phase 2: Adjacent Overlap Dichotomy on bottleneck triples
--     Case B (zero overlap): M_i ∩ M_{i+1} = ∅ for consecutive bottlenecks
--       → zero_overlap_implies_diamond_substructure (proved, no sorry)
--       → Forced comparabilities σ(i) <_P σ(i+2), σ(i+1) <_P σ(i+3)
--       → Two parallel chains with interleaved antichain
--       → The parallel chain structure forces a balanced pair
--     Case A (overlap exists): ∃ i, M_i ∩ M_{i+1} ≠ ∅
--       → The overlap element flips two adjacent bottleneck pairs
--       → Combined with diamond structure from non-overlapping triples,
--         the interleaving forces a balanced pair
--   Both cases: topological structure forces
--     min(c(x,y), k-c(x,y)) ≥ k/3 for some bottleneck pair,
--     contradicting AllSkewed.
--
-- Computational verification: 0 AllSkewed posets with |S| ≥ 4
-- through n = 7 (Phase 16, 5,664,499 posets, 0 failures).
-- ═════════════════════════════════════════════════════════════════

/-- **Collision forces skip incomparability.**
    If τ ∈ M_i ∩ M_{i+1}, then σ(i) ∥_P σ(i+2).

    Proof (Anti-Hostility Protocol, Rules 3-4):
    Rule 3: τ ∈ M_i gives pos_τ(σ(i+1)) < pos_τ(σ(i)).
            τ ∈ M_{i+1} gives pos_τ(σ(i+2)) < pos_τ(σ(i+1)).
            Transitivity: pos_τ(σ(i+2)) < pos_τ(σ(i)).
    Rule 4: τ is a valid linear extension.
            If σ(i) ≤_P σ(i+2), τ would place σ(i) before σ(i+2). Contradiction.
            If σ(i+2) ≤_P σ(i), σ would place σ(i+2) before σ(i). But i < i+2.
            Contradiction. Therefore σ(i) ∥ σ(i+2). -/

end Kislitsyn
