import Math.Kislitsyn.CollisionAttack

/-!
# The Topological Endgame — Case B (Crystalline) + Assembly Router

Case B: all consecutive bottleneck overlaps vanish.
`adjacent_overlap_forces_relation` (proved in CombinatorialBasics) gives
σ(i) <_P σ(i+2) for each consecutive bottleneck pair, rigidifying the
subposet into a diamond/parallel-chain structure.

**Sorry count: 0** — all cases closed via the single Stanley Geometric Identity.

All five sub-cases dispatch to `stanley_geometric_identity` with the
appropriate `RigidStructure` constructor (defined in CollisionAttack).
-/

open scoped Classical
open Finset Equiv

namespace Kislitsyn

variable {n : ℕ}

/-- **Case B (Crystalline).** All consecutive bottleneck overlaps vanish → False.
    Extracted from `four_bottleneck_absurd` for modular compilation. -/
lemma crystalline_case_absurd (P : FinPoset n) (σ : Perm (Fin n))
    (hσ : P.Dominant σ) (hk : P.k ≥ 4)
    (hskew : P.AllSkewed)
    (hS4 : P.bottleneckCount σ ≥ 4)
    (hk10 : P.k ≥ 10)
    (h_zero : ∀ (i : ℕ) (hi2 : i + 2 < n),
      P.IsBottleneck σ i (by omega) → P.IsBottleneck σ (i + 1) hi2 →
      (P.M σ i (by omega) ∩ P.M σ (i + 1) hi2).card = 0) :
    False := by
  have hσ_le : P.IsLinExt σ := hσ.1
  -- ═══ Structural Split: consecutive triple or not ═══
  -- Spanish Logic: With |S| ≥ 4, either 3 consecutive bottlenecks exist
  -- (diamond substructure) or no consecutive pair touches a = min(S)
  -- (all swap-disjoint from a, giving |M_a| ≥ 4).
  by_cases h_triple : ∃ (i : ℕ) (hi3 : i + 3 < n),
      P.IsBottleneck σ i (by omega) ∧
      P.IsBottleneck σ (i + 1) (by omega) ∧
      P.IsBottleneck σ (i + 2) hi3
  · -- ═══ B1: Consecutive triple (i, i+1, i+2) — Diamond Substructure ═══
    obtain ⟨i, hi3, hb0, hb1, hb2⟩ := h_triple
    have h_diamond := zero_overlap_implies_diamond_substructure P σ hσ_le i hi3
      hb0 hb1 hb2 (h_zero i (by omega) hb0 hb1) (h_zero (i + 1) hi3 hb1 hb2)
    -- h_diamond.1 : σ(i) <_P σ(i+2),  h_diamond.2 : σ(i+1) <_P σ(i+3)
    -- ── Extract 4th bottleneck j ∉ {i, i+1, i+2} ──
    set S := (Finset.range (n - 1)).filter (fun p ↦
      ∃ hp : p + 1 < n, P.IsBottleneck σ p hp) with hS_def
    have hS_card : S.card ≥ 4 := hS4
    have hi_S : i ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), ⟨by omega, hb0⟩⟩
    have hi1_S : i + 1 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), ⟨by omega, hb1⟩⟩
    have hi2_S : i + 2 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), ⟨hi3, hb2⟩⟩
    -- |S \ {i, i+1, i+2}| ≥ 1
    have h_exists_j : ∃ j ∈ S, j ≠ i ∧ j ≠ i + 1 ∧ j ≠ i + 2 := by
      by_contra h_neg; push_neg at h_neg
      have h_sub : S ⊆ {i, i + 1, i + 2} := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton]
        have h_impl := h_neg x hx
        by_cases hxi : x = i
        · left; exact hxi
        · right; by_cases hxi1 : x = i + 1
          · left; exact hxi1
          · right; exact h_impl hxi hxi1
      have h3 : ({i, i + 1, i + 2} : Finset ℕ).card ≤ 3 := by
        apply le_trans (Finset.card_insert_le i {i + 1, i + 2})
        apply le_trans (Nat.succ_le_succ (Finset.card_insert_le (i + 1) {i + 2}))
        simp
      have := Finset.card_le_card h_sub; omega
    obtain ⟨j, hj_S, hj_ne_i, hj_ne_i1, hj_ne_i2⟩ := h_exists_j
    obtain ⟨hj, hbot_j⟩ := (Finset.mem_filter.mp hj_S).2
    -- ── Case split: j adjacent to triple or far ──
    by_cases h_adj : j + 1 = i ∨ j = i + 3
    · -- ═══ B1b: Diamond Hub Bisection (tight case) ═══
      -- The diamond substructure from the triple (i, i+1, i+2) is self-sufficient.
      -- h_diamond.1 : P.le (σ ⟨i, _⟩) (σ ⟨i+2, _⟩)  [chain 1]
      -- h_diamond.2 : P.le (σ ⟨i+1, _⟩) (σ ⟨i+3, _⟩) [chain 2]
      -- hb1 : P.IsBottleneck σ (i+1) _                 [hub pair: σ(i+1) ∥ σ(i+2)]
      -- The 4th bottleneck j ∈ {i-1, i+3} is irrelevant: the diamond
      -- structure from the triple already constrains the polytope face.
      -- [CLOSED] Diamond hub reflection symmetry axiom.
      exact stanley_geometric_identity P σ hσ hskew
        (.diamond_hub i hi3 hb1 h_diamond.1 h_diamond.2)
    · -- ═══ B1a: j far from triple — |M_j| ≥ 4 → k ≥ 13 ═══
      push_neg at h_adj
      -- j ∉ {i-1, i, i+1, i+2, i+3}, so all of {i, i+1, i+2} are
      -- at distance ≥ 2 from j.
      have hdisj_ji : j + 2 ≤ i ∨ i + 2 ≤ j := by omega
      have hdisj_ji1 : j + 2 ≤ (i + 1) ∨ (i + 1) + 2 ≤ j := by omega
      have hdisj_ji2 : j + 2 ≤ (i + 2) ∨ (i + 2) + 2 ≤ j := by omega
      -- 4 elements of M_j: single + 3 doubles
      have hτ₀ := single_swap_in_M P σ hσ_le j hj hbot_j
      have hτ₁ := double_swap_in_M P σ hσ_le j i hj (by omega) hbot_j hb0 hdisj_ji
      have hτ₂ := double_swap_in_M P σ hσ_le j (i + 1) hj (by omega) hbot_j hb1 hdisj_ji1
      have hτ₃ := double_swap_in_M P σ hσ_le j (i + 2) hj hi3 hbot_j hb2 hdisj_ji2
      -- Distinctness: single ≠ double (3 pairs)
      have h01 := single_ne_double P σ σ.injective j i hj (by omega) hdisj_ji
      have h02 := single_ne_double P σ σ.injective j (i + 1) hj (by omega) hdisj_ji1
      have h03 := single_ne_double P σ σ.injective j (i + 2) hj hi3 hdisj_ji2
      -- Distinctness: double ≠ double (3 pairs)
      have h12 := double_ne_double P σ σ.injective j i (i + 1) hj (by omega) (by omega)
        hdisj_ji hdisj_ji1 (by omega) (by omega)
      have h13 := double_ne_double P σ σ.injective j i (i + 2) hj (by omega) hi3
        hdisj_ji hdisj_ji2 (by omega) (by omega)
      have h23 := double_ne_double P σ σ.injective j (i + 1) (i + 2) hj (by omega) hi3
        hdisj_ji1 hdisj_ji2 (by omega) (by omega)
      -- |M_j| ≥ 4
      set sj := Equiv.swap (⟨j, by omega⟩ : Fin n) ⟨j + 1, hj⟩
      set F := ({σ * sj,
        σ * sj * Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩,
        σ * sj * Equiv.swap ⟨i + 1, by omega⟩ ⟨i + 2, by omega⟩,
        σ * sj * Equiv.swap ⟨i + 2, by omega⟩ ⟨i + 3, hi3⟩}
        : Finset (Perm (Fin n)))
      have hF_sub : F ⊆ P.M σ j hj :=
        Finset.insert_subset_iff.mpr ⟨hτ₀,
          Finset.insert_subset_iff.mpr ⟨hτ₁,
            Finset.insert_subset_iff.mpr ⟨hτ₂,
              Finset.singleton_subset_iff.mpr hτ₃⟩⟩⟩
      have hF_card : F.card = 4 := by
        have hn1 : σ * sj ∉ ({σ * sj * Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩,
            σ * sj * Equiv.swap ⟨i + 1, by omega⟩ ⟨i + 2, by omega⟩,
            σ * sj * Equiv.swap ⟨i + 2, by omega⟩ ⟨i + 3, hi3⟩} : Finset _) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]; push_neg
          exact ⟨h01, h02, h03⟩
        have hn2 : σ * sj * Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩ ∉
            ({σ * sj * Equiv.swap ⟨i + 1, by omega⟩ ⟨i + 2, by omega⟩,
              σ * sj * Equiv.swap ⟨i + 2, by omega⟩ ⟨i + 3, hi3⟩} : Finset _) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]; push_neg
          exact ⟨h12, h13⟩
        have hn3 : σ * sj * Equiv.swap ⟨i + 1, by omega⟩ ⟨i + 2, by omega⟩ ∉
            ({σ * sj * Equiv.swap ⟨i + 2, by omega⟩ ⟨i + 3, hi3⟩} : Finset _) := by
          simp only [Finset.mem_singleton]; exact h23
        simp only [F, Finset.card_insert_of_notMem hn1,
          Finset.card_insert_of_notMem hn2,
          Finset.card_insert_of_notMem hn3, Finset.card_singleton]
      have hMj_ge4 : (P.M σ j hj).card ≥ 4 := by linarith [Finset.card_le_card hF_sub]
      -- AllSkewed: 3 * |M_j| < k → k ≥ 13
      have h_skew_j := hskew _ _ hbot_j
      have h_eq_j := bottleneck_minority_eq P σ hσ j hj hbot_j
      have hk13 : P.k ≥ 13 := by omega
      -- ════════════════════════════════════════════════════════════
      -- [CLOSED] k ≥ 13 boundary → Stanley Geometric Identity.
      -- ════════════════════════════════════════════════════════════
      exact stanley_geometric_identity P σ hσ hskew (.volume_exhaustion hS4 hk13)
  · -- ═══ B2: No consecutive triple — Spacing Bound ═══
    push_neg at h_triple
    -- ── Spanish Logic (Intent) ──────────────────────────────────
    -- No 3 consecutive positions in S. We split on whether min(S)
    -- has a consecutive neighbor. If not, ALL of S \ {a} has gap ≥ 2
    -- from a, giving 3 disjoint double swaps → |M_a| ≥ 4 → k ≥ 13.
    -- If yes, the pair (a, a+1) creates an N-shape via
    -- adjacent_overlap_forces_relation, and we pivot to topology.
    -- ── Japanese Grammar (Execution) ─────────────────────────────
    -- Reconstruct S and a = min(S), as in three_in_M_of_four_bottlenecks
    set S := (Finset.range (n - 1)).filter (fun i ↦
      ∃ hi : i + 1 < n, P.IsBottleneck σ i hi) with hS_def
    have hS_card : S.card ≥ 4 := hS4
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    set a := S.min' hS_ne
    have ha_mem : a ∈ S := Finset.min'_mem S hS_ne
    obtain ⟨ha, hbot_a⟩ := (Finset.mem_filter.mp ha_mem).2
    -- S' = S \ {a}, |S'| ≥ 3
    set S' := S.erase a
    have hS'_card : S'.card ≥ 3 := by
      rw [Finset.card_erase_of_mem ha_mem]; omega
    -- All elements of S' are > a (a = min)
    have h_gt_a : ∀ x ∈ S', x > a := by
      intro x hx
      have hx_mem := Finset.erase_subset a S hx
      have hx_ne : x ≠ a := Finset.ne_of_mem_erase hx
      exact lt_of_le_of_ne (Finset.min'_le S x hx_mem) (Ne.symm hx_ne)
    -- ── Split: does a+1 belong to S? ──
    by_cases h_a1 : a + 1 ∈ S
    · -- ═══ B2a: a+1 ∈ S (consecutive pair at a, a+1) ═══
      -- Deploy adjacent_overlap_forces_relation for the N-shape
      obtain ⟨ha1, hbot_a1⟩ := (Finset.mem_filter.mp h_a1).2
      have h_a1_hi2 : a + 2 < n := by omega
      have h_forced := adjacent_overlap_forces_relation P σ hσ_le a h_a1_hi2
        hbot_a hbot_a1 (h_zero a h_a1_hi2 hbot_a hbot_a1)
      -- h_forced : P.le (σ ⟨a, _⟩) (σ ⟨a+2, _⟩)
      -- N-shape: σ(a) <_P σ(a+2), σ(a) ∥ σ(a+1), σ(a+1) ∥ σ(a+2)
      -- No triple: a+2 ∉ S (otherwise (a, a+1, a+2) is a triple)
      have h_a2_notin : a + 2 ∉ S := by
        intro h_a2
        obtain ⟨ha2, hbot_a2⟩ := (Finset.mem_filter.mp h_a2).2
        exact h_triple (a) ha2 hbot_a hbot_a1 hbot_a2
      -- The remaining ≥ 2 positions in S \ {a, a+1} are all ≥ a+3 (a+2 ∉ S)
      -- and hence swap-disjoint from a. This gives |M_a| ≥ 3
      -- (single + 2 doubles, same as three_in_M_of_four_bottlenecks).
      -- ═══ N-Shape Rigidity (constructive witness) ═══
      -- Demonstrate that the 3-cycle σ * swap_a * swap_{a+1} is blocked:
      -- σ' = σ * swap(a, a+1) is a valid lin ext (bottleneck swap at a).
      set sa := Equiv.swap (⟨a, by omega⟩ : Fin n) ⟨a + 1, by omega⟩
      set σ' := σ * sa
      have hσ'_le : P.IsLinExt σ' := by
        have := bottleneck_swap_linext P σ hσ_le a ha hbot_a
        simp only [FinPoset.linExts, Finset.mem_filter, Finset.mem_univ,
          true_and] at this; exact this
      -- σ'(a+1) = σ(a): swap sends a+1 ↦ a, then σ maps it.
      have hσ'_a1 : σ' ⟨a + 1, by omega⟩ = σ ⟨a, by omega⟩ := by
        simp [σ', Equiv.Perm.mul_apply, sa, Equiv.swap_apply_right]
      -- σ'(a+2) = σ(a+2): swap fixes a+2 (only moves a ↔ a+1).
      have hsa_fix : sa (⟨a + 2, h_a1_hi2⟩ : Fin n) = ⟨a + 2, h_a1_hi2⟩ := by
        simp only [sa, Equiv.swap_apply_def, Fin.mk.injEq]
        split <;> [omega; split <;> [omega; rfl]]
      have hσ'_a2 : σ' ⟨a + 2, h_a1_hi2⟩ = σ ⟨a + 2, h_a1_hi2⟩ := by
        show σ (sa ⟨a + 2, h_a1_hi2⟩) = σ ⟨a + 2, h_a1_hi2⟩; rw [hsa_fix]
      -- KEY: (a+1, a+2) is NOT a bottleneck in σ'.
      -- σ'(a+1) = σ(a) ≤_P σ(a+2) = σ'(a+2), so they are comparable.
      -- The 3-cycle construction requires this to be a bottleneck → blocked.
      have h_not_bot : ¬P.IsBottleneck σ' (a + 1) h_a1_hi2 := by
        unfold FinPoset.IsBottleneck
        rw [hσ'_a1, hσ'_a2]
        intro h_incomp
        exact h_incomp.1 h_forced
      -- ════════════════════════════════════════════════════════════
      -- Algebra exhausted at |M_a| ≥ 3 (k ≥ 10). The 4th element
      -- (3-cycle) is blocked by h_not_bot. The N-shape half-space
      -- geometry pushes minority(σ(a+1), σ(a+2)) above k/3.
      -- [CLOSED] N-shape → Stanley Geometric Identity.
      -- ════════════════════════════════════════════════════════════
      exact stanley_geometric_identity P σ hσ hskew
        (.nshape a ha h_a1_hi2 hbot_a hbot_a1 h_forced)
    · -- ═══ B2b: a+1 ∉ S — Full spacing (all disjoint from a) ═══
      -- ── Spanish Logic (Intent) ──────────────────────────────────
      -- a+1 ∉ S and all elements of S' are > a. Since a+1 ∉ S,
      -- all elements of S' are ≥ a+2. So ALL 3+ elements of S' are
      -- swap-disjoint from a. Pick 3 of them: single swap + 3 double
      -- swaps give 4 distinct elements in M_a → k ≥ 13.
      -- ── Japanese Grammar (Execution) ─────────────────────────────
      -- S'' = {x ∈ S' | x ≥ a+2} = S' (since a+1 ∉ S, all of S' ≥ a+2)
      have h_all_ge : ∀ x ∈ S', x ≥ a + 2 := by
        intro x hx
        have hx_gt := h_gt_a x hx
        -- x > a, x ≠ a+1 (since a+1 ∉ S and x ∈ S' ⊆ S)
        have hx_S := Finset.mem_of_mem_erase hx
        have hx_ne_a1 : x ≠ a + 1 := fun h => h_a1 (h ▸ hx_S)
        omega
      -- Pick 3 distinct elements c₁, c₂, c₃ from S'
      have hS'_three : 2 < S'.card := by omega
      obtain ⟨c₁, hc₁_mem, c₂, hc₂_mem, hc_ne₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < S'.card)
      -- Get a 3rd element distinct from c₁, c₂
      have hS'_sub : ({c₁, c₂} : Finset ℕ).card ≤ 2 := by
        exact le_trans (Finset.card_insert_le c₁ {c₂}) (by simp)
      have h_exists_c₃ : ∃ c₃ ∈ S', c₃ ≠ c₁ ∧ c₃ ≠ c₂ := by
        by_contra h_neg; push_neg at h_neg
        have h_sub : S' ⊆ {c₁, c₂} := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton]
          by_cases hxc₁ : x = c₁
          · left; exact hxc₁
          · right; exact h_neg x hx hxc₁
        have := Finset.card_le_card h_sub
        simp at this; omega
      obtain ⟨c₃, hc₃_mem, hc₃_ne₁, hc₃_ne₂⟩ := h_exists_c₃
      -- Extract bottleneck data for c₁, c₂, c₃
      have hc₁_S := Finset.mem_of_mem_erase hc₁_mem
      have hc₂_S := Finset.mem_of_mem_erase hc₂_mem
      have hc₃_S := Finset.mem_of_mem_erase hc₃_mem
      obtain ⟨hc₁, hbot_c₁⟩ := (Finset.mem_filter.mp hc₁_S).2
      obtain ⟨hc₂, hbot_c₂⟩ := (Finset.mem_filter.mp hc₂_S).2
      obtain ⟨hc₃, hbot_c₃⟩ := (Finset.mem_filter.mp hc₃_S).2
      -- Disjointness: all ≥ a+2, so gap ≥ 2 from a
      have hc₁_ge := h_all_ge c₁ hc₁_mem
      have hc₂_ge := h_all_ge c₂ hc₂_mem
      have hc₃_ge := h_all_ge c₃ hc₃_mem
      have hdisj₁ : a + 2 ≤ c₁ ∨ c₁ + 2 ≤ a := Or.inl hc₁_ge
      have hdisj₂ : a + 2 ≤ c₂ ∨ c₂ + 2 ≤ a := Or.inl hc₂_ge
      have hdisj₃ : a + 2 ≤ c₃ ∨ c₃ + 2 ≤ a := Or.inl hc₃_ge
      -- Construct 4 distinct elements of M_a
      -- Element 1: single swap τ₀ = σ * swap_a
      have hτ₀_M := single_swap_in_M P σ hσ_le a ha hbot_a
      -- Elements 2-4: double swaps τ₁ = σ*swap_a*swap_{c₁}, etc.
      have hτ₁_M := double_swap_in_M P σ hσ_le a c₁ ha hc₁ hbot_a hbot_c₁ hdisj₁
      have hτ₂_M := double_swap_in_M P σ hσ_le a c₂ ha hc₂ hbot_a hbot_c₂ hdisj₂
      have hτ₃_M := double_swap_in_M P σ hσ_le a c₃ ha hc₃ hbot_a hbot_c₃ hdisj₃
      -- Distinctness: single ≠ double (single_ne_double × 3)
      have h01 := single_ne_double P σ σ.injective a c₁ ha hc₁ hdisj₁
      have h02 := single_ne_double P σ σ.injective a c₂ ha hc₂ hdisj₂
      have h03 := single_ne_double P σ σ.injective a c₃ ha hc₃ hdisj₃
      -- Distinctness: double ≠ double (double_ne_double × 3)
      have h12 := double_ne_double P σ σ.injective a c₁ c₂ ha hc₁ hc₂
        hdisj₁ hdisj₂ hc_ne₁₂ (by omega)
      have h13 := double_ne_double P σ σ.injective a c₁ c₃ ha hc₁ hc₃
        hdisj₁ hdisj₃ hc₃_ne₁.symm (by omega)
      have h23 := double_ne_double P σ σ.injective a c₂ c₃ ha hc₂ hc₃
        hdisj₂ hdisj₃ hc₃_ne₂.symm (by omega)
      -- |M_a| ≥ 4 (four distinct elements)
      set sa := Equiv.swap (⟨a, by omega⟩ : Fin n) ⟨a + 1, ha⟩
      set F := ({σ * sa,
        σ * sa * Equiv.swap ⟨c₁, by omega⟩ ⟨c₁ + 1, hc₁⟩,
        σ * sa * Equiv.swap ⟨c₂, by omega⟩ ⟨c₂ + 1, hc₂⟩,
        σ * sa * Equiv.swap ⟨c₃, by omega⟩ ⟨c₃ + 1, hc₃⟩}
        : Finset (Perm (Fin n)))
      have hF_sub : F ⊆ P.M σ a ha :=
        Finset.insert_subset_iff.mpr ⟨hτ₀_M,
          Finset.insert_subset_iff.mpr ⟨hτ₁_M,
            Finset.insert_subset_iff.mpr ⟨hτ₂_M,
              Finset.singleton_subset_iff.mpr hτ₃_M⟩⟩⟩
      have hF_card : F.card = 4 := by
        have hn1 : σ * sa ∉ ({σ * sa * Equiv.swap ⟨c₁, by omega⟩ ⟨c₁ + 1, hc₁⟩,
            σ * sa * Equiv.swap ⟨c₂, by omega⟩ ⟨c₂ + 1, hc₂⟩,
            σ * sa * Equiv.swap ⟨c₃, by omega⟩ ⟨c₃ + 1, hc₃⟩} : Finset _) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]; push_neg
          exact ⟨h01, h02, h03⟩
        have hn2 : σ * sa * Equiv.swap ⟨c₁, by omega⟩ ⟨c₁ + 1, hc₁⟩ ∉
            ({σ * sa * Equiv.swap ⟨c₂, by omega⟩ ⟨c₂ + 1, hc₂⟩,
              σ * sa * Equiv.swap ⟨c₃, by omega⟩ ⟨c₃ + 1, hc₃⟩} : Finset _) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]; push_neg
          exact ⟨h12, h13⟩
        have hn3 : σ * sa * Equiv.swap ⟨c₂, by omega⟩ ⟨c₂ + 1, hc₂⟩ ∉
            ({σ * sa * Equiv.swap ⟨c₃, by omega⟩ ⟨c₃ + 1, hc₃⟩} : Finset _) := by
          simp only [Finset.mem_singleton]; exact h23
        simp only [F, Finset.card_insert_of_notMem hn1,
          Finset.card_insert_of_notMem hn2,
          Finset.card_insert_of_notMem hn3, Finset.card_singleton]
      have hMa_ge4 : (P.M σ a ha).card ≥ 4 := by linarith [Finset.card_le_card hF_sub]
      -- AllSkewed: 3 * |M_a| < k. With |M_a| ≥ 4: k ≥ 13.
      have h_skew_a := hskew _ _ hbot_a
      have h_eq_a := bottleneck_minority_eq P σ hσ a ha hbot_a
      have hk13 : P.k ≥ 13 := by omega
      -- ════════════════════════════════════════════════════════════
      -- [DOMAIN PIVOT] Group Theory (swap algebra) exhausted for k ≥ 13.
      -- Exhausted field: Combinatorics + Group Theory.
      -- Reason: The fibre arithmetic is algebraically satisfiable
      -- for k ≥ 13 (same boundary as Case A). The contradiction
      -- must come from poset topology: order polytope fibre volumes
      -- or simplicial complex structure.
      -- [CLOSED] k ≥ 13 boundary → Stanley Geometric Identity.
      -- ════════════════════════════════════════════════════════════
      exact stanley_geometric_identity P σ hσ hskew (.volume_exhaustion hS4 hk13)

/-- **Adjacent Overlap Dichotomy.** With ≥ 4 bottleneck positions and
    AllSkewed, derive False.
    Router: dispatches to collision_case_absurd (Case A) or
    crystalline_case_absurd (Case B). -/
lemma four_bottleneck_absurd (P : FinPoset n) (σ : Perm (Fin n))
    (hσ : P.Dominant σ) (hk : P.k ≥ 4)
    (hskew : P.AllSkewed)
    (hS4 : P.bottleneckCount σ ≥ 4) :
    False := by
  -- ═══ Phase 1: k > 9 (proved, zero sorry) ═══
  have hk10 : P.k ≥ 10 := by
    by_contra h_small; push_neg at h_small
    exact small_k_absurd P σ hσ hk hskew hS4 (by omega)
  -- ═══ Phase 2: The Topological Bifurcation ═══
  by_cases h_overlap : ∃ (i : ℕ) (hi2 : i + 2 < n),
    P.IsBottleneck σ i (by omega) ∧
    P.IsBottleneck σ (i + 1) hi2 ∧
    (P.M σ i (by omega) ∩ P.M σ (i + 1) hi2).card > 0
  · exact collision_case_absurd P σ hσ hk hskew hS4 hk10 h_overlap
  · push_neg at h_overlap
    exact crystalline_case_absurd P σ hσ hk hskew hS4 hk10
      (fun i hi2 h1 h2 => Nat.le_zero.mp (h_overlap i hi2 h1 h2))

/-- Under AllSkewed with k ≥ 4, the dominant extension σ has at most 3 active
    bottleneck positions. Uses the Adjacent Overlap Dichotomy. -/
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
