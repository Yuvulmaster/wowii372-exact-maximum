/-
The lemma `two_mul_vcn_add_two_le` is adapted from WOWII372/Proof.lean by
8xp4jtb47i5h, commit 46be78f7ae571240a2cb9ae7f0408c0f8642f8c5 (Apache-2.0).
-/
module

public import WOWII372Additive.Main
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Tactic.Ring

public section

open SimpleGraph Finset

namespace WOWII372Exact

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Part 1: for a tree `T` and any total dominating set `D`, `2 τ(T) + 2 ≤ 3 |D|`. -/
theorem two_mul_vcn_add_two_le (T : SimpleGraph α) (hT : T.IsTree) (D : Finset α)
    (hD : T.IsTotalDominating (D : Set α)) :
    2 * T.vertexCoverNum.toNat + 2 ≤ 3 * D.card := by
  classical
  let r := Fintype.equivFin α
  set O : Finset α := Dᶜ with hO
  let ind : α → α → ℕ := fun v w => if T.Adj v w then 1 else 0
  let a : α → ℕ := fun v => ∑ w ∈ D, ind v w
  let b : α → ℕ := fun v => ∑ w ∈ O, ind v w
  let lo : α → α → ℕ := fun v w => if T.Adj v w ∧ r w < r v then 1 else 0
  let CO : Finset α := O.filter (fun v => ∃ w ∈ O, T.Adj v w ∧ r w < r v)
  -- the cover
  have hcover : T.IsVertexCover ((D ∪ CO : Finset α) : Set α) := by
    intro u v huv
    simp only [coe_union, Set.mem_union, mem_coe]
    by_cases hu : u ∈ D
    · exact Or.inl (Or.inl hu)
    by_cases hv : v ∈ D
    · exact Or.inr (Or.inl hv)
    have hu' : u ∈ O := by simpa [hO] using hu
    have hv' : v ∈ O := by simpa [hO] using hv
    have hne : r u ≠ r v := fun h => huv.ne (r.injective h)
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inr (Or.inr (mem_filter.mpr ⟨hv', u, hu', huv.symm, h⟩))
    · exact Or.inl (Or.inr (mem_filter.mpr ⟨hu', v, hv', huv, h⟩))
  have hτ : T.vertexCoverNum.toNat ≤ D.card + CO.card :=
    (WOWII.InvariantBounds.vertexCoverNum_le_card hcover).trans (card_union_le _ _)
  -- degrees split into neighbours inside and outside `D`
  have hdeg : ∀ v, T.degree v = a v + b v := by
    intro v
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, card_filter]
    exact (sum_add_sum_compl D (ind v)).symm
  -- degree sum of a tree
  have hsum : ∑ v, T.degree v + 2 = 2 * Fintype.card α := by
    rw [sum_degrees_eq_twice_card_edges, ← hT.card_edgeFinset]
    ring
  have hsplit : ∑ v, T.degree v = (∑ v ∈ D, a v + ∑ v ∈ O, a v) + (∑ v ∈ D, b v + ∑ v ∈ O, b v) := by
    simp_rw [hdeg, sum_add_distrib, hO, sum_add_sum_compl]
  -- double counting the edges between `D` and its complement
  have hab : ∑ v ∈ O, a v = ∑ v ∈ D, b v := by
    simp only [a, b]
    rw [sum_comm]
    refine sum_congr rfl fun w _ => sum_congr rfl fun v _ => ?_
    simp only [ind, T.adj_comm]
  -- total domination: every vertex has a neighbour in `D`
  have ha1 : ∀ v, 1 ≤ a v := by
    intro v
    obtain ⟨w, hw, hvw⟩ := hD v
    have : ind v w ≤ a v := single_le_sum (f := ind v) (fun _ _ => Nat.zero_le _) hw
    simpa [ind, hvw] using this
  have hDa : D.card ≤ ∑ v ∈ D, a v := by
    rw [card_eq_sum_ones]; exact sum_le_sum fun v _ => ha1 v
  have hOa : O.card ≤ ∑ v ∈ O, a v := by
    rw [card_eq_sum_ones]; exact sum_le_sum fun v _ => ha1 v
  -- edges inside the complement: each counted once from its larger endpoint
  have hlo : ∑ v ∈ O, b v = 2 * ∑ v ∈ O, ∑ w ∈ O, lo v w := by
    have hsplit_ind : ∀ v w, ind v w = lo v w + lo w v := by
      intro v w
      simp only [ind, lo]
      by_cases h : T.Adj v w
      · have hne : r v ≠ r w := fun e => h.ne (r.injective e)
        rcases lt_or_gt_of_ne hne with e | e
        · simp [h, h.symm, e, not_lt_of_gt e]
        · simp [h, h.symm, e, not_lt_of_gt e]
      · have h' : ¬ T.Adj w v := fun e => h e.symm
        simp [h, h']
    simp only [b, hsplit_ind, sum_add_distrib]
    rw [sum_comm (f := fun v w => lo w v)]
    ring
  have hCO : CO.card ≤ ∑ v ∈ O, ∑ w ∈ O, lo v w := by
    rw [card_filter]
    refine sum_le_sum fun v _ => ?_
    split_ifs with h
    · obtain ⟨w, hw, hvw, hlt⟩ := h
      have : lo v w ≤ ∑ w ∈ O, lo v w := single_le_sum (f := lo v) (fun _ _ => Nat.zero_le _) hw
      simpa [lo, hvw, hlt] using this
    · exact Nat.zero_le _
  have hOcard : O.card + D.card = Fintype.card α := by
    rw [hO, card_compl]; have := card_le_univ D; omega
  omega

/-- The common upper bound when both path cover and total domination are prescribed. -/
theorem vertexCover_le (T : SimpleGraph α) (hT : T.IsTree)
    (hn : 2 ≤ Fintype.card α) (hp : 2 ≤ T.pathCoverNumber) :
    T.vertexCoverNum.toNat ≤ T.totalDominationNumber +
      min (T.pathCoverNumber - 2) (T.totalDominationNumber / 2 - 1) := by
  obtain ⟨D, hD⟩ := WOWII.InvariantBounds.tdom_attained hT hn
  have h₁ := WOWII.Solution.additive_of_two_le T hT hn hp
  have h₂ := two_mul_vcn_add_two_le T hT D hD.1
  rw [hD.2] at h₂
  omega

end WOWII372Exact
