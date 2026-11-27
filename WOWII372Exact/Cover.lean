module

public import WOWII372Exact.Blocks
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

open SimpleGraph Finset BigOperators

namespace WOWII372Exact.Blocks

variable {a k h : ℕ}

theorem vertex_eq {u v : Vertex a k h} (hi : u.1 = v.1)
    (hj : u.2.val = v.2.val) : u = v := by
  obtain ⟨i,j⟩ := u
  obtain ⟨i',j'⟩ := v
  change i = i' at hi
  subst i'
  exact congrArg (Sigma.mk i) (Fin.ext hj)

abbrev Pair (a k h : ℕ) := Σ i : Block k h, Fin ((steps a k h i + 1) / 2)

def pairEdge (x : Pair a k h) : Fin (steps a k h x.1) :=
  ⟨2 * x.2.val, by have := x.2.isLt; omega⟩

def pairLeft (x : Pair a k h) : Vertex a k h :=
  ⟨x.1, (pairEdge x).castSucc⟩

def pairRight (x : Pair a k h) : Vertex a k h :=
  ⟨x.1, (pairEdge x).succ⟩

theorem pairRight_of_odd (v : Vertex a k h) (hv : v.2.val % 2 = 1) :
    ∃ x : Pair a k h, pairRight x = v := by
  let j : Fin ((steps a k h v.1 + 1) / 2) :=
    ⟨v.2.val / 2, by have := v.2.isLt; omega⟩
  refine ⟨⟨v.1,j⟩, vertex_eq rfl ?_⟩
  change 2 * (v.2.val / 2) + 1 = v.2.val
  omega

theorem edge_has_odd_end (e : Edge a k h) :
    (source e).2.val % 2 = 1 ∨ (target e).2.val % 2 = 1 := by
  rcases e with ⟨i,j⟩ | i
  · change j.val % 2 = 1 ∨ (j.val + 1) % 2 = 1
    omega
  · change (if 1 < i.1.val ∧ i.1.val ≤ k + 1 then 4 else 1) % 2 = 1 ∨
      (if i.1.val ≤ k + 1 then 1 else 0) % 2 = 1
    split_ifs <;> omega

theorem pair_injective_of_chosen {f : Pair a k h → Vertex a k h}
    (hf : ∀ x, f x = pairLeft x ∨ f x = pairRight x) : Function.Injective f := by
  intro x y hxy
  have hb (z : Pair a k h) : (f z).1 = z.1 := by
    rcases hf z with he | he <;> simp [he, pairLeft, pairRight]
  have hp (z : Pair a k h) : (f z).2.val / 2 = z.2.val := by
    rcases hf z with hl | hr
    · rw [hl]; change 2 * z.2.val / 2 = z.2.val; omega
    · rw [hr]; change (2 * z.2.val + 1) / 2 = z.2.val; omega
  have hi : x.1 = y.1 := by rw [← hb x, ← hb y, hxy]
  have hj : x.2.val = y.2.val := by rw [← hp x, ← hp y, hxy]
  obtain ⟨i,j⟩ := x
  obtain ⟨i',j'⟩ := y
  change i = i' at hi
  subst i'
  exact congrArg (Sigma.mk i) (Fin.ext hj)

theorem vertexCover_eq_card_pairs :
    (graph a k h).vertexCoverNum.toNat = Fintype.card (Pair a k h) := by
  classical
  apply le_antisymm
  · let S := univ.image (pairRight (a:=a) (k:=k) (h:=h))
    have hS : (graph a k h).IsVertexCover (S : Set (Vertex a k h)) := by
      intro v w hadj
      obtain ⟨e, he | he⟩ := hadj
      all_goals
        rcases he with ⟨hs,ht⟩
        rcases edge_has_odd_end e with hodd | hodd
        · obtain ⟨x,hx⟩ := pairRight_of_odd _ hodd
          first | left; exact mem_image.mpr ⟨x, mem_univ _, hx.trans hs⟩
                | right; exact mem_image.mpr ⟨x, mem_univ _, hx.trans hs⟩
        · obtain ⟨x,hx⟩ := pairRight_of_odd _ hodd
          first | right; exact mem_image.mpr ⟨x, mem_univ _, hx.trans ht⟩
                | left; exact mem_image.mpr ⟨x, mem_univ _, hx.trans ht⟩
    exact (WOWII.InvariantBounds.vertexCoverNum_le_card hS).trans (card_image_le.trans_eq card_univ)
  · obtain ⟨C,hC,hcover⟩ := (graph a k h).vertexCoverNum_exists
    have hx (x : Pair a k h) : ∃ v ∈ C, v = pairLeft x ∨ v = pairRight x := by
      rcases hcover (block_adj x.1 (pairEdge x)) with hl | hr
      · exact ⟨pairLeft x,hl,Or.inl rfl⟩
      · exact ⟨pairRight x,hr,Or.inr rfl⟩
    choose f hf hpair using hx
    let g (x : Pair a k h) : C := ⟨f x,hf x⟩
    have hg : Function.Injective g :=
      fun _ _ he => pair_injective_of_chosen hpair (congrArg Subtype.val he)
    have hle := Fintype.card_le_of_injective g hg
    rw [← hC, ← Set.ncard_def, Set.ncard_eq_toFinset_card', Set.toFinset_card]
    exact hle

theorem graph_nontrivial : 2 ≤ Fintype.card (Vertex a k h) := by
  have hi : 0 < steps a k h (0 : Block k h) := by simp [steps]
  let j : Fin (steps a k h (0 : Block k h)) := ⟨0,hi⟩
  have hne := (block_adj (a:=a) 0 j).ne
  exact Fintype.one_lt_card_iff_nontrivial.mpr ⟨_,_,hne⟩

theorem pair_card : Fintype.card (Pair a k h) = (a + 3) / 2 + 3 * k + 1 := by
  simp only [Pair, Fintype.card_sigma, Fintype.card_fin]
  rw [Fin.sum_univ_add, Fin.sum_univ_succ,
    Fin.sum_univ_castSucc]
  have hm (i : Fin k) :
      steps a k h (Fin.castAdd h i.castSucc.succ) = 5 := by
    have hi := i.isLt
    have hle : i.val + 1 ≤ k := by omega
    simp [steps, hle]
  have hl : steps a k h (Fin.castAdd h (Fin.last k).succ) = 2 := by
    simp [steps, show ¬k + 1 ≤ k by omega]
  have he (i : Fin h) : steps a k h (Fin.natAdd (k+2) i) = 0 := by
    simp only [steps, Fin.val_natAdd]
    split_ifs <;> omega
  simp only [hm, hl, he]
  simp [steps]
  omega

end WOWII372Exact.Blocks
