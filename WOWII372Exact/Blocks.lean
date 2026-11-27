module

public import WOWII372Additive.PathEdges
public import WOWII372Additive.InvariantBounds
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

open SimpleGraph Finset BigOperators

namespace WOWII372Exact.Blocks

/-- The first and last blocks bookend `middle` blocks, followed by extra leaves. -/
abbrev Block (middle extra : ℕ) := Fin (middle + 2 + extra)

def steps (first middle extra : ℕ) (i : Block middle extra) : ℕ :=
  if i.val = 0 then first + 2 else if i.val ≤ middle then 5
    else if i.val = middle + 1 then 2 else 0

abbrev Vertex (first middle extra : ℕ) :=
  Σ i : Block middle extra, Fin (steps first middle extra i + 1)

abbrev Bridge (middle extra : ℕ) := {i : Block middle extra // i.val ≠ 0}

abbrev Segment (first middle extra : ℕ) :=
  Σ i : Block middle extra, Fin (steps first middle extra i)

abbrev Edge (first middle extra : ℕ) := Segment first middle extra ⊕ Bridge middle extra

variable {a k h : ℕ}

def parent (i : Bridge k h) : Block k h :=
  ⟨if i.1.val ≤ k + 1 then i.1.val - 1 else 0, by split <;> omega⟩

theorem parent_lt (i : Bridge k h) : (parent i).val < i.1.val := by
  have hi := i.2
  simp only [parent]
  split <;> omega

def bridgeSource (i : Bridge k h) : Vertex a k h :=
  ⟨parent i, ⟨if 1 < i.1.val ∧ i.1.val ≤ k + 1 then 4 else 1, by
    have hi := i.2
    simp only [steps, parent]
    split_ifs <;> omega⟩⟩

def bridgeTarget (i : Bridge k h) : Vertex a k h :=
  ⟨i.1, ⟨if i.1.val ≤ k + 1 then 1 else 0, by
    have hi := i.2
    simp only [steps]
    split_ifs <;> omega⟩⟩

def source : Edge a k h → Vertex a k h
  | .inl ⟨i, j⟩ => ⟨i, j.castSucc⟩
  | .inr i => bridgeSource i

def target : Edge a k h → Vertex a k h
  | .inl ⟨i, j⟩ => ⟨i, j.succ⟩
  | .inr i => bridgeTarget i

def key (v : Vertex a k h) : ℕ ×ₗ ℕ := toLex (v.1.val, v.2.val)

theorem key_source_lt_target (e : Edge a k h) : key (source e) < key (target e) := by
  rcases e with ⟨i, j⟩ | i
  · exact Prod.Lex.right _ (by simp [source, target])
  · exact Prod.Lex.left _ _ (parent_lt i)

def graph (a k h : ℕ) : SimpleGraph (Vertex a k h) where
  Adj v w := ∃ e : Edge a k h, (source e = v ∧ target e = w) ∨ (source e = w ∧ target e = v)
  symm := ⟨fun _ _ ⟨e, he⟩ => ⟨e, he.symm⟩⟩
  loopless := ⟨fun v ⟨e, he⟩ => by
    have hd := key_source_lt_target e
    rcases he with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp [hs, ht] at hd⟩

theorem edge_adj (e : Edge a k h) : (graph a k h).Adj (source e) (target e) :=
  ⟨e, Or.inl ⟨rfl, rfl⟩⟩

theorem block_adj (i : Block k h) (j : Fin (steps a k h i)) :
    (graph a k h).Adj ⟨i, j.castSucc⟩ ⟨i, j.succ⟩ := edge_adj (.inl ⟨i, j⟩)

theorem bridge_adj (i : Bridge k h) : (graph a k h).Adj (bridgeSource (a := a) i) (bridgeTarget i) :=
  edge_adj (.inr i)

def edgePair (e : Edge a k h) : Sym2 (Vertex a k h) := s(source e, target e)

theorem edges_injective : Function.Injective (edgePair (a := a) (k := k) (h := h)) := by
  intro e f hf
  have he := key_source_lt_target e
  have hg := key_source_lt_target f
  rcases Sym2.eq_iff.mp hf with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · rcases e with ⟨i, j⟩ | i <;> rcases f with ⟨i', j'⟩ | i'
    · have heq : i = i' := congrArg Sigma.fst hs
      subst i'
      have hj := congrArg (fun v : Vertex a k h => v.2.val) hs
      simp only [source, Fin.val_castSucc] at hj
      exact congrArg Sum.inl (congrArg (Sigma.mk i) (Fin.ext hj))
    · have h₁ : i = parent i' := congrArg Sigma.fst hs
      have h₂ : i = i'.1 := congrArg Sigma.fst ht
      have := parent_lt i'
      rw [← h₁, h₂] at this
      omega
    · have h₁ : parent i = i' := congrArg Sigma.fst hs
      have h₂ : i.1 = i' := congrArg Sigma.fst ht
      have := parent_lt i
      rw [h₁, h₂] at this
      omega
    · exact congrArg Sum.inr (Subtype.ext (congrArg Sigma.fst ht))
  · rw [hs, ht] at he
    exact (lt_asymm he hg).elim

theorem mem_edgeSet (x y : Vertex a k h) : s(x,y) ∈ (graph a k h).edgeSet ↔
    ∃ e : Edge a k h, edgePair e = s(x,y) := by
  rw [SimpleGraph.mem_edgeSet]
  exact exists_congr fun e => Sym2.eq_iff.symm

def blockHom (i : Block k h) : pathGraph (steps a k h i + 1) →g graph a k h where
  toFun j := ⟨i,j⟩
  map_rel' := by
    intro u v huv
    rw [pathGraph_adj] at huv
    rcases huv with hu | hv
    · let j : Fin (steps a k h i) := ⟨u.val, by have := v.isLt; omega⟩
      have h₁ : j.castSucc = u := rfl
      have h₂ : j.succ = v := Fin.ext hu
      simpa only [h₁,h₂] using block_adj (a := a) i j
    · let j : Fin (steps a k h i) := ⟨v.val, by have := u.isLt; omega⟩
      have h₁ : j.castSucc = v := rfl
      have h₂ : j.succ = u := Fin.ext hv
      simpa only [h₁,h₂] using (block_adj (a := a) i j).symm

theorem block_reachable (i : Block k h) (x y : Fin (steps a k h i + 1)) :
    (graph a k h).Reachable ⟨i,x⟩ ⟨i,y⟩ :=
  ((pathGraph_preconnected _) x y).map (blockHom i)

def root (i : Block k h) : Vertex a k h := ⟨i, 0⟩

theorem root_reachable (i : Block k h) : (graph a k h).Reachable (root 0) (root i) := by
  induction hi : i.val using Nat.strong_induction_on generalizing i with
  | h n ih =>
    by_cases hz : i.val = 0
    · have : i = 0 := Fin.ext hz
      subst i
      exact .rfl
    · let b : Bridge k h := ⟨i, hz⟩
      have hp := ih (parent b).val (by simpa only [b, hi] using parent_lt b) (parent b) rfl
      exact hp.trans ((block_reachable (parent b) 0 (bridgeSource (a := a) b).2).trans
        ((bridge_adj b).reachable.trans (block_reachable i (bridgeTarget (a := a) b).2 0)))

theorem graph_connected : (graph a k h).Connected := by
  have hr (v : Vertex a k h) : (graph a k h).Reachable (root 0) v :=
    (root_reachable v.1).trans (block_reachable v.1 0 v.2)
  refine ⟨fun x y => (hr x).symm.trans (hr y)⟩

theorem bridge_card : Fintype.card (Bridge k h) + 1 = k + 2 + h := by
  have hx : Fintype.card {i : Block k h // i.val = 0} = 1 := by
    apply Fintype.card_eq_one_iff.mpr
    exact ⟨⟨0, rfl⟩, fun i => Subtype.ext (Fin.ext i.2)⟩
  have hc := Fintype.card_subtype_compl (fun i : Block k h => i.val = 0)
  rw [hx, Fintype.card_fin] at hc
  change Fintype.card (Bridge k h) = k + 2 + h - 1 at hc
  omega

theorem graph_isTree : (graph a k h).IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨graph_connected, ?_⟩
  classical
  have he : (graph a k h).edgeFinset = univ.image (edgePair (a := a) (k := k) (h := h)) := by
    ext e
    induction e using Sym2.ind with
    | h x y =>
      rw [mem_edgeFinset, mem_edgeSet]
      simp only [mem_image, mem_univ, true_and]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, he,
    card_image_of_injective _ edges_injective, card_univ]
  simp only [Edge, Segment, Vertex, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  rw [sum_add_distrib]
  simp only [sum_const, card_univ, Fintype.card_fin, Nat.smul_one_eq_cast, Nat.cast_id]
  have hc := bridge_card (k := k) (h := h)
  omega

end WOWII372Exact.Blocks
