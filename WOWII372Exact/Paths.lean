module

public import WOWII372Exact.Cover

@[expose] public section

open SimpleGraph Finset BigOperators

namespace WOWII372Exact.Blocks

universe u

private def straight {α : Type u} {G : SimpleGraph α} :
    (n : ℕ) → (f : Fin (n+1) → α) →
    (∀ j : Fin n, G.Adj (f j.castSucc) (f j.succ)) →
    G.Walk (f 0) (f (Fin.last n))
  | 0, _, _ => .nil
  | n+1, f, hf => .cons (by simpa only [Fin.castSucc_zero, Function.comp_apply] using hf 0)
      (straight n (f ∘ Fin.succ) (fun j => hf j.succ))

private theorem straight_support {α : Type u} {G : SimpleGraph α}
    (n : ℕ) (f : Fin (n+1) → α)
    (hf : ∀ j : Fin n, G.Adj (f j.castSucc) (f j.succ)) :
    (straight n f hf).support = List.ofFn f := by
  induction n with
  | zero => simp [straight, List.ofFn_succ]
  | succ n ih =>
    conv_rhs => rw [List.ofFn_succ]
    rw [straight, Walk.support_cons, ih]
    rfl

variable {a k h : ℕ}
attribute [local instance] Classical.propDecidable Classical.decEq

noncomputable def blockSet (i : Block k h) : Finset (Vertex a k h) :=
  univ.image (Sigma.mk i)

theorem mem_blockSet (i : Block k h) (v : Vertex a k h) :
    v ∈ blockSet i ↔ v.1 = i := by
  constructor
  · intro hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    rfl
  · intro hv
    obtain ⟨v,j⟩ := v
    change v = i at hv
    subst v
    exact mem_image.mpr ⟨j,mem_univ _,rfl⟩

theorem pathCover_le : (graph a k h).pathCoverNumber ≤ k + 2 + h := by
  let P := univ.image (blockSet (a:=a) (k:=k) (h:=h))
  have hP : (graph a k h).IsPathCover P := by
    refine ⟨?_, ?_, ?_⟩
    · intro s hs t ht hne
      obtain ⟨i,_,rfl⟩ := mem_image.mp hs
      obtain ⟨j,_,rfl⟩ := mem_image.mp ht
      apply Finset.disjoint_left.mpr
      intro v hv hw
      have hij := ((mem_blockSet _ _).mp hv).symm.trans ((mem_blockSet _ _).mp hw)
      exact hne (congrArg blockSet hij)
    · intro v _
      apply mem_biUnion.mpr
      exact ⟨blockSet v.1, mem_image.mpr ⟨v.1,mem_univ _,rfl⟩, (mem_blockSet _ _).mpr rfl⟩
    · intro s hs
      obtain ⟨i,_,rfl⟩ := mem_image.mp hs
      refine ⟨_, _, straight (G := graph a k h) (steps a k h i) (fun j : Fin (steps a k h i + 1) => (⟨i,j⟩ : Vertex a k h))
        (block_adj (a:=a) i), ?_, ?_⟩
      · rw [Walk.isPath_def, straight_support, List.nodup_ofFn]
        intro u v huv
        exact Fin.ext (congrArg (fun x : Vertex a k h => x.2.val) huv)
      · rw [straight_support]
        ext v
        simp only [blockSet, mem_image, mem_univ, true_and, List.mem_toFinset, List.mem_ofFn]
  exact (Nat.sInf_le (show P.card ∈ {n | ∃ P : Finset (Finset (Vertex a k h)), P.card = n ∧
    (graph a k h).IsPathCover P} from ⟨P,rfl,hP⟩)).trans (card_image_le.trans_eq (by simp))

abbrev Exit (k : ℕ) := Fin (k+1)

def exitBlock (i : Exit k) : Block k h := ⟨i.val, by have := i.isLt; omega⟩

def base (i : Exit k) : ℕ := if i.val = 0 then 0 else 3

theorem base_room (i : Exit k) : base i + 1 < steps a k h (exitBlock i) := by
  have hi : i.val ≤ k := by have := i.isLt; omega
  change (if i.val = 0 then 0 else 3) + 1 <
    (if i.val = 0 then a + 2 else if i.val ≤ k then 5 else if i.val = k + 1 then 2 else 0)
  simp only [ite_eq_left hi]
  split_ifs <;> omega

def center (i : Exit k) : Vertex a k h :=
  ⟨exitBlock i, ⟨base i + 1, by have := base_room (a:=a) (h:=h) i; omega⟩⟩

def nextBridge (i : Exit k) : Bridge k h :=
  ⟨⟨i.val+1, by have := i.isLt; omega⟩, by simp⟩

def extraBridge (j : Fin h) : Bridge k h :=
  ⟨⟨k+2+j.val, by have := j.isLt; omega⟩, by change k+2+j.val ≠ 0; omega⟩

abbrev StarEdge (k h : ℕ) := (Exit k × Fin 3) ⊕ Fin h

def starIndex (s : StarEdge k h) : Exit k :=
  match s with
  | .inl (i,_) => i
  | .inr _ => 0

def starEdge (s : StarEdge k h) : Edge a k h :=
  match s with
  | .inl (i,j) =>
    if hj : j.val < 2 then
      .inl ⟨exitBlock i, ⟨base i + j.val, by
        have := base_room (a:=a) (h:=h) i
        omega⟩⟩
    else .inr (nextBridge i)
  | .inr j => .inr (extraBridge j)

theorem starEdge_injective : Function.Injective (starEdge (a:=a) (k:=k) (h:=h)) := by
  intro s t hst
  rcases s with ⟨i,j⟩ | s <;> rcases t with ⟨i',j'⟩ | t
  · simp only [starEdge] at hst
    split_ifs at hst with hj hj'
    · have he := Sum.inl.inj hst
      have hi : i = i' := Fin.ext (congrArg (fun v : Segment a k h => v.1.val) he)
      subst i'
      have hv := congrArg (fun v : Segment a k h => v.2.val) he
      apply congrArg Sum.inl
      congr 1
      apply Fin.ext
      change base i + j.val = base i + j'.val at hv
      omega
    · have he := Sum.inr.inj hst
      have hi : i = i' := Fin.ext (Nat.add_right_cancel (congrArg (fun b : Bridge k h => b.1.val) he))
      have hval : j.val = j'.val := by
        have := j.isLt
        have := j'.isLt
        rename_i hj'
        omega
      simp [hi, Fin.ext hval]
  · simp only [starEdge] at hst
    split_ifs at hst
    · have he := Sum.inr.inj hst
      have hv := congrArg (fun b : Bridge k h => b.1.val) he
      have := i.isLt
      change i.val + 1 = k + 2 + t.val at hv
      omega
  · simp only [starEdge] at hst
    split_ifs at hst
    · have he := Sum.inr.inj hst
      have hv := congrArg (fun b : Bridge k h => b.1.val) he
      have := i'.isLt
      change k + 2 + s.val = i'.val + 1 at hv
      omega
  · have he := Sum.inr.inj hst
    have hv := congrArg (fun b : Bridge k h => b.1.val) he
    change k + 2 + s.val = k + 2 + t.val at hv
    exact congrArg Sum.inr (Fin.ext (by omega))

theorem star_incident (s : StarEdge k h) :
    source (starEdge (a:=a) s) = center (starIndex s) ∨
    target (starEdge (a:=a) s) = center (starIndex s) := by
  rcases s with ⟨i,j⟩ | j
  · simp only [starEdge, starIndex]
    split_ifs with hj
    · by_cases hz : j.val = 0
      · right
        exact vertex_eq rfl (by change base i + j.val + 1 = base i + 1; omega)
      · left
        exact vertex_eq rfl (by change base i + j.val = base i + 1; omega)
    · left
      have hi := i.isLt
      apply vertex_eq
      · apply Fin.ext
        simp [source, bridgeSource, parent, nextBridge, center, exitBlock, show i.val + 1 ≤ k + 1 by omega]
      · simp only [source, bridgeSource, nextBridge, center, base]
        split_ifs <;> omega
  · left
    apply vertex_eq
    · apply Fin.ext
      simp [starEdge, starIndex, source, bridgeSource, parent, extraBridge, center, exitBlock,
        show ¬ k + 2 + j.val ≤ k + 1 by omega]
    · simp [starEdge, starIndex, source, bridgeSource, extraBridge, center, base,
        show ¬ k + 2 + j.val ≤ k + 1 by omega]

noncomputable def other (s : StarEdge k h) : Vertex a k h :=
  if source (starEdge (a:=a) s) = center (starIndex s) then target (starEdge s) else source (starEdge s)

theorem star_pair (s : StarEdge k h) :
    edgePair (starEdge (a:=a) s) = s(center (starIndex s), other s) := by
  simp only [edgePair, other]
  split_ifs with he
  · rw [he]
  · exact Sym2.eq_iff.mpr (Or.inr ⟨rfl,(star_incident s).resolve_left he⟩)

theorem pathCover_ge : k + 2 + h ≤ (graph a k h).pathCoverNumber := by
  obtain ⟨P,hcard,hP⟩ := WOWII.InvariantBounds.pathCover_attained (graph a k h)
  obtain ⟨H, hle, hdeg, hdel⟩ := SimpleGraph.exists_pathSubgraph_of_isPathCover graph_isTree hP
  let pair := fun s : StarEdge k h => edgePair (starEdge (a:=a) s)
  let kept : Finset (StarEdge k h) := univ.filter (fun s => pair s ∈ H.edgeFinset)
  let gone : Finset (StarEdge k h) := univ.filter (fun s => pair s ∉ H.edgeFinset)
  have hinj : Function.Injective pair := edges_injective.comp starEdge_injective
  have hcount : kept.card + gone.card = (k+1)*3+h := by
    rw [show kept.card + gone.card = (univ : Finset (StarEdge k h)).card from
      card_filter_add_card_filter_not _]
    simp [StarEdge, Exit]
  let f (s : kept) : Σ i : Exit k, H.neighborSet (center (a:=a) (h:=h) i) :=
    ⟨starIndex s.1, ⟨other s.1, by
      have hm : pair s.val ∈ H.edgeFinset := (mem_filter.mp s.2).2
      rw [mem_edgeFinset] at hm
      change edgePair (starEdge s.val) ∈ H.edgeSet at hm
      rw [star_pair, SimpleGraph.mem_edgeSet] at hm
      exact hm⟩⟩
  have hf : Function.Injective f := by
    intro s t he
    apply Subtype.ext
    apply hinj
    change edgePair (starEdge s.val) = edgePair (starEdge t.val)
    rw [star_pair, star_pair]
    have hi := congrArg Sigma.fst he
    have hv := congrArg (fun w : Σ i : Exit k, H.neighborSet (center (a:=a) (h:=h) i) =>
      w.2.val) he
    exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg center hi,hv⟩)
  have hk := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe, Fintype.card_sigma] at hk
  have hk' : kept.card ≤ (k+1)*2 := by
    apply hk.trans
    simpa [Exit] using (sum_le_sum (s:=univ) (f:=fun i : Exit k =>
      Fintype.card (H.neighborSet (center (a:=a) (h:=h) i))) (g:=fun _ => 2)
      (fun i _ => by rw [card_neighborSet_eq_degree]; exact hdeg _))
  have hg : gone.card ≤ ((graph a k h).edgeFinset \ H.edgeFinset).card := by
    rw [← card_image_of_injective gone hinj]
    apply card_le_card
    intro e he
    obtain ⟨s,hs,rfl⟩ := mem_image.mp he
    exact mem_sdiff.mpr ⟨by
      change edgePair (starEdge s) ∈ (graph a k h).edgeFinset
      rw [mem_edgeFinset]
      exact edge_adj _, (mem_filter.mp hs).2⟩
  omega

theorem pathCover_eq : (graph a k h).pathCoverNumber = k + 2 + h :=
  le_antisymm pathCover_le pathCover_ge

end WOWII372Exact.Blocks
