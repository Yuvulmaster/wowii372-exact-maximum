module

public import WOWII372Exact.Domination

public section

open SimpleGraph

namespace WOWII372Exact

private theorem pathCover_le_card {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) :
    T.pathCoverNumber ≤ Fintype.card V := by
  let P : Finset (Finset V) := Finset.univ.image fun v : V => {v}
  have hP : IsPathCover T P := by
    constructor
    · intro s hs t ht hst
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp ht
      simpa using hst
    · constructor
      · intro v _
        exact Finset.mem_biUnion.mpr ⟨{v}, Finset.mem_image.mpr ⟨v,by simp,rfl⟩, by simp⟩
      · intro s hs
        obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hs
        exact ⟨v,v,.nil,Walk.IsPath.nil,by simp⟩
  exact (Nat.sInf_le (show P.card ∈ {n | ∃ Q, Q.card = n ∧ IsPathCover T Q} from
    ⟨P,rfl,hP⟩)).trans (Finset.card_image_le.trans_eq Finset.card_univ)

/-- For prescribed path cover number `p` and total domination number `g`,
the greatest vertex cover number of a finite tree is
`g + min (p - 2) (g / 2 - 1)`. -/
theorem exactMaximum (p g : ℕ) (hp : 2 ≤ p) (hg : 2 ≤ g) :
    IsGreatest
      {t : ℕ | ∃ (V : Type) (F : Fintype V) (D : DecidableEq V) (T : SimpleGraph V),
        T.IsTree ∧ @SimpleGraph.pathCoverNumber V F D T = p ∧
          T.totalDominationNumber = g ∧ T.vertexCoverNum.toNat = t}
      (g + min (p - 2) (g / 2 - 1)) := by
  constructor
  · let k := min (p - 2) (g / 2 - 1)
    let h := p - (k + 2)
    let r := g - 2 * (k + 1)
    let q := r / 2
    let e := r % 2
    have hkp : k ≤ p - 2 := min_le_left _ _
    have hkg : k ≤ g / 2 - 1 := min_le_right _ _
    have hph : k + 2 + h = p := by dsimp [h]; omega
    have he : e ≤ 1 := by dsimp [e]; omega
    have hg' : 2*q+e+2*(k+1) = g := by dsimp [q,e,r]; omega
    let T := Blocks.graph (4*q+e) k h
    have hT : T.IsTree := Blocks.graph_isTree
    have hpath : T.pathCoverNumber = p := Blocks.pathCover_eq.trans hph
    have hcover : T.vertexCoverNum.toNat = g + k := by
      change (Blocks.graph (4*q+e) k h).vertexCoverNum.toNat = g+k
      rw [Blocks.vertexCover_eq_card_pairs, Blocks.pair_card]
      omega
    have hdom_le : T.totalDominationNumber ≤ g :=
      (Blocks.totalDomination_le q e he).trans_eq hg'
    have hdom : T.totalDominationNumber = g := by
      have hu := vertexCover_le T hT Blocks.graph_nontrivial (hpath.symm ▸ hp)
      rw [hcover, hpath] at hu
      have hm : min (p - 2) (T.totalDominationNumber / 2 - 1) ≤ k :=
        min_le_min_left _ (Nat.sub_le_sub_right (Nat.div_le_div_right hdom_le) _)
      omega
    exact ⟨Blocks.Vertex (4*q+e) k h, inferInstance, inferInstance, T, hT, hpath, hdom, hcover⟩
  · rintro t ⟨V,F,D,T,hT,hpT,hgT,htT⟩
    have hn : 2 ≤ Fintype.card V := hp.trans (hpT ▸ pathCover_le_card T)
    have hu := vertexCover_le T hT hn (hpT.symm ▸ hp)
    rwa [hpT,hgT,htT] at hu

end WOWII372Exact

#print axioms WOWII372Exact.exactMaximum
