module

public import WOWII372Exact.Paths
public import WOWII372Exact.Upper

@[expose] public section

open SimpleGraph Finset

namespace WOWII372Exact.Blocks

variable {a k h : ℕ}

def place (i : Block k h) (j : ℕ) (hj : j ≤ steps a k h i) : Vertex a k h :=
  ⟨i,⟨j, by omega⟩⟩

theorem adjacent_at {x y : Vertex a k h} (hi : x.1 = y.1)
    (hj : x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val) :
    (graph a k h).Adj x y := by
  obtain ⟨i,u⟩ := x
  obtain ⟨j,v⟩ := y
  change i = j at hi
  subst j
  have hv : u.val + 1 = v.val ∨ v.val + 1 = u.val := hj
  exact (blockHom (a:=a) i).map_adj (pathGraph_adj.mpr hv)

abbrev Mark (q e k : ℕ) := Fin (2*q+e+1) ⊕ ((Fin k × Fin 2) ⊕ Unit)

def firstPosition (e t : ℕ) : ℕ :=
  if e = 0 then
    if t = 0 then 1 else 4*((t-1)/2+1)+(t-1)%2
  else 4*(t/2)+1+t%2

theorem firstPosition_le (q e : ℕ) (he : e ≤ 1) (t : Fin (2*q+e+1)) :
    firstPosition e t.val ≤ 4*q+e+2 := by
  have := t.isLt
  simp only [firstPosition]
  split_ifs <;> omega

def middle (j : Fin k) : Block k h := ⟨j.val+1, by have := j.isLt; omega⟩
def last (k h : ℕ) : Block k h := ⟨k+1, by omega⟩

theorem steps_first : steps a k h 0 = a+2 := by simp [steps]

theorem steps_middle (j : Fin k) : steps a k h (middle j) = 5 := by
  have hj : j.val + 1 ≤ k := by have := j.isLt; omega
  simp [steps, middle, hj]

theorem steps_last : steps a k h (last k h) = 2 := by
  simp [steps, last, show ¬ k+1 ≤ k by omega]

def mark (q e : ℕ) (he : e ≤ 1) : Mark q e k → Vertex (4*q+e) k h
  | .inl t => place 0 (firstPosition e t.val) (by
      rw [steps_first]; exact firstPosition_le q e he t)
  | .inr (.inl (j,t)) => place (middle j) (1+3*t.val) (by
      rw [steps_middle]; have := t.isLt; omega)
  | .inr (.inr ()) => place (last k h) 1 (by rw [steps_last]; decide)

theorem mark_first_one (q e : ℕ) (he : e ≤ 1) :
    (mark (k:=k) (h:=h) q e he (.inl 0)).2.val = 1 := by
  change firstPosition e (0 : Fin (2*q+e+1)).val = 1
  simp [firstPosition]

theorem bridgeSource_mark (q e : ℕ) (he : e ≤ 1) (b : Bridge k h) :
    ∃ m, mark (k:=k) q e he m = bridgeSource b := by
  have hb := b.2
  by_cases hc : 1 < b.1.val ∧ b.1.val ≤ k+1
  · let j : Fin k := ⟨b.1.val-2, by omega⟩
    refine ⟨.inr (.inl (j,1)), vertex_eq ?_ ?_⟩
    · apply Fin.ext
      simp [mark, middle, place, parent, bridgeSource, hc.2, j]
      omega
    · change 1+3*(1 : Fin 2).val = if _ then _ else _
      simp [hc]
  · refine ⟨.inl 0, vertex_eq ?_ ?_⟩
    · apply Fin.ext
      simp only [mark, place, bridgeSource, parent, Fin.val_zero]
      split_ifs <;> omega
    · rw [mark_first_one]
      change 1 = if _ then _ else _
      simp [hc]

theorem bridgeTarget_mark (q e : ℕ) (he : e ≤ 1) (b : Bridge k h)
    (hb : b.1.val ≤ k+1) :
    ∃ m, mark (k:=k) q e he m = bridgeTarget b := by
  have hn := b.2
  by_cases hd : b.1.val = k+1
  · refine ⟨.inr (.inr ()), vertex_eq (Fin.ext hd.symm) ?_⟩
    change 1 = if _ then _ else _
    simp [hb]
  · let j : Fin k := ⟨b.1.val-1, by omega⟩
    refine ⟨.inr (.inl (j,0)), vertex_eq ?_ ?_⟩
    · apply Fin.ext
      change b.1.val-1+1 = b.1.val
      omega
    · change 1+3*(0 : Fin 2).val = if _ then _ else _
      simp [hb]

theorem first_has_neighbor (q e : ℕ) (he : e ≤ 1) (x : ℕ)
    (hx : x ≤ 4*q+e+2) (hx' : x ≠ 1 ∨ e = 1) :
    ∃ t : Fin (2*q+e+1),
      x+1 = firstPosition e t.val ∨ firstPosition e t.val+1 = x := by
  by_cases hz : e = 0
  · subst e
    by_cases hsmall : x ≤ 2
    · refine ⟨0, ?_⟩
      simp [firstPosition]
      omega
    · have hrem : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
      rcases hrem with hr | hr | hr | hr
      · let t : Fin (2*q+0+1) := ⟨2*(x/4), by omega⟩
        refine ⟨t, Or.inl ?_⟩
        simp only [firstPosition, t]
        split_ifs <;> omega
      · let t : Fin (2*q+0+1) := ⟨2*(x/4)-1, by omega⟩
        refine ⟨t, Or.inr ?_⟩
        simp only [firstPosition, t]
        split_ifs <;> omega
      · let t : Fin (2*q+0+1) := ⟨2*(x/4), by omega⟩
        refine ⟨t, Or.inr ?_⟩
        simp only [firstPosition, t]
        split_ifs <;> omega
      · let t : Fin (2*q+0+1) := ⟨2*(x/4)+1, by omega⟩
        refine ⟨t, Or.inl ?_⟩
        simp [firstPosition, t]
        omega
  · have hrem : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    rcases hrem with hr | hr | hr | hr
    · let t : Fin (2*q+e+1) := ⟨2*(x/4), by omega⟩
      refine ⟨t, Or.inl ?_⟩
      simp [firstPosition, hz, t]
      omega
    · let t : Fin (2*q+e+1) := ⟨2*(x/4)+1, by omega⟩
      refine ⟨t, Or.inl ?_⟩
      simp [firstPosition, hz, t]
      omega
    · let t : Fin (2*q+e+1) := ⟨2*(x/4), by omega⟩
      refine ⟨t, Or.inr ?_⟩
      simp [firstPosition, hz, t]
      omega
    · let t : Fin (2*q+e+1) := ⟨2*(x/4)+1, by omega⟩
      refine ⟨t, Or.inr ?_⟩
      simp [firstPosition, hz, t]
      omega

theorem totalDomination_le (q e : ℕ) (he : e ≤ 1) :
    (graph (4*q+e) k h).totalDominationNumber ≤ 2*q+e+2*(k+1) := by
  classical
  let f := mark (k:=k) (h:=h) q e he
  let D := univ.image f
  have hD : (graph (4*q+e) k h).IsTotalDominating (D : Set _) := by
    intro v
    suffices ∃ m, (graph (4*q+e) k h).Adj v (f m) by
      obtain ⟨m, hm⟩ := this
      exact ⟨f m,mem_image.mpr ⟨m,mem_univ _,rfl⟩,hm⟩
    have incoming (b : Bridge k h) (hv : v = bridgeTarget b) :
        ∃ m, (graph (4*q+e) k h).Adj v (f m) := by
      obtain ⟨m, hm⟩ := bridgeSource_mark q e he b
      exact ⟨m, by
        change (graph _ k h).Adj v (mark q e he m)
        rw [hm,hv]
        exact (bridge_adj b).symm⟩
    have outgoing (b : Bridge k h) (hb : b.1.val ≤ k+1) (hv : v = bridgeSource b) :
        ∃ m, (graph (4*q+e) k h).Adj v (f m) := by
      obtain ⟨m, hm⟩ := bridgeTarget_mark q e he b hb
      exact ⟨m, by
        change (graph _ k h).Adj v (mark q e he m)
        rw [hm,hv]
        exact bridge_adj b⟩
    by_cases hfirst : v.1.val = 0
    · have h0 : v.1 = 0 := Fin.ext hfirst
      have hx := v.2.isLt
      have hs : steps (4*q+e) k h v.1 = 4*q+e+2 := by rw [h0, steps_first]
      by_cases hlocal : v.2.val ≠ 1 ∨ e = 1
      · obtain ⟨t, ht⟩ := first_has_neighbor q e he v.2.val (by omega) hlocal
        exact ⟨.inl t, adjacent_at h0 ht⟩
      · let b := nextBridge (h:=h) (0 : Exit k)
        apply outgoing b (by change 1 ≤ k+1; omega)
        apply vertex_eq h0
        have hv : v.2.val = 1 := by omega
        simp [b, nextBridge, bridgeSource, hv]
    · let b : Bridge k h := ⟨v.1, hfirst⟩
      have hx := v.2.isLt
      by_cases hmid : v.1.val ≤ k
      · let j : Fin k := ⟨v.1.val-1, by omega⟩
        have hj : v.1 = middle j := Fin.ext (by change v.1.val = v.1.val-1+1; omega)
        have hs : steps (4*q+e) k h v.1 = 5 := by rw [hj, steps_middle]
        have hv : v.2.val = 0 ∨ v.2.val = 1 ∨ v.2.val = 2 ∨
            v.2.val = 3 ∨ v.2.val = 4 ∨ v.2.val = 5 := by omega
        rcases hv with hv | hv | hv | hv | hv | hv
        · exact ⟨.inr (.inl (j,0)), adjacent_at hj (Or.inl (by change v.2.val+1=1; omega))⟩
        · apply incoming b (vertex_eq rfl _)
          change v.2.val = if _ then _ else _
          simp [b, hv, show v.1.val ≤ k+1 by omega]
        · exact ⟨.inr (.inl (j,0)), adjacent_at hj (Or.inr (by change 1+1=v.2.val; omega))⟩
        · exact ⟨.inr (.inl (j,1)), adjacent_at hj (Or.inl (by change v.2.val+1=4; omega))⟩
        · let i : Exit k := ⟨v.1.val, by omega⟩
          let c := nextBridge (h:=h) i
          have hc : c.1.val ≤ k+1 := by change v.1.val+1 ≤ k+1; omega
          apply outgoing c hc
          apply vertex_eq
          · apply Fin.ext
            simp [c, i, nextBridge, bridgeSource, parent, show v.1.val+1 ≤ k+1 by omega]
          · simp [c, i, nextBridge, bridgeSource, hv, show 1 < v.1.val+1 by omega,
              show v.1.val+1 ≤ k+1 by omega]
        · exact ⟨.inr (.inl (j,1)), adjacent_at hj (Or.inr (by change 4+1=v.2.val; omega))⟩
      · by_cases hlast : v.1.val = k+1
        · have hj : v.1 = last k h := Fin.ext hlast
          have hs : steps (4*q+e) k h v.1 = 2 := by rw [hj, steps_last]
          by_cases hv : v.2.val = 1
          · apply incoming b (vertex_eq rfl _)
            change v.2.val = if _ then _ else _
            simp [b, hv, hlast]
          · exact ⟨.inr (.inr ()), adjacent_at hj (by change v.2.val+1=1 ∨ 1+1=v.2.val; omega)⟩
        · have hgt : ¬ v.1.val ≤ k+1 := by omega
          have hs : steps (4*q+e) k h v.1 = 0 := by simp [steps, hfirst, hmid, hlast]
          apply incoming b (vertex_eq rfl _)
          change v.2.val = if _ then _ else _
          simp [b, hgt, show v.2.val = 0 by omega]
  exact (Nat.sInf_le (show D.card ∈ {n | ∃ S : Finset (Vertex (4*q+e) k h),
    (graph (4*q+e) k h).IsTotalNDominatingSet n S} from ⟨D,hD,rfl⟩)).trans
    (card_image_le.trans_eq (by simp [Mark]; omega))

end WOWII372Exact.Blocks
