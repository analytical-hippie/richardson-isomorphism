import Metric

namespace Richardson
variable {R : Corridor} {x y : Basis R} {a b : Nat} {p q : Piece R}

def Col (p : Piece R) (i : Nat) := p.a ≤ i ∧ i < p.a + p.len

theorem Col.bound (ha : Col p a) : a < R.n := Nat.lt_of_lt_of_le ha.2 p.bound

theorem Col.unique (ha : Col p a) (hb : Col q a) : p = q := by
  have n := p.size
  have m := q.size
  unfold Col at ha hb
  by_cases e : a = p.a
  · have f : a = q.a := by
      by_cases h : q.a < a
      · have g := gap_at (p := q) (t := a) ⟨h,hb.2⟩
        rw [e,p.start] at g
        omega
      omega
    exact unique_piece (t := a+1) (p := p) (q := q) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
  have f : a ≠ q.a := by
    intro h
    have g := gap_at (p := p) (t := a) ⟨by omega,ha.2⟩
    rw [h,q.start] at g
    omega
  exact unique_piece (t := a) ⟨by omega,ha.2⟩ ⟨by omega,hb.2⟩

theorem Swap.cross (s : Swap x y a b) (_ab : a < b) (t) (at' : a < t) (tb : t ≤ b) :
    R.lo t < R.hi t := by
  have d (j) (hj : j ≤ b) : x.val j - y.val j = if a < j then 1 else 0 := by
    induction j with
    | zero => simp [x.property.1.start,y.property.1.start]
    | succ j ih =>
      specialize ih (by omega)
      by_cases h : j = a
      · subst j
        have e := s.xa
        have f := s.ya
        unfold bit step at e f
        split at ih <;> split <;> omega
      have e := s.same j (by have := s.bn; omega) h (by omega)
      unfold bit step at e
      split at ih <;> split <;> omega
  have := d t tb
  rw [if_pos at'] at this
  have := x.property.2 t
  have := y.property.2 t
  omega

theorem Swap.piece (v : Valid R) (s : Swap x y a b) :
    ∃ p : Piece R, Col p a ∧ Col p b := by
  have aux {u w : Basis R} {i j} (h : Swap u w i j) (ij : i < j) :
      ∃ p : Piece R, Col p i ∧ Col p j := by
    obtain ⟨c,hc⟩ := find_piece v (i+1) (h.cross ij _ (by omega) ij)
    unfold Covers at hc
    have e : j < c.a+c.len := by
      by_cases lt : j < c.a+c.len
      · exact lt
      have z := h.cross ij (c.a+c.len) (by omega) (by omega)
      rw [c.stop] at z
      omega
    exact ⟨c,⟨by omega,by omega⟩,⟨by omega,e⟩⟩
  by_cases ab : a < b
  · exact aux s ab
  have ne : a ≠ b := by intro e; have := s.xa; rw [e,s.xb] at this; omega
  obtain ⟨c,hb,ha⟩ := aux s.symm (by omega)
  exact ⟨c,ha,hb⟩

theorem monotone_walk {n k x} (h : Walk n k x) {i j : Nat} (ij : i ≤ j) : x i ≤ x j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst i
            omega
  | succ j ih =>
    by_cases e : i = j+1
    · rw [e]; omega
    have := ih (by omega)
    have m := h.bit j
    unfold step at m
    omega

/-- Saturate the upper path from a+1 through b. Before and after
that interval truncate the upper and lower paths at suitable heights. -/
theorem swap_forward (v : Valid R) (ha : Col p a) (hb : Col p b) (ab : a < b) :
    ∃ x y : Basis R, Swap x y a b := by
  let u : Path := fun t =>
    if t ≤ a then min (R.hi t) (R.hi (a+1)-1)
    else if t ≤ b then R.hi t else max (R.lo t) (R.hi b)
  have g (t) (l : a < t) (r : t ≤ b) : R.lo t < R.hi t :=
    gap_at (p := p) ⟨by have := ha.1; omega,by have := hb.2; omega⟩
  have ga := g (a+1) (by omega) ab
  have gb := g b ab (by omega)
  have ea : u a = R.hi (a+1)-1 := by
    have m := v.upper.bit a
    unfold step at m
    simp [u]
    omega
  have eb : u (b+1) = R.hi b := by
    have m := v.lower.bit b
    unfold step at m
    simp [u,show ¬ b+1 ≤ a by omega]
    omega
  have mid (t) (l : a < t) (r : t ≤ b) : u t = R.hi t := by
    simp [u,show ¬t ≤ a by omega,r]
  have ua : step u a = 1 := by unfold step; rw [ea,mid (a+1) (by omega) ab]; omega
  have ub : step u b = 0 := by unfold step; rw [eb,mid _ ab (by omega)]; omega
  have bounds (t) : R.lo t ≤ u t ∧ u t ≤ R.hi t := by
    have h := v.le t
    unfold u
    split
    · have := monotone_walk v.lower (i := t) (j := a+1) (by omega)
      omega
    split
    · omega
    · have := monotone_walk v.upper (i := b) (j := t) (by omega)
      omega
  have walk : Walk R.n R.k u := by
    constructor
    · have h := bounds 0
      rw [v.lower.start,v.upper.start] at h
      omega
    · intro t ht
      have h := bounds t
      rw [v.lower.finish _ ht,v.upper.finish _ ht] at h
      omega
    · intro t
      by_cases e : t = a
      · subst t; omega
      by_cases f : t = b
      · subst t; omega
      have l := v.lower.bit t
      have h := v.upper.bit t
      unfold step at l h ⊢
      by_cases ta : t < a
      · simp only [u,if_pos (show t+1 ≤ a by omega),if_pos (show t ≤ a by omega)]
        omega
      by_cases tb : t < b
      · rw [mid (t+1) (by omega) tb,mid t (by omega) (by omega)]
        omega
      simp only [u,if_neg (show ¬ t+1 ≤ a by omega),if_neg (show ¬ t ≤ a by omega),
        if_neg (show ¬ t+1 ≤ b by omega),if_neg (show ¬ t ≤ b by omega)]
      omega
  have other : Allowed R (shift u a b) := by
    refine ⟨shift_walk walk ab hb.bound ua ub,?_⟩
    intro t
    have h := bounds t
    unfold shift
    split
    · rename_i m
      have := g _ m.1 m.2
      rw [mid _ m.1 m.2]
      omega
    · omega
  refine ⟨⟨u,walk,bounds⟩,⟨_,other⟩,ha.bound,hb.bound,ua,?_,ub,?_,?_⟩
  · change step (shift u a b) a = 0
    rw [step_shift _ ab,ua]
    simp [Nat.ne_of_lt ab]
  · change step (shift u a b) b = 1
    rw [step_shift _ ab,ub]
    simp [Ne.symm (Nat.ne_of_lt ab)]
  · intro t _ l r
    change step u t = step (shift u a b) t
    rw [step_shift _ ab]
    simp [l,r]

theorem swap_exists (v : Valid R) (ha : Col p a) (hb : Col p b) (ne : a ≠ b) :
    ∃ x y : Basis R, Swap x y a b := by
  by_cases ab : a < b
  · exact swap_forward v ha hb ab
  obtain ⟨u,w,h⟩ := swap_forward v hb ha (by omega)
  exact ⟨w,u,h.symm⟩

end Richardson
#print axioms Richardson.swap_exists
#print axioms Richardson.Swap.piece
