import Exchanges

namespace Richardson
variable {R Q : Corridor} {e : GraphIso R Q} {p : Piece R} {q : Piece Q}
  {a b c d : Nat}

def ImageEdge (e : GraphIso R Q) (a b c d : Nat) :=
  ∃ x y, Swap x y a b ∧ Swap (e.f x) (e.f y) c d

theorem image_exists (v : Valid R) (e : GraphIso R Q)
    (ha : Col p a) (hb : Col p b) (ne : a ≠ b) :
    ∃ c d, ImageEdge e a b c d := by
  obtain ⟨x,y,s⟩ := swap_exists v ha hb ne
  obtain ⟨c,d,t⟩ := adj_swap ((e.edges _ _).1 s.adj)
  exact ⟨c,d,x,y,s,t⟩

theorem ImageEdge.diff (h : ImageEdge e a b c d) (x : Basis R) :
    bit x a - bit x b = bit (e.f x) c - bit (e.f x) d := by
  obtain ⟨_,_,s,t⟩ := h
  exact transport_diff e s t x

theorem Swap.changed {x y : Basis R} (s : Swap x y a b) {i} (hn : i < R.n)
    (ht : bit x i ≠ bit y i) : i = a ∨ i = b := by
  by_cases ha : i = a
  · exact .inl ha
  exact .inr (Classical.byContradiction fun hb => ht (s.same i hn ha hb))

theorem Swap.down {x y : Basis R} (s : Swap x y a b) {i} (hn : i < R.n)
    (ht : bit y i < bit x i) : i = a := by
  rcases s.changed hn (by omega) with h|h
  · exact h
  · rw [h,s.xb,s.yb] at ht
    omega

/-- The directed edges in a star must share their initial endpoint
or their final endpoint. This is read from the metric alone. -/
theorem overlap {b' c' d'} (h : ImageEdge e a b c d) (h' : ImageEdge e a b' c' d') :
    c = c' ∨ d = d' := by
  obtain ⟨x,y,s,t⟩ := h
  have u := h'.diff x
  have w := h'.diff y
  obtain ⟨_,_,r,l⟩ := h'
  have ha := s.xa
  have ya := s.ya
  have ne : b' ≠ a := by intro he; have := r.xb; rw [he,r.xa] at this; omega
  have le : bit x b' ≤ bit y b' := by
    by_cases hlt : bit y b' < bit x b'
    · exact False.elim (ne (s.down r.bn hlt))
    omega
  by_cases g : bit (e.f y) c' < bit (e.f x) c'
  · exact .inl (t.down l.an g).symm
  exact .inr (t.symm.down l.bn (by omega)).symm

def flip (s : Bool) (z : Int) := if s then 1-z else z

theorem flip_twice (s) (z) : flip s (flip s z) = z := by
  cases s <;> simp [flip] <;> omega

def Fan (e : GraphIso R Q) (p : Piece R) (a c : Nat) (s : Bool) :=
  ∀ b, Col p b → a ≠ b →
    ∃ d, if s then ImageEdge e a b d c else ImageEdge e a b c d

theorem fan_exists (v : Valid R) (e : GraphIso R Q) (p : Piece R) :
    ∃ c s, Fan e p p.a c s := by
  have l := p.size
  have a : Col p p.a := ⟨by omega,by omega⟩
  have b : Col p (p.a+1) := ⟨by omega,by omega⟩
  obtain ⟨c,d,h⟩ := image_exists v e a b (by omega)
  by_cases all : ∀ i j k, Col p i → ImageEdge e p.a i j k → c = j
  · refine ⟨c,false,?_⟩
    intro i hi ne
    obtain ⟨j,k,t⟩ := image_exists v e a hi ne
    have := all _ _ _ hi t
    subst j
    exact ⟨k,t⟩
  · have witness : ∃ i j k, Col p i ∧ ImageEdge e p.a i j k ∧ c ≠ j := by
      apply Classical.byContradiction
      intro none
      exact all fun i j k hi h' => Classical.byContradiction fun n => none ⟨i,j,k,hi,h',n⟩
    obtain ⟨i,j,k,_,h',ne⟩ := witness
    have eq := (overlap h h').resolve_left ne
    subst k
    refine ⟨d,true,?_⟩
    intro t ht nt
    obtain ⟨r,s,g⟩ := image_exists v e a ht nt
    have one := overlap h g
    have two := overlap h' g
    have ds : d = s := by omega
    subst s
    exact ⟨r,g⟩

theorem endpoint (p : Piece R) (x : Basis R) :
    x.val p.a = R.lo p.a ∧ x.val (p.a+p.len) = R.lo (p.a+p.len) := by
  have a := x.property.2 p.a
  have b := x.property.2 (p.a+p.len)
  rw [p.start] at a ⊢
  rw [p.stop] at b ⊢
  omega

theorem piece_mixed (v : Valid R) (p : Piece R) (x : Basis R) :
    (∃ i, Col p i ∧ bit x i = 0) ∧ (∃ i, Col p i ∧ bit x i = 1) := by
  have l := p.size
  have h : Col p p.a := ⟨by omega,by omega⟩
  obtain ⟨y,z,s⟩ := swap_exists v h (b := p.a+1) ⟨by omega,by omega⟩ (by omega)
  have cmp (u w : Basis R) (start : bit u p.a < bit w p.a) :
      ∃ t, Col p t ∧ bit w t < bit u t := by
    apply Classical.byContradiction
    intro none
    have a := endpoint p u
    have b := endpoint p w
    have rise (n) (hn : p.a < n) (le : n ≤ p.a + p.len) : u.val n < w.val n := by
      induction n with
      | zero => omega
      | succ n ih =>
        by_cases e : n = p.a
        · subst n
          unfold bit step at start
          omega
        have lt := ih (by omega) (by omega)
        have up : ¬ bit w n < bit u n := fun hh => none ⟨n,⟨by omega,le⟩,hh⟩
        unfold bit step at up
        omega
    have := rise (p.a+p.len) (by omega) (by omega)
    omega
  have hx : 0 ≤ bit x p.a ∧ bit x p.a ≤ 1 := x.property.1.bit _
  by_cases e : bit x p.a = 0
  · obtain ⟨t,ht,lt⟩ := cmp x y (by have := s.xa; omega)
    have hy : 0 ≤ bit y t := (y.property.1.bit _).1
    have ux : bit x t ≤ 1 := (x.property.1.bit _).2
    exact ⟨⟨_,h,e⟩,⟨_,ht,by omega⟩⟩
  · obtain ⟨t,ht,lt⟩ := cmp z x (by have := s.ya; omega)
    have hz : bit z t ≤ 1 := (z.property.1.bit _).2
    have ux : 0 ≤ bit x t := (x.property.1.bit _).1
    exact ⟨⟨_,ht,by omega⟩,⟨_,h,by omega⟩⟩

def Aligned (e : GraphIso R Q) (p : Piece R) (q : Piece Q) :=
  ∃ s : Bool, ∀ i, Col p i → ∃ j, Col q j ∧ ∀ x, bit x i = flip s (bit (e.f x) j)

theorem align (v : Valid R) (w : Valid Q) (e : GraphIso R Q) (p : Piece R) :
    ∃ q, Aligned e p q := by
  obtain ⟨c,s,h⟩ := fan_exists v e p
  have l := p.size
  obtain ⟨d,t⟩ := h (p.a+1) ⟨by omega,by omega⟩ (by omega)
  have existsQ : ∃ q : Piece Q, Col q c := by
    split at t
    · obtain ⟨_,_,_,u⟩ := t
      obtain ⟨q,_,qc⟩ := u.piece w
      exact ⟨q,qc⟩
    · obtain ⟨_,_,_,u⟩ := t
      obtain ⟨q,qc,_⟩ := u.piece w
      exact ⟨q,qc⟩
  obtain ⟨q,qc⟩ := existsQ
  have diff (i) (hi : Col p i) : ∃ j, Col q j ∧ ∀ x,
      bit x p.a - bit x i = flip s (bit (e.f x) c) - flip s (bit (e.f x) j) := by
    by_cases eq : p.a = i
    · subst i
      exact ⟨c,qc,fun _ => by omega⟩
    obtain ⟨j,hj⟩ := h i hi eq
    cases s
    · have g : ImageEdge e p.a i c j := hj
      obtain ⟨_,_,_,u⟩ := hj
      obtain ⟨r,rc,rj⟩ := u.piece w
      rw [rc.unique qc] at rj
      exact ⟨j,rj,g.diff⟩
    · have g : ImageEdge e p.a i j c := hj
      obtain ⟨_,_,_,u⟩ := hj
      obtain ⟨r,rj,rc⟩ := u.piece w
      rw [rc.unique qc] at rj
      refine ⟨j,rj,fun x => ?_⟩
      have := g.diff x
      simp only [flip,if_true]
      omega
  have base (x) : bit x p.a = flip s (bit (e.f x) c) := by
    obtain ⟨⟨i,hi,xi⟩,⟨j,hj,xj⟩⟩ := piece_mixed v p x
    obtain ⟨r,_,hr⟩ := diff i hi
    obtain ⟨u,_,hu⟩ := diff j hj
    have ir : 0 ≤ bit (e.f x) r ∧ bit (e.f x) r ≤ 1 := (e.f x).property.1.bit _
    have iu : 0 ≤ bit (e.f x) u ∧ bit (e.f x) u ≤ 1 := (e.f x).property.1.bit _
    specialize hr x
    specialize hu x
    cases s <;> simp only [flip,Bool.false_eq_true,if_false,if_true] at hr hu ⊢ <;> omega
  refine ⟨q,s,?_⟩
  intro i hi
  obtain ⟨j,hj,g⟩ := diff i hi
  exact ⟨j,hj,fun x => by have := base x; have := g x; omega⟩

end Richardson
#print axioms Richardson.align
