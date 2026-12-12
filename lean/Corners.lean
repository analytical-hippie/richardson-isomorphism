import Rounding

namespace Richardson.Bounds
variable {D E : Band} {t m a b : Nat}

structure Tight (D : Band) (t : Nat) (x : Path) : Prop extends Trace D x where
  touch : x t = D.hi t

def Locked (r : Rename D E) (t m : Nat) :=
  ∀ x y, Tight D t x → Trace E y → (∀ i, i < D.n → step y (perm r i) = step x i) →
    ∀ z w, Tight D t z → Trace E w → (∀ i, i < D.n → step w (perm r i) = step z i) →
    y m = w m

theorem high_ends (g : Good D) : step D.hi 0 = 1 ∧ step D.hi (D.n-1) = 0 := by
  have n := g.size
  have a := g.low 0 (by omega)
  have b := g.high 0 (by omega)
  have c := g.low (D.n-1) (by omega)
  have d := g.high (D.n-1) (by omega)
  have l := g.gap 1 (by omega) n
  have h := g.gap (D.n-1) (by omega) (by omega)
  have := g.l0
  have := g.h0
  have := g.stop
  simp only [step,Nat.zero_add,Nat.sub_add_cancel (show 1 ≤ D.n by omega)] at *
  omega

theorem tight_move (g : Good D) (ab : a < b) (bn : b < D.n)
    (one : step D.hi a = 1) (zero : step D.hi b = 0) (side : b < t ∨ t ≤ a) :
    Tight D t (shift D.hi a b) := by
  constructor
  · constructor
    · simp [shift,g.h0]
    · intro i hi
      rw [step_shift _ ab]
      have h := g.high i hi
      by_cases ea : i = a
      · subst i; simp [one,Nat.ne_of_lt ab]
      by_cases eb : i = b
      · subst i; simp [zero,ea]
      simpa [ea,eb]
    · intro i hi
      unfold shift
      split
      · rename_i h
        have := g.gap i (by omega) (by omega)
        omega
      have := g.le i hi
      omega
  · simp [shift,show ¬ (a < t ∧ t ≤ b) by omega]

structure Block (D : Band) (t l u : Nat) : Prop where
  lo : step D.hi l = 1
  hi : step D.hi u = 0
  un : u < D.n
  side : u < t ∨ t ≤ l

theorem blocks (g : Good D) (h : Corner D t) :
    Block D t 0 (t-1) ∧ Block D t t (D.n-1) := by
  obtain ⟨a,b,c,d⟩ := h
  exact ⟨⟨(high_ends g).1,c,by omega,.inl (by omega)⟩,
    ⟨d,(high_ends g).2,by omega,.inr (by omega)⟩⟩

theorem variable_bit (g : Good D) {l u i} (s : Block D t l u)
    (li : l ≤ i) (iu : i ≤ u) :
    (∃ x, Tight D t x ∧ step x i = 0) ∧ (∃ y, Tight D t y ∧ step y i = 1) := by
  have top : Tight D t D.hi := ⟨g.top,rfl⟩
  have n := s.un
  have si := s.side
  have h := g.high i (by omega)
  by_cases z : step D.hi i = 0
  · have lt : l < i := by
      have a := s.lo
      by_cases e : l = i
      · rw [e] at a; omega
      omega
    exact ⟨⟨_,top,z⟩,⟨_,tight_move g lt (by omega) s.lo z (by omega),
      by rw [step_shift _ lt]; simp [z,Ne.symm (Nat.ne_of_lt lt)]⟩⟩
  have one : step D.hi i = 1 := by omega
  have lt : i < u := by
    have a := s.hi
    by_cases e : i = u
    · rw [e] at one; omega
    omega
  exact ⟨⟨_,tight_move g lt n one s.hi (by omega),
    by rw [step_shift _ lt]; simp [one,Nat.ne_of_lt lt]⟩,⟨_,top,one⟩⟩

theorem lock_boundary (g : Good D) (h : Corner D t) (r : Rename D E)
    (ha : a < t) (hb : t ≤ b) (bn : b < D.n)
    (adj : (perm r a+1 = m ∧ perm r b = m) ∨ (perm r b+1 = m ∧ perm r a = m)) :
    Locked r t m := by
  have mn : m ≤ E.n := by
    have u : perm r a < E.n := ext_lt r.toBij (by have := h.2.1; omega)
    have v : perm r b < E.n := ext_lt r.toBij bn
    omega
  obtain ⟨⟨x,hx,xa⟩,_⟩ := variable_bit g (blocks g h).1 (i := a) (by omega) (by omega)
  obtain ⟨_,⟨y,hy,yb⟩⟩ := variable_bit g (blocks g h).2 (i := b) hb (by omega)
  obtain ⟨u,hu,mx⟩ := maps r hx.toTrace
  obtain ⟨v,hv,my⟩ := maps r hy.toTrace
  have eq (z w) (hz : Tight D t z) (hw : Trace E w)
      (mz : ∀ i, i < D.n → step w (perm r i) = step z i) :
      w m = if perm r a < perm r b then E.hi m else E.lo m := by
    apply Classical.byContradiction
    intro ne
    have l := hw.bound _ mn
    have sl : (perm r a < perm r b → w m < E.hi m) ∧
        (perm r b < perm r a → E.lo m < w m) := by split at ne <;> omega
    exact cannot_raise r (Nat.le_of_lt h.2.1) hx.touch hy.touch hz.touch
      hx.start hy.start hz.start mx my mz ha hb bn (make_triple hu hv hw adj
        ((mx _ (by have := h.2.1; omega)).trans xa) ((my _ bn).trans yb) sl)
  exact fun i j hi hj e k l hk hl f => (eq i j hi hj e).trans (eq k l hk hl f).symm

theorem lock_swap (g : Good D) {r : Rename D E} (lock : Locked r t m) (mn : m ≤ E.n)
    (ab : a < b) (bn : b < D.n) (one : step D.hi a = 1)
    (zero : step D.hi b = 0) (side : b < t ∨ t ≤ a) :
    perm r a < m ↔ perm r b < m := by
  have down := tight_move g ab bn one zero side
  obtain ⟨x,hx,ex⟩ := maps r g.top
  obtain ⟨y,hy,ey⟩ := maps r down.toTrace
  have e := lock _ _ ⟨g.top,rfl⟩ hx ex _ _ down hy ey
  have same (j) (hj : j < m) : step x j = step (fun i => y i + bump (perm r a) (perm r b) i) j := by
    let i := perm r.inv j
    have jn : j < E.n := by omega
    have hi : i < D.n := ext_lt r.toBij.rev jn
    have ji : perm r i = j := ext_inv r.toBij.rev jn
    have a1 := ex i hi
    have a2 := ey i hi
    rw [ji] at a1 a2
    rw [step_shift _ ab] at a2
    have iff (k) (kn : k < D.n) : j = perm r k ↔ i = k := by
      constructor
      · intro q; unfold i; rw [q]; exact ext_inv r.toBij kn
      · intro q; rw [← q,ji]
    have b1 := step_bump (perm r a) (perm r b) j
    simp only [iff a (by omega),iff b bn] at b1
    simp only [step] at a1 a2 b1 ⊢
    omega
  have eq := sum_eq same
  rw [telescope,telescope] at eq
  simp only [hx.start,hy.start,bump,Nat.not_lt_zero,if_false] at eq
  split at eq <;> split at eq <;> omega

theorem lock_block (g : Good D) {r : Rename D E} (lock : Locked r t m)
    (mn : m ≤ E.n) {l u} (s : Block D t l u) (lu : l ≤ u)
    (i) (li : l ≤ i) (iu : i ≤ u) : perm r i < m ↔ perm r l < m := by
  have n := s.un
  have si := s.side
  have h := g.high i (by omega)
  by_cases z : step D.hi i = 0
  · have ne : l ≠ i := by intro e; rw [← e,s.lo] at z; omega
    exact (lock_swap g lock mn (by omega : l < i) (by omega) s.lo z (by omega)).symm
  have one : step D.hi i = 1 := by omega
  have ne : i ≠ u := by intro e; rw [e,s.hi] at one; omega
  have lt : l < u := by omega
  exact (lock_swap g lock mn (by omega : i < u) n one s.hi (by omega)).trans
    (lock_swap g lock mn lt n s.lo s.hi si).symm

end Richardson.Bounds
#print axioms Richardson.Bounds.lock_block
#print axioms Richardson.Bounds.lock_boundary
