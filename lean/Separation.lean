import Corners

namespace Richardson.Bounds
variable {D E : Band} {t m : Nat}

def Direct (r : Rename D E) := perm r 0 < perm r (D.n-1)

theorem boundary (r : Rename D E) (h : Corner D t) :
    ∃ a b m, a < t ∧ t ≤ b ∧ b < D.n ∧
      ((perm r a+1 = m ∧ perm r b = m) ∨ (perm r b+1 = m ∧ perm r a = m)) := by
  have l := h.1
  have n := h.2.1
  apply Classical.byContradiction
  intro none
  have same (j) (hj : j < E.n) : perm r.inv j < t ↔ perm r.inv 0 < t := by
    induction j with
    | zero => exact Iff.rfl
    | succ j ih =>
      have jn : j < E.n := by omega
      have e : perm r (perm r.inv j) = j := ext_inv r.toBij.rev jn
      have f : perm r (perm r.inv (j+1)) = j+1 := ext_inv r.toBij.rev hj
      have x : perm r.inv j < D.n := ext_lt r.toBij.rev jn
      have y : perm r.inv (j+1) < D.n := ext_lt r.toBij.rev hj
      refine Iff.trans ?_ (ih jn)
      constructor
      · intro a
        apply Classical.byContradiction
        intro b
        exact none ⟨_,_,j+1,a,by omega,x,.inr ⟨by rw [e],f⟩⟩
      · intro a
        apply Classical.byContradiction
        intro b
        exact none ⟨_,_,j+1,a,by omega,y,.inl ⟨by rw [e],f⟩⟩
  have u := same (perm r 0) (ext_lt r.toBij (by omega))
  have v := same (perm r t) (ext_lt r.toBij n)
  have inv (i) (hi : i < D.n) : perm r.inv (perm r i) = i := ext_inv r.toBij hi
  rw [inv 0 (by omega)] at u
  rw [inv t n] at v
  omega

theorem separate (g : Good D) (r : Rename D E) (h : Corner D t) :
    ∃ m, m ≤ E.n ∧ ((Direct r ∧ ∀ i, i < D.n → (perm r i < m ↔ i < t)) ∨
      (¬ Direct r ∧ ∀ i, i < D.n → (perm r i < m ↔ t ≤ i))) := by
  obtain ⟨a,b,m,ha,hb,bn,adj⟩ := boundary r h
  have tn := h.2.1
  have ep := h.1
  have a1 : perm r a < E.n := ext_lt r.toBij (by omega)
  have b1 : perm r b < E.n := ext_lt r.toBij bn
  have mn : m ≤ E.n := by omega
  have l := lock_boundary g h r ha hb bn adj
  have first := lock_block g l mn (blocks g h).1 (by omega)
  have last := lock_block g l mn (blocks g h).2 (by omega)
  have u := first a (by omega) (by omega)
  have v := last b hb (by omega)
  have w := last (D.n-1) (by omega) (by omega)
  refine ⟨m,mn,?_⟩
  unfold Direct
  rcases adj with he|he
  · refine .inl ⟨by omega,?_⟩
    intro i hi
    by_cases e : i < t
    · have := first i (by omega) (by omega); omega
    · have := last i (by omega) (by omega); omega
  · refine .inr ⟨by omega,?_⟩
    intro i hi
    by_cases e : i < t
    · have := first i (by omega) (by omega); omega
    · have := last i (by omega) (by omega); omega

theorem initial (f : Path) (h : t ≤ m) :
    sum (fun i => if i < t then f i else 0) m = sum f t := by
  induction m with
  | zero => have : t = 0 := by omega
            subst t; rfl
  | succ m ih =>
    by_cases e : t = m+1
    · subst t
      exact sum_eq (fun i hi => if_pos hi)
    rw [sum,if_neg (by omega),ih (by omega)]
    omega

theorem terminal (f : Path) (h : t ≤ m) :
    sum (fun i => if t ≤ i then f i else 0) m = sum f m - sum f t := by
  have a := sum_add (fun i => if i < t then f i else 0) (fun i => if t ≤ i then f i else 0) m
  rw [initial _ h] at a
  have b : (fun i => (if i < t then f i else 0) + (if t ≤ i then f i else 0)) = f := by
    funext i
    split <;> split <;> omega
  rw [b] at a
  omega

theorem cut_sum (g : Good D) (r : Rename D E) (h : Corner D t) (f : Path) :
    (Direct r ∧ sum (fun i => f (perm r i)) t = sum f t) ∨
    (¬ Direct r ∧ sum (fun i => f (perm r i)) t = sum f E.n - sum f (E.n-t)) := by
  obtain ⟨m,mn,side⟩ := separate g r h
  have tn := Nat.le_of_lt h.2.1
  have n := length_eq r.toBij
  have k (u : Path) : sum (fun i => if perm r i < m then u (perm r i) else 0) D.n = sum u m :=
    (perm_sum r.toBij (fun j => if j < m then u j else 0)).trans (initial _ mn)
  rcases side with ⟨d,e⟩|⟨d,e⟩
  · have l (u : Path) : sum (fun i => u (perm r i)) t = sum u m := by
      rw [← initial (fun i => u (perm r i)) tn,← k u]
      exact sum_eq (fun i hi => by simp only [e i hi])
    have a := l (fun _ => 1)
    rw [count,count] at a
    have tm : t = m := by omega
    exact .inl ⟨d,by rw [l,tm]⟩
  · have l (u : Path) : sum u E.n - sum (fun i => u (perm r i)) t = sum u m := by
      have a : sum (fun i => u (perm r i)) D.n = sum u E.n := perm_sum r.toBij u
      rw [← a,← terminal _ tn,← k u]
      exact sum_eq (fun i hi => by simp only [e i hi])
    have a := l (fun _ => 1)
    rw [count,count,count] at a
    have tm : E.n-t = m := by omega
    have := l f
    exact .inr ⟨d,by rw [tm]; omega⟩

theorem upper_test (g : Good D) {x : Path} (s : x 0 = 0)
    (z : x D.n = D.hi D.n) (bits : ∀ i, i < D.n → 0 ≤ step x i ∧ step x i ≤ 1)
    (ok : ∀ t, Corner D t → x t ≤ D.hi t) :
    ∀ t, t ≤ D.n → x t ≤ D.hi t := by
  have flat (i : Nat) (hi : i < D.n) (f : step D.hi i = 0) : x (i+1) ≤ D.hi (i+1) := by
    suffices ∀ j : Nat, ∀ a, a+j = D.n → 0 < a → step D.hi (a-1) = 0 →
        x a ≤ D.hi a from this (D.n-(i+1)) (i+1) (by omega) (by omega) (by simpa)
    intro j
    induction j with
    | zero =>
      intro a ha _ _
      have : a = D.n := by omega
      rw [this,z]; omega
    | succ j ih =>
      intro a ha pos prev
      have an : a < D.n := by omega
      by_cases h : step D.hi a = 1
      · exact ok _ ⟨pos,an,prev,h⟩
      have hb := g.high a an
      have e : step D.hi a = 0 := by omega
      have u := ih (a+1) (by omega) (by omega) (by simpa using e)
      have v := bits a an
      unfold step at e v
      omega
  intro t ht
  induction t with
  | zero => rw [s,g.h0]; omega
  | succ t ih =>
    by_cases e : step D.hi t = 0
    · exact flat _ ht e
    have a := bits t ht
    have b := g.high t ht
    have := ih (by omega)
    unfold step at a b e
    omega

end Richardson.Bounds
#print axioms Richardson.Bounds.cut_sum
