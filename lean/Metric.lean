import Components

namespace Richardson
variable {R Q : Corridor}

abbrev bit (x : Basis R) := step x.val

structure Swap (x y : Basis R) (a b : Nat) : Prop where
  an : a < R.n
  bn : b < R.n
  xa : bit x a = 1
  ya : bit y a = 0
  xb : bit x b = 0
  yb : bit y b = 1
  same : ∀ t, t < R.n → t ≠ a → t ≠ b → bit x t = bit y t

variable {x y : Basis R} {a b : Nat}

theorem Swap.symm (s : Swap x y a b) : Swap y x b a :=
  ⟨s.bn,s.an,s.yb,s.xb,s.ya,s.xa,fun t ht hb ha => (s.same t ht ha hb).symm⟩

theorem Swap.adj (s : Swap x y a b) : Adj x y := by
  have a1 := s.xa
  have a0 := s.ya
  have b0 := s.xb
  constructor
  · intro e
    rw [e] at a1
    omega
  refine ⟨a,?_⟩
  intro t ht h1 h0
  change bit x t = 1 at h1
  change bit y t = 0 at h0
  apply Classical.byContradiction
  intro ne
  have nb : t ≠ b := by intro e; rw [e] at h1; omega
  have := s.same t ht ne nb
  omega

theorem adj_swap (h : Adj x y) : ∃ a b, Swap x y a b := by
  obtain ⟨a,ha,xa,ya⟩ := differs h.1
  obtain ⟨b,hb,yb,xb⟩ := differs (Ne.symm h.1)
  obtain ⟨u,hu⟩ := h.2
  have au := hu a ha xa ya
  have ab : a ≠ b := by intro e; rw [e] at xa; omega
  have mono (t : Nat) (ht : t < R.n) (na : t ≠ a) : step x.val t ≤ step y.val t := by
    have hx := x.property.1.bit t
    have hy := y.property.1.bit t
    have ne : ¬ (step x.val t = 1 ∧ step y.val t = 0) :=
      fun e => na ((hu _ ht e.1 e.2).trans au.symm)
    omega
  let gap := fun t => y.val t - x.val t + (if a < t then (1:Int) else 0) -
    (if b < t then (1:Int) else 0)
  have inc (t) (ht : t < R.n) : gap t ≤ gap (t+1) := by
    by_cases atA : t = a
    · subst t
      unfold gap step at *
      split <;> split <;> split <;> split <;> omega
    have m := mono t ht atA
    by_cases atB : t = b
    · subst t
      unfold step at yb xb
      unfold gap
      split <;> split <;> split <;> split <;> omega
    unfold step at m
    unfold gap
    split <;> split <;> split <;> split <;> omega
  have both (i j) (le : i ≤ j) (bound : j ≤ R.n) : gap i ≤ gap j := by
    induction j with
    | zero => have : i = 0 := by omega
              subst i
              omega
    | succ j ih =>
      by_cases eq : i = j+1
      · rw [eq]; omega
      have := ih (by omega) (by omega)
      have := inc j bound
      omega
  have ends : gap 0 = gap R.n := by
    simp [gap,x.property.1.start,y.property.1.start,ha,hb,
      x.property.1.finish _ (Nat.le_refl _),y.property.1.finish _ (Nat.le_refl _)]
  refine ⟨a,b,ha,hb,xa,ya,xb,yb,?_⟩
  intro t ht na nb
  have e : gap t = gap (t+1) := by
    have := both 0 t (by omega) (by omega)
    have := both (t+1) R.n ht (by omega)
    have := inc t ht
    omega
  unfold gap at e
  unfold bit step
  have t1 : a < t+1 ↔ a < t := by omega
  have t2 : b < t+1 ↔ b < t := by omega
  simp only [t1,t2] at e
  omega

def dist (x y : Basis R) := R.k - columnSum (bit y) x.val R.n

theorem dist_symm (x y : Basis R) : dist x y = dist y x := by
  have h (n) : columnSum (bit y) x.val n = columnSum (bit x) y.val n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [columnSum,columnSum,ih]; unfold bit; rw [Int.mul_comm]
  unfold dist
  rw [h]

theorem dist_nonneg (x y : Basis R) : 0 ≤ dist x y := by
  have h (n) : columnSum (bit y) x.val n ≤ x.val n := by
    induction n with
    | zero => simp [columnSum,x.property.1.start]
    | succ n ih =>
      have hx := x.property.1.bit n
      have hy := y.property.1.bit n
      rw [columnSum]
      have e : step y.val n = 0 ∨ step y.val n = 1 := by omega
      change columnSum (bit y) x.val n + step y.val n * step x.val n ≤ _
      rcases e with e|e <;> rw [e] <;> simp only [Int.zero_mul,Int.one_mul] <;>
        simp only [step] at hx ⊢ <;> omega
  have a := h R.n
  rw [x.property.1.finish _ (Nat.le_refl _)] at a
  unfold dist
  omega

theorem dist_self (x : Basis R) : dist x x = 0 := by
  have h (n) : columnSum (bit x) x.val n = x.val n := by
    induction n with
    | zero => simp [columnSum,x.property.1.start]
    | succ n ih =>
      have hx := x.property.1.bit n
      rw [columnSum,ih]
      unfold bit
      have e : step x.val n = 0 ∨ step x.val n = 1 := by omega
      rcases e with e|e <;> rw [e] <;> unfold step at e <;> omega
  unfold dist
  rw [h,x.property.1.finish _ (Nat.le_refl _)]
  omega

theorem Swap.diff (s : Swap x y a b) (z : Basis R) :
    dist y z - dist x z = bit z a - bit z b := by
  have ab : a ≠ b := by
    have e := s.xa
    intro h
    rw [h,s.xb] at e
    omega
  have h (n) (hn : n ≤ R.n) :
      columnSum (bit z) x.val n - columnSum (bit z) y.val n =
      (if a < n then bit z a else 0) - (if b < n then bit z b else 0) := by
    induction n with
    | zero => simp [columnSum]
    | succ n ih =>
      specialize ih (by omega)
      rw [columnSum,columnSum]
      by_cases ha : n = a
      · subst n
        have e : b < a + 1 ↔ b < a := by omega
        simp only [← show bit x a = step x.val a from rfl, ← show bit y a = step y.val a from rfl,
          s.xa,s.ya,Int.mul_one,Int.mul_zero,e] at *
        simp only [Nat.lt_succ_self,Nat.lt_irrefl,if_true,if_false] at ih ⊢
        omega
      by_cases hb : n = b
      · subst n
        have e : a < b + 1 ↔ a < b := by omega
        simp only [← show bit x b = step x.val b from rfl, ← show bit y b = step y.val b from rfl,
          s.xb,s.yb,Int.mul_one,Int.mul_zero,e] at *
        simp only [Nat.lt_succ_self,Nat.lt_irrefl,if_true,if_false] at ih ⊢
        omega
      have t1 : a < n+1 ↔ a < n := by omega
      have t2 : b < n+1 ↔ b < n := by omega
      have e : step x.val n = step y.val n := s.same n hn ha hb
      simp only [e,t1,t2]
      omega
  have v := h R.n (Nat.le_refl _)
  rw [if_pos s.an,if_pos s.bn] at v
  unfold dist
  omega


theorem improve (x y : Basis R) (high : ∃ t, y.val t < x.val t) :
    ∃ z, Adj x z ∧ dist z y = dist x y - 1 := by
  let fixed := fun t => bit x t = bit y t
  let P := fun z => Allowed R z ∧ ∀ t, fixed t → step z t = bit x t
  have F : Family R.n R.k P fixed := by
    refine ⟨fun h => h.1.1,fun h g t ht => (h.2 t ht).trans (g.2 t ht).symm,?_⟩
    intro u v z hu hv hz h e
    exact ⟨(allowed_family R).close hu.1 hv.1 hz h (fun _ a => False.elim a),
      fun t ht => (e t ht).trans (hu.2 t ht)⟩
  have px : P x.val := ⟨x.property,fun _ _ => rfl⟩
  have py : P y.val := ⟨y.property,fun _ ht => Eq.symm ht⟩
  have ne : x.val ≠ fun t => min (x.val t) (y.val t) := by
    obtain ⟨t,ht⟩ := high
    intro h
    have a := congrFun h t
    omega
  obtain ⟨a,b,m,bn,hz,_⟩ := descent F px (meet_mem F px py)
    (fun t => by omega) ne
  let z : Basis R := ⟨shift x.val a b,hz.1⟩
  have ab := m.lt
  have s : Swap x z a b := by
    refine ⟨by omega,bn,m.one,?_,m.zero,?_,?_⟩
    · change step (shift x.val a b) a = 0
      rw [step_shift _ ab,m.one]
      simp [Nat.ne_of_lt ab]
    · change step (shift x.val a b) b = 1
      rw [step_shift _ ab,m.zero]
      simp [Ne.symm (Nat.ne_of_lt ab)]
    · intro t _ ha hb
      change step x.val t = step (shift x.val a b) t
      rw [step_shift _ ab]
      simp [ha,hb]
  have ha : bit x a ≠ bit y a := m.left
  have hb : bit x b ≠ bit y b := m.right
  have da := s.diff y
  have ba : 0 ≤ bit y a ∧ bit y a ≤ 1 := y.property.1.bit a
  have bb : 0 ≤ bit y b ∧ bit y b ≤ 1 := y.property.1.bit b
  have := s.xa
  have := s.xb
  exact ⟨z,s.adj,by omega⟩

theorem dist_step {x y : Basis R} (h : Adj x y) (z : Basis R) :
    dist x z ≤ dist y z + 1 := by
  obtain ⟨a,b,s⟩ := adj_swap h
  have ha : 0 ≤ bit z a ∧ bit z a ≤ 1 := z.property.1.bit a
  have hb : 0 ≤ bit z b ∧ bit z b ≤ 1 := z.property.1.bit b
  have := s.diff z
  omega

def GraphIso.rev (e : GraphIso R Q) : GraphIso Q R where
  toBij := e.toBij.rev
  edges i j := by
    have h := (e.edges (e.b i) (e.b j)).symm
    rwa [e.right,e.right] at h

theorem dist_bound (e : GraphIso R Q) (x y : Basis R) :
    dist (e.f x) (e.f y) ≤ dist x y := by
  by_cases eq : x = y
  · subst y
    rw [dist_self,dist_self]
    omega
  by_cases high : ∃ t, y.val t < x.val t
  · obtain ⟨z,hz,drop⟩ := improve x y high
    have h := dist_bound e z y
    have := dist_step ((e.edges _ _).1 hz) (e.f y)
    omega
  have low : ∃ t, x.val t < y.val t := by
    apply Classical.byContradiction
    intro none
    apply eq
    apply Subtype.ext
    funext t
    have a : ¬ y.val t < x.val t := fun h => high ⟨t,h⟩
    have b : ¬ x.val t < y.val t := fun h => none ⟨t,h⟩
    omega
  obtain ⟨z,hz,drop⟩ := improve y x low
  have h := dist_bound e z x
  have := dist_step ((e.edges _ _).1 hz) (e.f x)
  rw [dist_symm x y,dist_symm (e.f x) (e.f y)]
  omega
termination_by (dist x y).toNat
decreasing_by
  · have := dist_nonneg z y
    omega
  · have := dist_nonneg z x
    rw [dist_symm x y]
    omega

theorem isometry (e : GraphIso R Q) (x y : Basis R) :
    dist (e.f x) (e.f y) = dist x y := by
  have h := dist_bound e.rev (e.f x) (e.f y)
  simp only [GraphIso.rev,Bij.rev,e.left] at h
  have := dist_bound e x y
  omega

theorem transport_diff (e : GraphIso R Q) (s : Swap x y a b) {c d}
    (t : Swap (e.f x) (e.f y) c d) (z : Basis R) :
    bit z a - bit z b = bit (e.f z) c - bit (e.f z) d := by
  rw [← s.diff,← t.diff,isometry,isometry]

end Richardson
#print axioms Richardson.isometry
#print axioms Richardson.transport_diff
