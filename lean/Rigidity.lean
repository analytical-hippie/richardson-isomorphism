import Separation

namespace Richardson.Bounds
variable {D E : Band} {x y : Path}

structure Binary (n : Nat) (k : Int) (x : Path) : Prop where
  start : x 0 = 0
  stop : x n = k
  bit : ∀ i, i < n → 0 ≤ step x i ∧ step x i ≤ 1

theorem Trace.binary (g : Good D) (h : Trace D x) : Binary D.n (D.hi D.n) x := by
  have a := h.bound _ (Nat.le_refl _)
  rw [g.stop] at a
  exact ⟨h.start,by omega,h.bit⟩

theorem agree (g : Good D) (hx : Trace D x) (b : Binary D.n (D.hi D.n) y)
    (h : ∀ t, Corner D t ∨ Corner D.dual t → x t = y t) : Trace D y := by
  have up := upper_test g b.start b.stop b.bit (fun t ht =>
    by rw [← h t (.inl ht)]; exact (hx.bound _ (by have := ht.2.1; omega)).2)
  let z := fun t : Nat => (t : Int)-y t
  have low : ∀ i, i ≤ D.dual.n → z i ≤ D.dual.hi i := by
    apply upper_test g.dual
    · simp [z,b.start]
    · simp [z,Band.dual,b.stop,g.stop]
    · intro i hi
      have e := b.bit i hi
      simp only [step,z] at e ⊢
      omega
    · intro t ht
      have n : t < D.n := ht.2.1
      have := (hx.bound _ (Nat.le_of_lt n)).1
      have := h t (.inr ht)
      simp only [z,Band.dual]
      omega
  refine ⟨b.start,b.bit,?_⟩
  intro i hi
  have a := low i hi
  simp only [z,Band.dual] at a
  exact ⟨by omega,up _ hi⟩

def back (r : Rename D E) (y : Path) := sum (fun i => step y (perm r i))

theorem back_bit (r : Rename D E) (y : Path) (i : Nat) :
    step (back r y) i = step y (perm r i) := by
  unfold step back
  rw [sum]
  simp only [step]
  omega

theorem size_rank (g : Good D) (h : Good E) (r : Rename D E) :
    D.n = E.n ∧ D.hi D.n = E.hi E.n := by
  obtain ⟨y,hy,e⟩ := maps r g.top
  have s := sum_eq e
  have u : sum (fun i => step y (perm r i)) D.n = sum (step y) E.n := perm_sum r.toBij _
  rw [u,telescope,telescope,hy.start,g.h0,(hy.binary h).stop] at s
  exact ⟨length_eq r.toBij,by omega⟩

theorem back_binary (g : Good D) (h : Good E) (r : Rename D E)
    (b : Binary E.n (E.hi E.n) y) : Binary D.n (D.hi D.n) (back r y) := by
  refine ⟨rfl,?_,?_⟩
  · have u : back r y D.n = sum (step y) E.n := perm_sum r.toBij _
    rw [u,telescope,b.stop,b.start,(size_rank g h r).2]
    omega
  · intro i hi
    rw [back_bit]
    exact b.bit _ (ext_lt r.toBij hi)

theorem trace_back (r : Rename D E) (s : y 0 = 0) :
    Trace D (back r y) ↔ Trace E y := by
  constructor
  · intro ht
    obtain ⟨z,hz,e⟩ := maps r ht
    have eq (i) (hi : i < E.n) : step z i = step y i := by
      have a := e (perm r.inv i) (ext_lt r.toBij.rev hi)
      have b : perm r (perm r.inv i) = i := ext_inv r.toBij.rev hi
      rwa [back_bit,b] at a
    refine ⟨s,fun i hi => by rw [← eq _ hi]; exact hz.bit i hi,?_⟩
    intro i hi
    have a := sum_eq (n := i) (f := step z) (g := step y) (fun j hj => eq j (by omega))
    rw [telescope,telescope,s,hz.start] at a
    rw [show y i = z i by omega]
    exact hz.bound _ hi
  · intro ht
    obtain ⟨z,hz,e⟩ := maps r.inv ht
    have eq (i) (hi : i < D.n) : step z i = step y (perm r i) := by
      have a := e (perm r i) (ext_lt r.toBij hi)
      have b : perm r.inv (perm r i) = i := ext_inv r.toBij hi
      rwa [b] at a
    refine ⟨rfl,fun i hi => by rw [back_bit,← eq _ hi]; exact hz.bit i hi,?_⟩
    intro i hi
    have a := sum_eq (n := i) (f := step z) (g := fun j => step y (perm r j))
      (fun j hj => eq j (by omega))
    rw [telescope,hz.start,Int.sub_zero] at a
    change z i = back r y i at a
    rw [← a]
    exact hz.bound _ hi

def rot (n : Nat) (k : Int) (x : Path) : Path := fun t => k - x (n-t)

theorem rot_binary {n k} (b : Binary n k x) : Binary n k (rot n k x) := by
  refine ⟨by simp [rot,b.stop],by simp [rot,b.start],?_⟩
  intro i hi
  have e := b.bit (n-(i+1)) (by omega)
  simp only [step,rot,show n-(i+1)+1 = n-i by omega] at e ⊢
  omega

theorem sync (g : Good D) (h : Good E) (r : Rename D E)
    (b : Binary E.n (E.hi E.n) y) (c : Binary D.n (D.hi D.n) x)
    (a : ∀ t, Corner D t ∨ Corner D.dual t → back r y t = x t) :
    Trace E y ↔ Trace D x := by
  rw [← trace_back r b.start]
  exact ⟨fun u => agree g u c a,
    fun u => agree g u (back_binary g h r b) (fun i hi => (a i hi).symm)⟩

theorem sync_corners (g : Good D) (r : Rename D E)
    (s : y 0 = 0) (t) (ht : Corner D t ∨ Corner D.dual t) :
    (Direct r ∧ back r y t = y t) ∨
    (¬ Direct r ∧ back r y t = y E.n - y (E.n-t)) := by
  have u : (Direct r ∧ back r y t = sum (step y) t) ∨
      (¬ Direct r ∧ back r y t = sum (step y) E.n - sum (step y) (E.n-t)) := by
    rcases ht with f|f
    · exact cut_sum g r f (step y)
    · exact cut_sum g.dual r.dual f (step y)
  simpa only [telescope,s,Int.sub_zero] using u

theorem rigidity (g : Good D) (h : Good E) (rel : Relabel D E) :
    SameBounds D E ∨ TurnBounds D E := by
  obtain ⟨b,f⟩ := rel
  let r : Rename D E := ⟨b,f⟩
  obtain ⟨n,k⟩ := size_rank g h r
  by_cases d : Direct r
  · have tr (z) (bz : Binary E.n (E.hi E.n) z) : Trace E z ↔ Trace D z := by
      apply sync g h r bz (by rw [k,n]; exact bz)
      intro i hi
      exact ((sync_corners g r bz.start i hi).resolve_right (fun a => a.1 d)).2
    have l1 := (tr _ (h.bot.binary h)).1 h.bot
    have u1 := (tr _ (h.top.binary h)).1 h.top
    have l2 := (tr D.lo (by rw [← k,← n]; exact g.bot.binary g)).2 g.bot
    have u2 := (tr D.hi (by rw [← k,← n]; exact g.top.binary g)).2 g.top
    refine .inl ⟨n,?_⟩
    intro t ht
    have := l1.bound t ht
    have := u1.bound t ht
    have := l2.bound t (by omega)
    have := u2.bound t (by omega)
    omega
  · have tr (z) (bz : Binary E.n (E.hi E.n) z) :
        Trace E z ↔ Trace D (rot E.n (E.hi E.n) z) := by
      apply sync g h r bz (by rw [k,n]; exact rot_binary bz)
      intro i hi
      have a := ((sync_corners g r bz.start i hi).resolve_left (fun a => d a.1)).2
      rw [bz.stop] at a
      exact a
    have rev (z) (hz : Trace D z) : Trace E (rot E.n (E.hi E.n) z) := by
      have bz : Binary E.n (E.hi E.n) z := by rw [← k,← n]; exact hz.binary g
      apply (tr _ (rot_binary bz)).2
      apply agree g hz
      · rw [k,n]; exact rot_binary (rot_binary bz)
      intro i hi
      have le : i ≤ E.n := by
        rcases hi with hi|hi
        · have := hi.2.1; omega
        · have u : i < D.n := hi.2.1; omega
      simp only [rot,Nat.sub_sub_self le]
      omega
    have l1 := (tr _ (h.bot.binary h)).1 h.bot
    have u1 := (tr _ (h.top.binary h)).1 h.top
    have l2 := rev _ g.bot
    have u2 := rev _ g.top
    refine .inr ⟨n,E.hi E.n,?_⟩
    intro t ht
    have ll := l1.bound t ht
    have uu := u1.bound t ht
    have a := l2.bound (E.n-t) (by omega)
    have c := u2.bound (E.n-t) (by omega)
    simp only [rot,Nat.sub_sub_self (show t ≤ E.n by omega)] at ll uu a c
    rw [n]
    omega

end Richardson.Bounds
#print axioms Richardson.Bounds.rigidity
