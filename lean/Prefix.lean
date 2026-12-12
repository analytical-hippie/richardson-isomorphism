import WordProjection
namespace Richardson
namespace Bounds

def sum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => sum f n + f n

theorem sum_eq {f g : Nat → Int} {n} (e : ∀ i, i < n → f i = g i) :
    sum f n = sum g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum,sum,ih (fun i h => e i (by omega)),e n (by omega)]

theorem sum_add (f g : Nat → Int) (n) : sum (fun i => f i + g i) n = sum f n + sum g n := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum,sum,sum,ih]; omega

theorem telescope (x : Path) (n) : sum (step x) n = x n - x 0 := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum,ih]; unfold step; omega

theorem interchange (f : Nat → Nat → Int) (n m) :
    sum (fun i => sum (f i) m) n = sum (fun j => sum (fun i => f i j) n) m := by
  induction n with
  | zero =>
    simp only [sum]
    induction m with
    | zero => rfl
    | succ m ih => simp only [sum]; omega
  | succ n ih =>
    rw [sum,ih]
    simp only [sum]
    rw [sum_add]

theorem single (a : Nat) (v : Int) (n) :
    sum (fun i => if i = a then v else 0) n = if a < n then v else 0 := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum,ih]; split <;> split <;> split <;> omega

variable {D E : Band} {n m : Nat}

def ext (b : Bij (Fin n) (Fin m)) (i : Nat) := if h : i < n then (b.f ⟨i,h⟩).val else m

theorem ext_lt (b : Bij (Fin n) (Fin m)) {i} (hi : i < n) : ext b i < m := by
  unfold ext
  rw [dif_pos hi]
  exact (b.f _).isLt

theorem ext_inv (b : Bij (Fin n) (Fin m)) {i} (hi : i < n) : ext b.rev (ext b i) = i := by
  unfold ext
  rw [dif_pos hi,dif_pos (b.f _).isLt]
  simp only [Bij.rev,Fin.eta,b.left]

theorem perm_sum (b : Bij (Fin n) (Fin m)) (f : Nat → Int) :
    sum (fun i => f (ext b i)) n = sum f m := by
  let g := fun i j => if j = ext b i then f j else (0:Int)
  have row (i) (hi : i < n) : f (ext b i) = sum (g i) m := by
    have eq : g i = fun j => if j = ext b i then f (ext b i) else 0 := by
      funext j; unfold g; split <;> simp_all
    rw [eq,single,if_pos (ext_lt b hi)]
  rw [sum_eq row,interchange]
  apply sum_eq
  intro j hj
  have eq : sum (fun i => g i j) n =
      sum (fun i => if i = ext b.rev j then f j else 0) n := by
    apply sum_eq
    intro i hi
    have iff : j = ext b i ↔ i = ext b.rev j := by
      constructor
      · intro h; rw [h,ext_inv b hi]
      · intro h; rw [h]; exact (ext_inv b.rev hj).symm
    simp only [g,iff]
  rw [eq,single,if_pos (ext_lt b.rev hj)]

theorem count (n : Nat) : sum (fun _ => 1) n = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum,ih]; omega

theorem length_eq (b : Bij (Fin n) (Fin m)) : n = m := by
  have h := perm_sum b (fun _ => 1)
  rw [count,count] at h
  omega

structure Good (D : Band) : Prop where
  size : 1 < D.n
  l0 : D.lo 0 = 0
  h0 : D.hi 0 = 0
  stop : D.lo D.n = D.hi D.n
  low : ∀ i, i < D.n → 0 ≤ step D.lo i ∧ step D.lo i ≤ 1
  high : ∀ i, i < D.n → 0 ≤ step D.hi i ∧ step D.hi i ≤ 1
  gap : ∀ i, 0 < i → i < D.n → D.lo i < D.hi i

theorem good_piece {R} (v : Valid R) (p : Piece R) : Good p.band := by
  refine ⟨p.size,by simp [Piece.band],by simp [Piece.band],?_,
    fun i _ => (bounds_step v p i).1,fun i _ => (bounds_step v p i).2,fun i => local_gap p⟩
  simp only [Piece.band,p.start,p.stop]

theorem Good.dual (h : Good D) : Good D.dual := by
  refine ⟨h.size,by simp [Band.dual,h.h0],by simp [Band.dual,h.l0],
    by simp [Band.dual,h.stop],?_,?_,?_⟩
  · intro i hi
    have a := h.high i hi
    simp only [Band.dual,step] at *
    omega
  · intro i hi
    have a := h.low i hi
    simp only [Band.dual,step] at *
    omega
  · intro i hi hn
    have := h.gap i hi hn
    simp only [Band.dual]
    omega

theorem Good.le (h : Good D) (t) (ht : t ≤ D.n) : D.lo t ≤ D.hi t := by
  by_cases e : t = 0
  · rw [e,h.l0,h.h0]; omega
  by_cases f : t = D.n
  · rw [f,h.stop]; omega
  exact Int.le_of_lt (h.gap t (by omega) (by omega))

structure Trace (D : Band) (x : Path) : Prop where
  start : x 0 = 0
  bit : ∀ i, i < D.n → 0 ≤ step x i ∧ step x i ≤ 1
  bound : ∀ i, i ≤ D.n → D.lo i ≤ x i ∧ x i ≤ D.hi i

theorem Good.top (g : Good D) : Trace D D.hi :=
  ⟨g.h0,g.high,fun _ h => ⟨g.le _ h,Int.le_refl _⟩⟩
theorem Good.bot (g : Good D) : Trace D D.lo :=
  ⟨g.l0,g.low,fun _ h => ⟨Int.le_refl _,g.le _ h⟩⟩

structure Rename (D E : Band) extends Bij (Fin D.n) (Fin E.n) where
  ok : ∀ w, Fits D w ↔ Fits E (fun j => w (b j))

def Rename.inv (r : Rename D E) : Rename E D where
  toBij := r.toBij.rev
  ok w := by
    have a := (r.ok (fun i => w (r.f i))).symm
    simpa only [Bij.rev,r.right] using a

def Rename.dual (r : Rename D E) : Rename D.dual E.dual where
  toBij := r.toBij
  ok w := by
    have a := r.ok (fun i => 1-w i)
    have l := fits_dual D (fun i => 1-w i)
    have u := fits_dual E (fun j => 1-w (r.b j))
    simp only [show ∀ z : Int, 1-(1-z) = z by intro z; omega] at l u
    exact l.trans (a.trans u.symm)

def perm (r : Rename D E) := ext r.toBij

theorem maps (r : Rename D E) {x} (h : Trace D x) :
    ∃ y, Trace E y ∧ ∀ i, i < D.n → step y (perm r i) = step x i := by
  have f : Fits D (fun i => step x i.val) :=
    ⟨x,h.start,fun i => ⟨rfl,h.bit _ i.isLt⟩,h.bound⟩
  obtain ⟨y,h0,b,c⟩ := (r.ok _).1 f
  refine ⟨y,⟨h0,fun i hi => ?_,c⟩,?_⟩
  · have e := b ⟨i,hi⟩
    simpa only [e.1] using (show 0 ≤ step y (⟨i,hi⟩ : Fin E.n).val ∧
      step y (⟨i,hi⟩ : Fin E.n).val ≤ 1 by rw [e.1]; exact e.2)
  · intro i hi
    have e := (b (r.f ⟨i,hi⟩)).1
    simp only [r.left] at e
    simp only [perm,ext,dif_pos hi]
    exact e

def Corner (D : Band) (t : Nat) :=
  0 < t ∧ t < D.n ∧ step D.hi (t-1) = 0 ∧ step D.hi t = 1

end Bounds
end Richardson
