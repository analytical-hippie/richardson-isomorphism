import Reduction

/-!
Classical point model. A row space is a subspace of K^n, padded
by zeros. A pivot set is defined by bijectivity of restriction.
All pivot sets must be allowed by the two path bounds.
-/
namespace Richardson.Rows

class Inverse (K : Type) where
  inv : K → K
postfix:max "⁻¹" => Inverse.inv
class HasOne (K : Type) where
  one : K
instance {K} [HasOne K] : OfNat K 1 := ⟨HasOne.one⟩
class Field (K : Type) extends OfNat K 0, HasOne K, Add K, Mul K, Neg K, Inverse K where
  one_ne : (1 : K) ≠ 0
  add_zero : ∀ a : K, a + 0 = a
  plus : ∀ a b : K, a + b = b + a
  plus_assoc : ∀ a b c : K, (a + b) + c = a + (b + c)
  neg_add : ∀ a : K, -a + a = 0
  one_mul : ∀ a : K, 1 * a = a
  times : ∀ a b : K, a * b = b * a
  assoc : ∀ a b c : K, (a * b) * c = a * (b * c)
  distribute : ∀ a b c : K, a * (b + c) = a * b + a * c
  inv_mul : ∀ a : K, a ≠ 0 → a⁻¹ * a = 1
  infinite : ∀ l : List K, ∃ a, a ∉ l

variable {K : Type} [Field K] {R : Corridor}
open Field

@[simp] theorem zero_add (a : K) : 0 + a = a := by rw [plus,add_zero]
@[simp] theorem mul_one (a : K) : a * 1 = a := by rw [times,one_mul]
@[simp] theorem add_neg (a : K) : a + -a = 0 := by rw [plus,neg_add]
attribute [local simp] Field.add_zero Field.one_mul Field.neg_add

theorem cancel_add {a b c : K} (e : a + b = a + c) : b = c := by
  have h := congrArg (fun z => -a + z) e
  simpa [← plus_assoc] using h

@[simp] theorem mul_zero (a : K) : a * 0 = 0 := by
  apply cancel_add (a := a * 0)
  rw [← distribute,add_zero,add_zero]
@[simp] theorem zero_mul (a : K) : 0 * a = 0 := by rw [times,mul_zero]

theorem cancel_mul {a b c : K} (ha : a ≠ 0) (e : a * b = a * c) : b = c := by
  have h := congrArg (fun z => a⁻¹ * z) e
  simpa [← assoc,inv_mul _ ha] using h

theorem nz {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a*b ≠ 0 :=
  fun e => hb (cancel_mul ha (by rw [e,mul_zero]))

theorem inv_nz {a : K} (ha : a ≠ 0) : a⁻¹ ≠ 0 := by
  intro e
  have h := inv_mul a ha
  rw [e,zero_mul] at h
  exact one_ne h.symm

@[simp] theorem undo {a : K} (h : a ≠ 0) (b : K) : a⁻¹ * (a*b) = b := by
  rw [← assoc,inv_mul _ h,one_mul]
theorem redo {a : K} (h : a ≠ 0) (b : K) : a * (a⁻¹*b) = b := by
  rw [← assoc,times a,inv_mul _ h,one_mul]

abbrev Vec (K : Type) := Nat → K
abbrev Space (K : Type) := Vec K → Prop
abbrev Mask := Nat → Prop
def piv (i : Basis R) (a : Nat) := bit i a = 1
def unit (K : Type) [Field K] (a : Nat) : Vec K := fun t => if t = a then 1 else 0

theorem within {i : Basis R} {a} (h : piv i a) : a < R.n := by
  by_cases e : R.n ≤ a
  · unfold piv bit step at h
    rw [i.property.1.finish _ e,i.property.1.finish _ (by omega)] at h
    omega
  omega

theorem piv_inj {i j : Basis R} (h : ∀ t, piv i t → piv j t) : i = j := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨t,_,a,b⟩ := differs ne
  have u : step j.val t = 1 := h t a
  omega

structure Linear (U : Space K) : Prop where
  zero : U (fun _ => 0)
  combine : ∀ {u v}, U u → U v → ∀ c : K, U (fun t => u t + c * v t)

theorem Linear.scale {U : Space K} (h : Linear U) {u} (hu : U u) (c : K) :
    U (fun t => c * u t) := by simpa using h.combine h.zero hu c

structure Frame (U : Space K) (S : Mask) : Prop where
  inj : ∀ {u v}, U u → U v → (∀ t, S t → u t = v t) → u = v
  onto : ∀ z : Vec K, ∃ u, U u ∧ ∀ t, S t → u t = z t

structure Plane (R : Corridor) (K : Type) [Field K] where
  row : Space K
  linear : Linear row
  padded : ∀ u, row u → ∀ t, R.n ≤ t → u t = 0
  chart : ∃ i : Basis R, Frame row (piv i)
  interval : ∀ S, Frame row S → ∃ i : Basis R, S = piv i

def Active (x : Plane R K) (i : Basis R) := Frame x.row (piv i)

theorem ext {x y : Plane R K} (h : ∀ u, x.row u ↔ y.row u) : x = y := by
  have eq : x.row = y.row := funext fun u => propext (h u)
  cases x; cases y
  simp only at eq
  subst_vars
  rfl

theorem forced {U : Space K} (lin : Linear U) {S : Mask} (h : Frame U S)
    {a} (ha : U (unit K a)) : S a := by
  apply Classical.byContradiction
  intro ne
  have e := h.inj ha lin.zero (fun t ht => if_neg (show t ≠ a by intro he; subst t; contradiction))
  have f := congrFun e a
  exact one_ne (by simpa [unit] using f : (1 : K) = 0)

theorem absent {U : Space K} {S : Mask} (h : Frame U S)
    {a} (ha : ∀ u, U u → u a = 0) : ¬ S a := by
  intro aS
  obtain ⟨u,hu,e⟩ := h.onto (fun _ => 1)
  exact one_ne ((e a aS).symm.trans (ha u hu))

def pure (i : Basis R) : Space K := fun u => ∀ t, ¬ piv i t → u t = 0

theorem pure_linear (i : Basis R) : Linear (pure i : Space K) := by
  refine ⟨fun _ _ => rfl,?_⟩
  intro u v hu hv c t h
  simp [hu t h,hv t h]

theorem pure_frame (i : Basis R) : Frame (pure i : Space K) (piv i) := by
  constructor
  · intro u v hu hv h
    funext t
    by_cases a : piv i t
    · exact h t a
    · exact (hu t a).trans (hv t a).symm
  · classical
    intro z
    exact ⟨fun t => if piv i t then z t else 0,fun _ h => if_neg h,fun _ h => if_pos h⟩

def axis (K : Type) [Field K] (i : Basis R) : Plane R K where
  row := pure i
  linear := pure_linear i
  padded _ h t ht := h t (fun a => Nat.not_lt_of_le ht (within a))
  chart := ⟨i,pure_frame i⟩
  interval S h := by
    refine ⟨i,funext fun a => propext ⟨?_,?_⟩⟩
    · intro hs
      exact Classical.byContradiction fun hn => absent h (fun _ hu => hu a hn) hs
    · intro p
      exact forced (pure_linear i) h (a := a)
        (fun t ht => if_neg (by intro e; subst t; contradiction))

theorem axis_chart (i j : Basis R) : Active (axis K i) j ↔ j = i := by
  constructor
  · intro h
    apply piv_inj
    intro t ht
    exact Classical.byContradiction fun hn => absent h (fun _ hu => hu t hn) ht
  · rintro rfl
    exact pure_frame _

theorem eq_axis {x : Plane R K} {i} (h : Active x i)
    (zero : ∀ u, x.row u → ∀ t, ¬ piv i t → u t = 0) : x = axis K i := by
  apply ext
  intro u
  refine ⟨zero u,?_⟩
  intro hu
  obtain ⟨v,hv,hv'⟩ := h.onto u
  have e : v = u := (pure_frame i).inj (zero v hv) hu hv'
  exact e ▸ hv

noncomputable def normalized (x : Plane R K) (i : Basis R) (a : Nat) : Vec K := by
  classical
  exact if h : Active x i then Classical.choose (h.onto (unit K a)) else fun _ => 0

theorem norm_spec {x : Plane R K} {i} (h : Active x i) (a) :
    x.row (normalized x i a) ∧ ∀ t, piv i t → normalized x i a t = unit K a t := by
  unfold normalized
  rw [dif_pos h]
  exact Classical.choose_spec (h.onto _)

end Richardson.Rows
