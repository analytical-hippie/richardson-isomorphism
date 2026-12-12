import ActionCharts
import FiniteAlignment

namespace Richardson.Rows
open MulAction
variable {K : Type} [Field K] {R Q : Corridor}

instance basisFinite (R : Corridor) : Finite (Basis R) := by
  classical
  let f := fun i : Basis R => fun t : Fin R.n => decide (piv i t.val)
  refine Finite.of_injective f ?_
  intro i j e
  apply piv_inj
  intro t ht
  have eq := congrFun e ⟨t,within ht⟩
  simpa [f,ht] using eq.symm

def AxisPoint (x : Plane R K) := ∃ i, x = axis K i

def Matched (e : Iso R Q K) := ∀ x, AxisPoint x ↔ AxisPoint (e.f x)

theorem Matched.rev {e : Iso R Q K} (h : Matched e) : Matched e.rev := by
  intro y
  have a := h (e.b y)
  rw [e.right] at a
  exact a.symm

theorem Matched.bij {e : Iso R Q K} (h : Matched e) :
    ∃ b : Bij (Basis R) (Basis Q), ∀ i, e.f (axis K i) = axis K (b.f i) := by
  choose f hf using fun i => (h (axis K i)).mp ⟨i,rfl⟩
  choose g hg using fun j => (h.rev (axis K j)).mp ⟨j,rfl⟩
  change ∀ j, e.b (axis K j) = axis K (g j) at hg
  refine ⟨⟨f,g,?_,?_⟩,hf⟩
  · intro i
    exact unique_axis (K := K) (by rw [← hg,← hf,e.left])
  · intro j
    exact unique_axis (K := K) (by rw [← hf,← hg,e.right])

def Iso.perm (g : Iso R R K) : Equiv.Perm (Plane R K) :=
  ⟨g.f,g.b,g.left,g.right⟩

def Iso.identity (R : Corridor) (K : Type) [Field K] : Iso R R K where
  f := id
  b := id
  left _ := rfl
  right _ := rfl
  reg h := h
  back h := h

/-- Only permutations that are restrictions of actual regular automorphisms. -/
def liftGroup (D : Set (Plane R K)) : Subgroup (Equiv.Perm D) where
  carrier := {g | ∃ a : Iso R R K, ∀ x : D, (g x).val = a.f x.val}
  one_mem' := ⟨Iso.identity R K,fun _ => rfl⟩
  mul_mem' := by
    rintro g h ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨b.thenIso a,fun x => (ha (h x)).trans (congrArg a.f (hb x))⟩
  inv_mem' := by
    rintro g ⟨a,ha⟩
    refine ⟨a.rev,fun x => ?_⟩
    have h := ha (g.symm x)
    rw [g.apply_symm_apply] at h
    exact (a.left _).symm.trans (congrArg a.b h.symm)

variable {D : Set (Plane R K)} {p : ℕ}

def restrictIso (g : Iso R R K) (h : ∀ x, x ∈ D ↔ g.f x ∈ D) : liftGroup D :=
  ⟨g.perm.subtypePerm h,g,fun _ => rfl⟩

theorem restrict_pow (g : Iso R R K) (h : ∀ x, x ∈ D ↔ g.f x ∈ D)
    (hp : ∀ x, g.f^[p] x = x) : restrictIso g h ^ p = 1 := by
  have aux (n : ℕ) (x : D) : (((restrictIso g h ^ n).val) x).val = g.f^[n] x.val := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ',Subgroup.coe_mul,Equiv.Perm.mul_apply,Function.iterate_succ_apply']
      exact congrArg g.f ih
  apply Subtype.ext
  apply Equiv.ext
  intro x
  exact Subtype.ext ((aux p x).trans (hp x.val))

theorem count_fixed {I : Type} [Finite I] (a : I → Plane R K)
    (g : Iso R R K) (h : ∀ x, x ∈ D ↔ g.f x ∈ D)
    (f : ∀ x, g.f x = x → ∃ i, x = a i) :
    Nat.card (fixedBy D (restrictIso g h)) ≤ Nat.card I := by
  classical
  have pick (x : fixedBy D (restrictIso g h)) : ∃ i, x.val.val = a i :=
    f _ (congrArg Subtype.val (show (restrictIso g h).val x.val = x.val from x.property))
  choose u hu using pick
  apply Nat.card_le_card_of_injective u
  intro x y e
  exact Subtype.ext (Subtype.ext (by rw [hu x,hu y,e]))

structure TestRotation (R : Corridor) (K : Type) [Field K] (p : ℕ) where
  iso : Iso R R K
  period : ∀ x, iso.f^[p] x = x
  fixed : ∀ x, iso.f x = x ↔ AxisPoint x

def TestRotation.pull (d : TestRotation Q K p) (e : Iso R Q K) : Iso R R K :=
  (e.thenIso d.iso).thenIso e.rev

theorem pull_fixed (d : TestRotation Q K p) (e : Iso R Q K) (x : Plane R K) :
    (d.pull e).f x = x ↔ AxisPoint (e.f x) := by
  change e.b (d.iso.f (e.f x)) = x ↔ _
  rw [← d.fixed]
  constructor
  · intro h
    have k := congrArg e.f h
    rwa [e.right] at k
  · intro h
    rw [h,e.left]

theorem pull_period (d : TestRotation Q K p) (e : Iso R Q K) (x : Plane R K) :
    (d.pull e).f^[p] x = x := by
  have aux (n : ℕ) : (d.pull e).f^[n] x = e.b (d.iso.f^[n] (e.f x)) := by
    induction n with
    | zero => exact (e.left x).symm
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
      simp only [TestRotation.pull,Iso.thenIso,Iso.rev,Bij.comp,Bij.rev,e.right]
  rw [aux,d.period,e.left]

/-- A finite invariant set suffices. No finite assumption on the field
or on the full group of automorphisms is made. -/
theorem match_axes [Fact p.Prime] (e : Iso R Q K)
    (u : TestRotation R K p) (v : TestRotation Q K p)
    (r : Nat.card (Basis R) < p) (q : Nat.card (Basis Q) < p)
    (fin : D.Finite) (left : ∀ i, axis K i ∈ D) (right : ∀ j, e.b (axis K j) ∈ D)
    (s : ∀ x, x ∈ D ↔ u.iso.f x ∈ D) (t : ∀ x, x ∈ D ↔ (v.pull e).f x ∈ D) :
    ∃ f : Iso R Q K, Matched f := by
  letI : Finite D := fin
  have a := count_fixed (axis K) u.iso s (fun x => (u.fixed x).mp)
  have b := count_fixed (fun j => e.b (axis K j)) (v.pull e) t (by
    intro x h
    obtain ⟨j,hj⟩ := (pull_fixed v e x).mp h
    exact ⟨j,(e.left x).symm.trans (congrArg e.b hj)⟩)
  obtain ⟨w,hw⟩ := Alignment.cyclic_align _ _ (restrict_pow _ s u.period)
    (restrict_pow _ t (pull_period v e)) (lt_of_le_of_lt a r) (lt_of_le_of_lt b q)
  obtain ⟨g,hg⟩ := w.property
  have good (x : D) : AxisPoint x.val ↔ AxisPoint (e.f (g.f x.val)) := by
    rw [← hg x,← u.fixed,← pull_fixed]
    exact (Subtype.ext_iff.symm.trans ((hw x).trans Subtype.ext_iff))
  refine ⟨g.thenIso e,fun x => ?_⟩
  change AxisPoint x ↔ AxisPoint (e.f (g.f x))
  constructor
  · rintro ⟨i,rfl⟩
    exact (good ⟨_,left i⟩).mp ⟨i,rfl⟩
  · rintro ⟨j,hj⟩
    have gx : g.f x ∈ D := by rw [← e.left (g.f x),hj]; exact right j
    let y := w.val.symm ⟨g.f x,gx⟩
    have eq : y.val = x := by
      have h := hg y
      rw [show w.val y = ⟨g.f x,gx⟩ from w.val.apply_symm_apply _] at h
      exact (g.left y.val).symm.trans ((congrArg g.b h.symm).trans (g.left x))
    rw [← eq]
    exact (good y).mpr ⟨j,by rw [eq,hj]⟩

end Richardson.Rows
#print axioms Richardson.Rows.match_axes
