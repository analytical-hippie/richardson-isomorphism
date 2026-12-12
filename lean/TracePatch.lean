import TracePlane

/-! Specialization of a local morphism, retaining an explicit polynomial
guard for the domain and a numerator and denominator at each entry. -/
noncomputable section
namespace Richardson.Specialize
open Filter Richardson.Rows
attribute [local instance] ofMathlib
variable {R Q : Corridor} {i : Basis R}

abbrev Charts (i : Basis R) := ∀ p, Chart (F p) i
def cp (x : Charts i) : Chart ℂ i :=
  ⟨pt (fun p => (x p).val),(pt_active _ _).mpr (Eventually.of_forall fun p => (x p).property)⟩

structure Formula (i : Basis R) where
  run : ∀ p, Chart (F p) i → F p
  poly : ∀ p, Rows.Polynomial (chartSeeds (F p) i) (run p)

theorem descend_poly {f : Chart ℂ i → ℂ} (h : Rows.Polynomial (chartSeeds ℂ i) f) :
    ∃ g : Formula i, ∀ x : Charts i, lim (fun p => g.run p (x p)) = f (cp x) := by
  induction h with
  | const c =>
    obtain ⟨z,rfl⟩ := onto c
    exact ⟨⟨fun p _ => z p,fun _ => .const _⟩,fun _ => rfl⟩
  | coord h =>
    obtain ⟨a,b,rfl⟩ := h
    exact ⟨⟨fun _ x => normalized x.val i a b,fun _ => .coord ⟨a,b,rfl⟩⟩,
      fun x => (pt_norm (cp x).property a b).symm⟩
  | add _ _ h k =>
    obtain ⟨g,u⟩ := h
    obtain ⟨r,v⟩ := k
    refine ⟨⟨fun p x => g.run p x + r.run p x,fun p => .add (g.poly p) (r.poly p)⟩,fun x => ?_⟩
    exact (map_add lim (fun p => g.run p (x p)) (fun p => r.run p (x p))).trans
      (congrArg₂ (· + ·) (u x) (v x))
  | mul _ _ h k =>
    obtain ⟨g,u⟩ := h
    obtain ⟨r,v⟩ := k
    refine ⟨⟨fun p x => g.run p x * r.run p x,fun p => .mul (g.poly p) (r.poly p)⟩,fun x => ?_⟩
    exact (map_mul lim (fun p => g.run p (x p)) (fun p => r.run p (x p))).trans
      (congrArg₂ (· * ·) (u x) (v x))

theorem lim_zero (x : Seq) : lim x = 0 ↔ ∀ᶠ p in D, x p = 0 := by
  rw [← map_zero lim,lim_eq]; rfl

theorem lim_nonzero (x : Seq) : lim x ≠ 0 ↔ ∀ᶠ p in D, x p ≠ 0 := by
  rw [ne_eq,lim_zero]
  exact ⟨ev_not,fun h e => (h.and e).exists.elim (fun _ k => k.1 k.2)⟩

structure Patch (i : Basis R) (Q : Corridor) where
  guard : Formula i
  target : Basis Q
  num : Entries Q → Formula i
  den : Entries Q → Formula i

def Patch.good (b : Patch i Q) (p : Idx) (x : Chart (F p) i) (y : Plane Q (F p)) :=
  Active y b.target ∧ ∀ t, (b.den t).run p x ≠ 0 ∧
    dataAt y b.target t * (b.den t).run p x = (b.num t).run p x

def Patch.holds (b : Patch i Q) (p : Idx) (x : Chart (F p) i) (y : Plane Q (F p)) :=
  b.guard.run p x ≠ 0 → b.good p x y

theorem patch_exists {f : Chart ℂ i → Plane Q ℂ} (h : Plot (chartSeeds ℂ i) f)
    (a : Chart ℂ i) :
    ∃ (b : Patch i Q) (g : Chart ℂ i → ℂ), Rows.Polynomial (chartSeeds ℂ i) g ∧
      g a ≠ 0 ∧ (∀ x : Charts i, lim (fun p => b.guard.run p (x p)) = g (cp x)) ∧
      ∀ (x : Charts i) (y : Planes Q), g (cp x) ≠ 0 →
      ((∀ᶠ p in D, b.good p (x p) (y p)) ↔ pt y = f (cp x)) := by
  classical
  obtain ⟨j,op,localData⟩ := h a
  choose num den hn hd nz reg using fun t : Entries Q => localData t.1.val t.2.val
  have keep (t : Entries Q) := ((hd t).localAt a |>.open_ne (nz t)).meet (reg t)
  obtain ⟨g,hg,ng,r⟩ := op.meet (near_all keep)
  obtain ⟨G,Gg⟩ := descend_poly hg
  choose N eqN using fun t => descend_poly (hn t)
  choose B eqB using fun t => descend_poly (hd t)
  refine ⟨⟨G,j,N,B⟩,g,hg,ng,Gg,?_⟩
  intro x y ne
  obtain ⟨active,vals⟩ := r (cp x) ne
  have calcEq (hy : Active (pt y) j) (t : Entries Q) :
      (∀ᶠ p in D, dataAt (y p) j t * (B t).run p (x p) = (N t).run p (x p)) ↔
      dataAt (pt y) j t = dataAt (f (cp x)) j t := by
    let v := fun p => dataAt (y p) j t
    let d := fun p => (B t).run p (x p)
    let n := fun p => (N t).run p (x p)
    have ev : lim v = dataAt (pt y) j t := (pt_norm hy _ _).symm
    have ed : lim d = den t (cp x) := eqB t x
    have en : lim n = num t (cp x) := eqN t x
    have value : dataAt (f (cp x)) j t * den t (cp x) = num t (cp x) := (vals t).2
    change (∀ᶠ p in D, (v*d) p = n p) ↔ _
    rw [← show (lim (v*d) = lim n) ↔ _ from lim_eq (v*d) n,map_mul,ev,ed,en,← value]
    exact ⟨fun h => mul_right_cancel₀ (vals t).1 h,fun h => by rw [h]⟩
  constructor
  · intro k
    have hy := (pt_active y j).mpr (k.mono fun _ e => e.1)
    apply data_inj hy active
    funext t
    exact (calcEq hy t).mp (k.mono fun _ e => (e.2 t).2)
  · intro eq
    have hy : Active (pt y) j := by rw [eq]; exact active
    have d (t : Entries Q) : ∀ᶠ p in D, (B t).run p (x p) ≠ 0 ∧
        dataAt (y p) j t * (B t).run p (x p) = (N t).run p (x p) := by
      apply Eventually.and
      · apply (lim_nonzero _).mp
        rw [eqB]
        exact (vals t).1
      · exact (calcEq hy t).mpr (by rw [eq])
    exact ((pt_active y j).mp hy).and (eventually_all.mpr d)

end Richardson.Specialize
#print axioms Richardson.Specialize.patch_exists
