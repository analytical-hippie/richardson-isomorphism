import Atlas

/-!
Finite-dimensional split tori and their jointly regular actions.
The column torus here has dimension n before taking its effective
image. Its parametrization is allowed to have a kernel.
-/
namespace Richardson.Rows
open Field
variable {K : Type} [Field K] {R Q : Corridor} {n : Nat}

abbrev Torus (K : Type) [Field K] (n : Nat) := Fin n → {c : K // c ≠ 0}

def identity (K : Type) [Field K] (n : Nat) : Torus K n := fun _ => ⟨1,one_ne⟩
def product (u v : Torus K n) : Torus K n :=
  fun i => ⟨(u i).val * (v i).val,nz (u i).property (v i).property⟩
def inverse (u : Torus K n) : Torus K n :=
  fun i => ⟨(u i).val⁻¹,inv_nz (u i).property⟩

theorem unit_left (u : Torus K n) : product (identity K n) u = u :=
  funext fun _ => Subtype.ext (one_mul _)
theorem prod_comm (u v : Torus K n) : product u v = product v u :=
  funext fun _ => Subtype.ext (times _ _)
theorem prod_assoc (u v w : Torus K n) : product (product u v) w = product u (product v w) :=
  funext fun _ => Subtype.ext (assoc _ _ _)
theorem prod_inv (u : Torus K n) : product (inverse u) u = identity K n :=
  funext fun i => Subtype.ext (inv_mul _ (u i).property)

def pad (u : Torus K n) : Scale K where
  val i := if h : i < n then (u ⟨i,h⟩).val else 1
  good i := by split; exact (u _).property; exact one_ne

def truncate (n : Nat) (s : Scale K) : Torus K n := fun i => ⟨s.val i.val,s.good _⟩

theorem ext_scale {s r : Scale K} (h : ∀ i, s.val i = r.val i) : s = r := by
  have e := funext h
  cases s; cases r
  simp only at e
  subst_vars; rfl

theorem pad_id (K : Type) [Field K] (n) : pad (identity K n) = Scale.unity K := by
  apply ext_scale
  intro i
  simp [identity,pad,Scale.unity]

theorem pad_prod (u v : Torus K n) : pad (product u v) = (pad u).both (pad v) := by
  apply ext_scale
  intro i
  by_cases e : i < n <;> simp [product,pad,Scale.both,e]

theorem finite_columns (s : Scale K) (x : Plane R K) :
    act (pad (truncate R.n s)) x = act s x := by
  have a (u) (hu : x.row u) : mult (pad (truncate R.n s)) u = mult s u := by
    funext i
    by_cases hi : i < R.n
    · simp [mult,pad,truncate,hi]
    · simp [mult,x.padded u hu i (by omega)]
  apply ext
  intro u
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨v,hv,(a v hv).symm⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨v,hv,a v hv⟩

/-- A jointly regular action of a split torus on the fixed variety. -/
structure Action (R : Corridor) (K : Type) [Field K] where
  dim : Nat
  run : Torus K dim → Plane R K → Plane R K
  unit : ∀ x, run (identity K dim) x = x
  comp : ∀ u v x, run (product u v) x = run u (run v x)
  joint : ∀ {A : Type} {S : Seeds A K} {x : A → Plane R K} {u : A → Torus K dim},
    Plot S x → (∀ a i, Local S a (fun b => (u b i).val)) →
    Plot S (fun a => run (u a) (x a))

def columns (R : Corridor) (K : Type) [Field K] : Action R K where
  dim := R.n
  run u x := act (pad u) x
  unit x := by rw [pad_id,act_id]
  comp u v x := by rw [pad_prod,act_comp]
  joint := by
    intro A S x u hx h
    apply plot_act hx (s := fun a => pad (u a))
    intro a i
    by_cases hi : i < R.n
    · simpa only [pad,dif_pos hi] using h a ⟨i,hi⟩
    · simp only [pad,dif_neg hi]
      exact Local.const _

def Action.transport (d : Action R K) (e : Iso R Q K) : Action Q K where
  dim := d.dim
  run u x := e.f (d.run u (e.b x))
  unit x := by rw [d.unit,e.right]
  comp u v x := by rw [e.left,d.comp]
  joint := by
    intro A S x u hx h
    exact e.reg (d.joint (u := u) (e.back hx) h)

theorem Action.comm (d : Action R K) (u v) (x) :
    d.run u (d.run v x) = d.run v (d.run u x) := by
  rw [← d.comp,← d.comp,prod_comm]

def Action.automorphism (d : Action R K) (u : Torus K d.dim) : Iso R R K where
  f := d.run u
  b := d.run (inverse u)
  left x := by rw [← d.comp,prod_inv,d.unit]
  right x := by rw [← d.comp,prod_comm,prod_inv,d.unit]
  reg := fun hx => d.joint (u := fun _ => u) hx (fun _ _ => Local.const _)
  back := fun hx => d.joint (u := fun _ => inverse u) hx (fun _ _ => Local.const _)

/-- Containment is a statement about the images as transformations. -/
def Inside (d e : Action R K) := ∀ u, ∃ v, ∀ x, d.run u x = e.run v x
def Maximal (d : Action R K) := ∀ e, Inside d e → Inside e d
def Conjugate (d e : Action R K) :=
  ∃ g : Iso R R K, Inside (d.transport g) e ∧ Inside e (d.transport g)

def Centralizes (d e : Action R K) :=
  ∀ u v x, d.run u (e.run v x) = e.run v (d.run u x)

theorem included_commute {d e a : Action R K} (h : Inside d a) (k : Inside e a) :
    Centralizes d e := by
  intro u v x
  obtain ⟨i,hi⟩ := h u
  obtain ⟨j,hj⟩ := k v
  rw [hi,hj,hj,hi,a.comm]

theorem Inside.transport {d e : Action R K} (h : Inside d e) (g : Iso R Q K) :
    Inside (d.transport g) (e.transport g) := by
  intro u
  obtain ⟨v,hv⟩ := h u
  exact ⟨v,fun x => congrArg g.f (hv (g.b x))⟩

theorem Inside.trans {a b c : Action R K} (h : Inside a b) (k : Inside b c) :
    Inside a c := by
  intro u
  obtain ⟨v,hv⟩ := h u
  obtain ⟨w,hw⟩ := k v
  exact ⟨w,fun x => (hv x).trans (hw x)⟩

end Richardson.Rows
#print axioms Richardson.Rows.columns
#print axioms Richardson.Rows.Action.transport
