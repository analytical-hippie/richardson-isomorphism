import Classical

/-! Regularity for arbitrary families on a torus times a Richardson locus.
The equivalence does not assume that the family is an action. -/
namespace Richardson.Rows
variable {K : Type} [Field K] {R Q : Corridor} {n : Nat}

def JointRegular (F : Torus K n → Plane R K → Plane Q K) :=
  ∀ {A : Type} {S : Seeds A K} {x : A → Plane R K} {u : A → Torus K n},
    Plot S x → (∀ a i, Local S a (fun b => (u b i).val)) →
    Plot S (fun a => F (u a) (x a))

def ProductRegular (F : Torus K n → Plane R K → Plane Q K) :=
  ∀ i : Basis R, Plot (productSeeds K n i) (fun a => F a.1 a.2.val)

theorem joint_iff (F : Torus K n → Plane R K → Plane Q K) :
    JointRegular F ↔ ProductRegular F := by
  classical
  constructor
  · intro h i
    apply h (x := fun a : ProductChart K n i => a.2.val) (u := fun a => a.1)
    · intro a
      exact ⟨i,Near.all (fun b => b.2.property),
        fun j k => (Polynomial.coord (.inr ⟨j,k,rfl⟩)).localAt _⟩
    · exact fun a j => (Polynomial.coord (.inl ⟨j,rfl⟩)).localAt _
  · intro h A S x u hx hu a
    obtain ⟨i,hi,g⟩ := hx a
    let v : A → Chart K i := fun b => if e : Active (x b) i then ⟨x b,e⟩ else ⟨x a,hi.here⟩
    let w : A → ProductChart K n i := fun b => (u b,v b)
    have eq (b) (hb : Active (x b) i) : (v b).val = x b := by simp [v,hb]
    have pull : PullAt S (productSeeds K n i) a w := by
      rintro p (⟨j,rfl⟩ | ⟨j,k,rfl⟩)
      · exact hu a j
      · exact (g j k).congr (hi.mono fun b hb => by simp only [w,eq b hb])
    obtain ⟨j,hj,e⟩ := h i (w a)
    refine ⟨j,(hi.meet (pull.near hj)).mono ?_,?_⟩
    · intro b hb
      simpa only [w,eq b hb.1] using hb.2
    · intro l m
      exact (pull.rat (e l m)).congr (hi.mono fun b hb => by simp only [w,eq b hb])

/-- A chartwise regular group action gives exactly the action interface
used by TorusPosition. No additional plot condition has to be provided. -/
def actionOfCharts (F : Torus K n → Plane R K → Plane R K)
    (unit : ∀ x, F (identity K n) x = x)
    (comp : ∀ u v x, F (product u v) x = F u (F v x))
    (reg : ProductRegular F) : Action R K where
  dim := n
  run := F
  unit := unit
  comp := comp
  joint := (joint_iff F).mpr reg

theorem action_charts (d : Action R K) : ProductRegular d.run :=
  (joint_iff _).mp d.joint

end Richardson.Rows
#print axioms Richardson.Rows.joint_iff
#print axioms Richardson.Rows.actionOfCharts

namespace Richardson.Rows
variable {K : Type} [Field K] {R : Corridor}

/-- The dimension here is that of the image. The parameter dimension
in Action can be made arbitrarily large by adding a trivial factor. -/
structure ImageDimension (R : Corridor) (K : Type) [Field K] where
  dim : Action R K → Nat
  bound : Nat
  bounded : ∀ d, dim d ≤ bound
  strict : ∀ d e, Inside d e → ¬ Inside e d → dim d < dim e

theorem ImageDimension.extend (D : ImageDimension R K) (d : Action R K) :
    ∃ a, Inside d a ∧ Maximal a := by
  classical
  by_cases h : Maximal d
  · exact ⟨d,fun u => ⟨u,fun _ => rfl⟩,h⟩
  · unfold Maximal at h
    obtain ⟨e,he⟩ := Classical.not_forall.mp h
    have de : Inside d e := Classical.byContradiction fun k => he fun w => (k w).elim
    have ed : ¬ Inside e d := fun k => he fun _ => k
    have up := D.strict d e de ed
    have cap := D.bounded e
    obtain ⟨a,ea,ma⟩ := D.extend e
    exact ⟨a,de.trans ea,ma⟩
termination_by D.bound - D.dim d
decreasing_by omega

theorem flag_reduction_dimension
    (dim : ∀ R, Valid R → ImageDimension R K)
    (conj : ∀ R, Valid R → ∀ a b : Action R K, Maximal a → Maximal b → Conjugate a b) :
    FlagConjecture15 K :=
  flag_reduction_maximal fun R v => ⟨(dim R v).extend,conj R v⟩

end Richardson.Rows
#check Richardson.Rows.flag_reduction_dimension
#print axioms Richardson.Rows.flag_reduction_dimension
