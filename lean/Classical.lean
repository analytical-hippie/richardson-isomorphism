import Flags

/-! The rank-locus formulation and chart tests for joint regularity. -/
namespace Richardson.Rows
variable {K : Type} [Field K] {R Q : Corridor} {n : Nat}

/-- Joint polynomial tests on a torus times an affine chart. -/
abbrev ProductChart (K : Type) [Field K] (n : Nat) (i : Basis R) := Torus K n × Chart K i

def productSeeds (K : Type) [Field K] (n : Nat) (i : Basis R) : Seeds (ProductChart K n i) K :=
  fun f => (∃ j, f = fun a => (a.1 j).val) ∨
    (∃ b c, f = fun a => normalized a.2.val i b c)

def Action.chartTest (d : Action R K) (i : Basis R) :=
  Plot (productSeeds K d.dim i) (fun a => d.run a.1 a.2.val)

theorem product_chart_regular (d : Action R K) (i : Basis R) : d.chartTest i := by
  unfold Action.chartTest
  refine d.joint (A := ProductChart K d.dim i) (S := productSeeds K d.dim i)
    (x := fun a => a.2.val) (u := fun a => a.1) ?_ ?_
  · intro a
    refine ⟨i,Near.all (fun u => u.2.property),?_⟩
    exact fun j k => (Polynomial.coord (.inr ⟨j,k,rfl⟩)).localAt _
  · intro a j
    exact (Polynomial.coord (.inl ⟨j,rfl⟩)).localAt _

def onCharts (v : Valid R) (w : Valid Q) (e : Bij (Locus R K) (Locus Q K)) :=
  ((atlas K v).rev.comp e).comp (atlas K w)

def LocusIsomorphic (K : Type) [Field K] (v : Valid R) (w : Valid Q) :=
  ∃ e : Bij (Locus R K) (Locus Q K),
    ChartRegular (onCharts v w e).f ∧ ChartRegular (onCharts v w e).b

theorem locus_iff (v : Valid R) (w : Valid Q) :
    LocusIsomorphic K v w ↔ ChartIsomorphic K R Q := by
  constructor
  · rintro ⟨e,h,k⟩
    exact ⟨onCharts v w e,h,k⟩
  · rintro ⟨e,h,k⟩
    let f := ((atlas K v).comp e).comp (atlas K w).rev
    have a : (onCharts v w f).f = e.f := by
      funext x
      simp only [onCharts,f,Bij.comp,Bij.rev,(atlas K v).right,(atlas K w).right]
    have b : (onCharts v w f).b = e.b := by
      funext x
      simp only [onCharts,f,Bij.comp,Bij.rev,(atlas K v).right,(atlas K w).right]
    exact ⟨f,by rw [a]; exact h,by rw [b]; exact k⟩

/-- Conjecture 15 stated directly on subspaces satisfying rank inequalities. -/
def FlagConjecture15 (K : Type) [Field K] :=
  ∀ {R Q : Corridor} (v : Valid R) (w : Valid Q), LocusIsomorphic K v w →
    SemiIsomorphic (full R) (full Q)

theorem formulation_iff : FlagConjecture15 K ↔ Conjecture15 K :=
  ⟨fun h _ _ v w e => h v w ((locus_iff v w).2 e),
   fun h _ _ v w e => h v w ((locus_iff v w).1 e)⟩

theorem flag_reduction (h : ∀ R, Valid R → TorusPosition R K) : FlagConjecture15 K :=
  formulation_iff.mpr (conjecture15_of_position h)

theorem flag_reduction_maximal (h : ∀ R, Valid R → MaximalTori R K) : FlagConjecture15 K :=
  formulation_iff.mpr (conjecture15_of_maximal_tori h)

/-- No algebraic group input is required for the zero-dimensional case. -/
theorem point_case (v : Valid R) (w : Valid Q) (zero : R.lo = R.hi)
    (iso : LocusIsomorphic K v w) : SemiIsomorphic (full R) (full Q) := by
  obtain ⟨e⟩ := iso_iff.mp ((locus_iff v w).mp iso)
  have unique (i j : Basis R) : i = j := by
    apply Subtype.ext
    funext t
    have a := i.property.2 t
    have b := j.property.2 t
    rw [zero] at a b
    omega
  have fixed_all (x : Plane R K) (s : Scale K) : act s x = x := by
    obtain ⟨i,h⟩ := x.chart
    have eq : x = axis K i := by
      apply eq_axis h
      intro u hu b hb
      apply Classical.byContradiction
      intro ub
      obtain ⟨a,ha,_,z,hz,nz',zb⟩ := detect x.linear x.padded h hu ub
      obtain ⟨j,p⟩ := x.interval _ (pivot x.linear h hz nz' ha zb)
      have pb : piv j b := by rw [← p]; exact .inr rfl
      rw [unique j i] at pb
      contradiction
    rw [eq,act_axis]
  apply commuting_converse v w e
  intro s t x
  rw [fixed_all,fixed_all]

end Richardson.Rows
#print Richardson.Rows.FlagConjecture15
#check Richardson.Rows.flag_reduction
#print axioms Richardson.Rows.flag_reduction
#print axioms Richardson.Rows.flag_reduction_maximal
#print axioms Richardson.Rows.product_chart_regular
#print axioms Richardson.Rows.point_case
