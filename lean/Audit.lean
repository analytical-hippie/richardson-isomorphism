import ComplexConjecture

/-! A consumer of the theorem. We expand the statement down to chart
maps, components, and order relations, and check a positive-dimensional model. -/
noncomputable section
namespace Richardson.Audit
open Rows
attribute [local instance] ofMathlib

theorem expanded {R Q : Corridor} (v : Valid R) (w : Valid Q)
    (f : Bij (Locus R ℂ) (Locus Q ℂ))
    (forward : ChartRegular (onCharts v w f).f)
    (backward : ChartRegular (onCharts v w f).b) :
    ∃ c : Bij (Component (full R)) (Component (full Q)), ∀ u,
      ∃ b : Bij (Member u) (Member (c.f u)),
        (∀ x y, LeBox x.val y.val ↔ LeBox (b.f x).val (b.f y).val) ∨
        (∀ x y, LeBox x.val y.val ↔ LeBox (b.f y).val (b.f x).val) :=
  complex_converse v w ⟨f,forward,backward⟩

def oneBox : Corridor :=
  ⟨2,1,fun t => if t < 2 then 0 else 1,fun t => if t = 0 then 0 else 1⟩

theorem valid : Valid oneBox := by
  constructor
  · constructor
    · rfl
    · intro t h; simp only [oneBox] at *; split <;> omega
    · intro t; simp only [step,oneBox]; split <;> split <;> omega
  · constructor
    · rfl
    · intro t h; simp only [oneBox] at *; split <;> omega
    · intro t; simp only [step,oneBox]; split <;> split <;> omega
  · intro t; simp only [oneBox]; split <;> split <;> omega

def first : Basis oneBox := ⟨oneBox.hi,valid.upper,fun t => ⟨valid.le t,le_rfl⟩⟩
def last : Basis oneBox := ⟨oneBox.lo,valid.lower,fun t => ⟨le_rfl,valid.le t⟩⟩

theorem exchange : Swap first last 0 1 := by
  refine ⟨by decide,by decide,rfl,rfl,rfl,rfl,?_⟩
  intro t ht h0 h1
  change t < 2 at ht
  omega

/-- An affine line injects into the rank locus, and its box poset is nonempty. -/
theorem nonvacuous :
    (∃ f : ℂ → Locus oneBox ℂ, Function.Injective f) ∧ Nonempty (Box (full oneBox)) := by
  refine ⟨⟨fun s => (atlas ℂ valid).b (curve (link ℂ exchange) first s),?_⟩,
    ⟨⟨⟨1,0⟩,by unfold Inside; simp [full,oneBox]⟩⟩⟩
  intro s t eq
  have e := congrArg (fun z => normalized ((atlas ℂ valid).f z) first 0 1) eq
  simpa only [(atlas ℂ valid).right,link_param exchange] using e

theorem identity_available (v : Valid R) : LocusIsomorphic ℂ v v :=
  (locus_iff v v).mpr (iso_iff.mpr ⟨Iso.identity R ℂ⟩)

end Richardson.Audit
#print axioms Richardson.Audit.expanded
#print axioms Richardson.Audit.nonvacuous
#print axioms Richardson.Audit.identity_available
