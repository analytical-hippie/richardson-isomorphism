import TraceChart
import MarkedEdges

/-!
The unconditional reduction from complex regular isomorphisms to
isomorphisms over algebraic closures of finite fields, followed by
the finite-group argument, rigidity of marked lines, and reconstruction.
-/
noncomputable section
namespace Richardson.Specialize
open Filter Richardson.Rows
attribute [local instance] ofMathlib
variable {R Q : Corridor}

def has_plane (v : Valid R) (p : Idx) : Nonempty (Plane R (F p)) :=
  ⟨axis _ (⟨R.lo,v.lower,fun t => ⟨le_rfl,v.le t⟩⟩ : Basis R)⟩

theorem transfer_map (v : Valid R) (w : Valid Q) {f : Plane R ℂ → Plane Q ℂ}
    (h : ChartRegular f) :
    ∃ g : ∀ p, Plane R (F p) → Plane Q (F p),
      (∀ᶠ p in D, ChartRegular (g p)) ∧ ∀ x : Planes R, pt (fun p => g p (x p)) = f (pt x) := by
  classical
  letI := has_plane v
  letI := has_plane w
  obtain ⟨r,reg,eq⟩ := transfer_relation h
  have total : ∀ᶠ p in D, ∀ u, ∃ z, r p u z := by
    apply all_seq
    intro x
    obtain ⟨y,hy⟩ := lift_plane (f (pt x))
    exact ((eq x y).mpr hy).mono fun p k => ⟨y p,k⟩
  have sec : ∀ᶠ p in D, ∃ g : Plane R (F p) → Plane Q (F p), ∀ u, r p u (g u) := by
    filter_upwards [total] with p hp
    exact Classical.axiomOfChoice hp
  obtain ⟨g,hg⟩ := choose_seq sec
  exact ⟨g,(reg.and hg).mono (fun _ k => k.1 _ k.2),
    fun x => (eq x _).mp (hg.mono fun p k => k (x p))⟩

theorem transfer_iso (v : Valid R) (w : Valid Q) (h : ChartIsomorphic ℂ R Q) :
    ∀ᶠ p in D, ChartIsomorphic (F p) R Q := by
  letI := has_plane v
  letI := has_plane w
  obtain ⟨e,a,b⟩ := h
  obtain ⟨f,hf,u⟩ := transfer_map v w a
  obtain ⟨g,hg,t⟩ := transfer_map w v b
  have left : ∀ᶠ p in D, ∀ x, g p (f p x) = x := by
    apply all_seq
    intro x
    exact (pt_eq (x := fun p => g p (f p (x p))) (y := x)).mp
      ((t (fun p => f p (x p))).trans ((congrArg e.b (u x)).trans (e.left _)))
  have right : ∀ᶠ p in D, ∀ x, f p (g p x) = x := by
    apply all_seq
    intro x
    exact (pt_eq (x := fun p => f p (g p (x p))) (y := x)).mp
      ((u (fun p => g p (x p))).trans ((congrArg e.f (t x)).trans (e.right _)))
  filter_upwards [hf,hg,left,right] with p fr gr l r
  exact ⟨⟨f p,g p,l,r⟩,fr,gr⟩

end Richardson.Specialize

namespace Richardson.Rows
open Richardson.Specialize
attribute [local instance] ofMathlib

/-- Tarigradschi–Xu, Conjecture 15, for arbitrary pairs of complex rank loci.
The only hypotheses are validity of the two diagrams and biregularity. -/
theorem complex_converse {R Q : Corridor} (v : Valid R) (w : Valid Q)
    (h : LocusIsomorphic ℂ v w) : SemiIsomorphic (full R) (full Q) := by
  obtain ⟨p,hp⟩ := (transfer_iso v w ((locus_iff v w).mp h)).exists
  exact finite_closure_conjecture (ZMod p.val) v w ((locus_iff v w).mpr hp)

/-- The full rank-locus formulation stated in the original project. -/
theorem complex_conjecture15 : FlagConjecture15 ℂ :=
  fun {_ _} v w h => complex_converse v w h

theorem complex_chart_conjecture15 : Conjecture15 ℂ :=
  formulation_iff.mp complex_conjecture15

end Richardson.Rows
#print Richardson.Rows.FlagConjecture15
#check Richardson.Rows.complex_converse
#check Richardson.Rows.complex_conjecture15
#print axioms Richardson.Specialize.transfer_iso
#print axioms Richardson.Rows.complex_converse
#print axioms Richardson.Rows.complex_conjecture15
#print axioms Richardson.Rows.complex_chart_conjecture15
