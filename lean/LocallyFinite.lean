import Coordinates
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Axis matching over algebraic closures of finite fields. -/
noncomputable section
namespace Richardson.Rows
attribute [local instance] ofMathlib
variable {K : Type} [_root_.Field K] [Infinite K] {R Q : Corridor} {p : ℕ}

theorem iso_control (g : Iso R Q K) :
    ∃ L : Set K, L.Finite ∧ ∀ B : Subring K, Finite B → L ⊆ B →
      ∀ x, Rational B x ↔ Rational B (g.f x) := by
  obtain ⟨l,fl,hl⟩ := field_of_definition g.reg
  obtain ⟨m,fm,hm⟩ := field_of_definition g.back
  refine ⟨l ∪ m,fl.union fm,?_⟩
  intro B f sub x
  obtain ⟨a,b⟩ := Set.union_subset_iff.mp sub
  exact ⟨hl B f a x,fun h => (g.left x) ▸ hm B f b _ h⟩

variable (k : Type) [_root_.Field k] [Finite k] [Algebra k K] [Algebra.IsAlgebraic k K]

include k in
omit [Infinite K] in
theorem finite_envelope (s : Set K) (h : s.Finite) :
    ∃ B : Subring K, Finite B ∧ s ⊆ B := by
  classical
  haveI : IsNoetherian k (Algebra.adjoin k s) := by
    have aux := isNoetherian_adjoin_finset (R := k) h.toFinset
      (fun x _ => isAlgebraic_iff_isIntegral.mp (Algebra.IsAlgebraic.isAlgebraic x))
    rw [h.coe_toFinset] at aux
    exact aux
  haveI := Module.IsNoetherian.finite k (Algebra.adjoin k s)
  exact ⟨(Algebra.adjoin k s).toSubring,Module.finite_of_finite k (M := Algebra.adjoin k s),
    fun _ hx => Algebra.subset_adjoin hx⟩

include k in
theorem build_cut (e : Iso R Q K) (s : TestRotation R K p) (t : TestRotation Q K p) :
    Cut e s t := by
  obtain ⟨a,fa,ea⟩ := iso_control e
  obtain ⟨b,fb,eb⟩ := iso_control s.iso
  obtain ⟨c,fc,ec⟩ := iso_control (t.pull e)
  obtain ⟨B,f,h⟩ := finite_envelope k _ (fa.union (fb.union fc))
  rw [Set.union_subset_iff,Set.union_subset_iff] at h
  letI := f
  refine ⟨_,rational_finite B,axis_rational B,?_,eb B f h.2.1,ec B f h.2.2⟩
  intro j
  apply (ea B f h.1 _).mpr
  rw [e.right]
  exact axis_rational _ _

variable [IsAlgClosed K]
include k in
theorem match_locally_finite (e : Iso R Q K) : ∃ f : Iso R Q K, Matched f := by
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes
    (R.n + Q.n + Nat.card (Basis R) + Nat.card (Basis Q) + ringChar K + 1)
  haveI : Fact p.Prime := ⟨pr⟩
  haveI : NeZero (p : K) := by
    constructor
    intro h
    rcases (Nat.dvd_prime pr).mp ((ringChar.spec K _).mp h) with h1|h2
    · exact CharP.ringChar_ne_one h1
    omega
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K p
  exact align_diagonals (p := p) e (by omega) (by omega) hz (by omega) (by omega)
    (build_cut k e _ _)

theorem finite_closure_axes {F : Type} [_root_.Field F] [Finite F]
    (v : Valid R) (w : Valid Q) (h : LocusIsomorphic (AlgebraicClosure F) v w) :
    ∃ f : Iso R Q (AlgebraicClosure F), Matched f ∧
      ∃ b : Bij (Basis R) (Basis Q), ∀ i, f.f (axis _ i) = axis _ (b.f i) := by
  obtain ⟨e⟩ := iso_iff.mp ((locus_iff v w).mp h)
  obtain ⟨f,hf⟩ := match_locally_finite F e
  exact ⟨f,hf,hf.bij⟩

end Richardson.Rows
#check Richardson.Rows.finite_closure_axes
#print axioms Richardson.Rows.finite_closure_axes
