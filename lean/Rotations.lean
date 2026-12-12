import ScalarRotation
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

noncomputable section
namespace Richardson.Rows
attribute [local instance] ofMathlib
variable {K : Type} [_root_.Field K] [Infinite K] {R Q : Corridor} {p : ℕ}

def powers (z : K) (hz : z ≠ 0) : Scale K := ⟨fun i => z ^ i,fun _ => pow_ne_zero _ hz⟩

theorem iterate_scale (s : Scale K) (x : Plane R K) (n : ℕ) :
    (act s)^[n] x = act ⟨fun i => s.val i ^ n,fun i => pow_ne_zero _ (s.good i)⟩ x := by
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply,← act_id x]
    congr 1
    exact ext_scale (fun i => (pow_zero (s.val i)).symm)
    exact (act_id x).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,act_comp]
    exact congrArg (fun u => act u x) (ext_scale fun i => (pow_succ' (s.val i) n).symm)

def diagonal (R : Corridor) {z : K} (hz : IsPrimitiveRoot z p) (hn : R.n < p) :
    TestRotation R K p where
  iso := scalingIso (powers z (hz.ne_zero (by omega))) R
  period := by
    intro x
    change (act (powers z _))^[p] x = x
    rw [iterate_scale]
    refine Eq.trans (congrArg (fun u => act u x) (ext_scale ?_)) (act_id x)
    intro i
    change (z ^ i) ^ p = 1
    rw [← pow_mul,Nat.mul_comm,pow_mul,hz.pow_eq_one,one_pow]
  fixed := simple_spectrum _ (fun _ _ a b => hz.pow_inj (lt_trans a hn) (lt_trans b hn))

def Cut (e : Iso R Q K) (s : TestRotation R K p) (t : TestRotation Q K p) :=
  ∃ D : Set (Plane R K), D.Finite ∧ (∀ i, axis K i ∈ D) ∧ (∀ j, e.b (axis K j) ∈ D) ∧
    (∀ x, x ∈ D ↔ s.iso.f x ∈ D) ∧ (∀ x, x ∈ D ↔ (t.pull e).f x ∈ D)

theorem align_diagonals [Fact p.Prime] (e : Iso R Q K)
    (r : Nat.card (Basis R) < p) (q : Nat.card (Basis Q) < p)
    {z : K} (hz : IsPrimitiveRoot z p) (a : R.n < p) (b : Q.n < p)
    (cut : Cut e (diagonal R hz a) (diagonal Q hz b)) :
    ∃ f : Iso R Q K, Matched f := by
  obtain ⟨_,fin,l,k,s,t⟩ := cut
  exact match_axes e _ _ r q fin l k s t

end Richardson.Rows
#print axioms Richardson.Rows.align_diagonals
