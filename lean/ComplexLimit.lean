import Mathlib.FieldTheory.AxGrothendieck
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Complex.Cardinality
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! Complex numbers as an ultraproduct of the algebraic closures of prime fields.
Only the surjective ring hom and its equality test are used downstream. -/
noncomputable section
namespace Richardson.Specialize
open Cardinal Filter FirstOrder FirstOrder.Language FirstOrder.Ring
abbrev Idx := Nat.Primes
instance isprime (p : Idx) : Fact (Nat.Prime p.val) := ⟨p.property⟩
abbrev F (p : Idx) := AlgebraicClosure (ZMod p.val)
abbrev U := hyperfilter Idx
abbrev D : Filter Idx := U.toFilter
abbrev P := D.Product F
abbrev Seq := ∀ p, F p
def cls (x : Seq) : P := Quotient.mk _ x
theorem cls_eq (x y : Seq) : cls x = cls y ↔ ∀ᶠ p in D, x p = y p := Quotient.eq

theorem large (n : ℕ) : ∀ᶠ p in D, n < p.val := by
  apply Filter.Eventually.filter_mono hyperfilter_le_cofinite
  apply eventually_cofinite.mpr
  exact ((Set.finite_Iic n).preimage (f := fun p : Idx => p.val)
    Subtype.val_injective.injOn).subset (fun _ h => Nat.le_of_not_lt h)

theorem size : #P = 𝔠 := by
  have dim : #(ℕ → ℕ) = 𝔠 := by rw [mk_arrow,lift_id,mk_nat,aleph0_power_aleph0]
  rw [← dim]
  apply le_antisymm
  · have counts (p : Idx) : Countable (F p) := by
      rw [← Cardinal.mk_le_aleph0_iff]
      exact (Algebra.IsAlgebraic.cardinalMk_le_max (ZMod p.val) (F p)).trans
        (max_le Cardinal.mk_le_aleph0 le_rfl)
    choose u hu using fun p : Idx => Countable.exists_injective_nat (F p)
    have inj : Function.Injective (fun x : Seq => fun p => u p (x p)) :=
      fun _ _ h => funext fun p => hu p (congrFun h p)
    apply Cardinal.mk_quotient_le.trans
    apply (Cardinal.mk_le_of_injective inj).trans
    rw [mk_arrow,mk_arrow,lift_id,lift_id,Cardinal.mk_eq_aleph0 Idx,mk_nat]
  · choose v hv using fun p : Idx => Countable.exists_injective_nat (Fin p.val → ℕ)
    let f : (ℕ → ℕ) → Seq := fun x p => Infinite.natEmbedding (F p)
      (v p (fun j => x j.val))
    apply mk_le_of_injective (f := fun x => cls (f x))
    intro x y h
    funext n
    obtain ⟨p,hp,e⟩ := ((large n).and ((cls_eq _ _).mp h)).exists
    exact congrFun (hv p ((Infinite.natEmbedding (F p)).injective e)) ⟨n,hp⟩

local instance fr (p : Idx) : CompatibleRing (F p) := compatibleRingOfRing _
local instance cr : CompatibleRing ℂ := compatibleRingOfRing _
local instance acp (p : Idx) : (Theory.ACF p.val).Model (F p) := by
  haveI : CharP (F p) p.val := charP_of_injective_algebraMap
    (RingHom.injective (algebraMap (ZMod p.val) (F p))) p.val
  infer_instance

local instance ac : (Theory.ACF 0).Model P := by
  rw [Theory.model_iff]
  intro φ h
  apply (Ultraproduct.sentence_realize (u := U) (M := F) φ).mpr
  have co := Field.finite_ACF_prime_not_realize_of_ACF_zero_realize φ
    (Theory.models_sentence_of_mem h)
  have a : ∀ᶠ p in D, Theory.ACF p.val ⊨ᵇ φ :=
    (eventually_cofinite.mpr co).filter_mono hyperfilter_le_cofinite
  exact a.mono fun p e => (Theory.models_sentence_iff.mp e) (Theory.ModelType.of _ (F p))

def iso : P ≃[Language.ring] ℂ := Classical.choice
  (Field.ACF_categorical (p := 0) 𝔠 aleph0_lt_continuum
    (Theory.ModelType.of _ P) (Theory.ModelType.of _ ℂ) size Cardinal.mk_complex)

theorem op {n} (f : Language.ring.Functions n) (x : Fin n → Seq) :
    iso (cls (fun a => Structure.funMap f (fun i => x i a))) =
      Structure.funMap f (fun i => iso (cls (x i))) := by
  have e := Ultraproduct.funMap_cast (u := U) (M := F) f x
  exact (congrArg iso e.symm).trans (iso.map_fun f (fun i => cls (x i)))

def lim : Seq →+* ℂ where
  toFun x := iso (cls x)
  map_zero' := op zeroFunc (fun _ => 0)
  map_one' := op oneFunc (fun _ => 0)
  map_add' x y := op addFunc ![x,y]
  map_mul' x y := op mulFunc ![x,y]

theorem lim_eq (x y : Seq) : lim x = lim y ↔ ∀ᶠ p in D, x p = y p :=
  iso.injective.eq_iff.trans (cls_eq x y)

theorem onto : Function.Surjective lim := by
  intro a
  obtain ⟨v,h⟩ := iso.surjective a
  obtain ⟨x,rfl⟩ := Quotient.exists_rep v
  exact ⟨x,h⟩

end Richardson.Specialize
#print axioms Richardson.Specialize.onto
