import Mathlib.GroupTheory.Sylow

/-! An alignment lemma for fixed sets of small cardinality.
No algebraic group or representation hypothesis enters this file. -/
namespace Richardson.Alignment
open MulAction
open scoped Pointwise
variable {G X : Type} [Group G] [Finite G] [MulAction G X] [Finite X]
  {p : ℕ} [Fact p.Prime]

omit [Finite G] in
theorem same_fixed (A : Subgroup G) (P : Sylow p G)
    (ha : IsPGroup p A) (sub : A ≤ P.toSubgroup)
    (small : Nat.card (fixedPoints A X) < p) :
    fixedPoints P.toSubgroup X = fixedPoints A X := by
  have inc : fixedPoints P.toSubgroup X ⊆ fixedPoints A X := by
    intro x hx a
    exact hx (⟨a.val,sub a.property⟩ : P.toSubgroup)
  have le := Set.ncard_le_ncard inc
  have eq := (ha.card_modEq_card_fixedPoints X).symm.trans
    (P.isPGroup'.card_modEq_card_fixedPoints X)
  rw [Set.Nat.card_coe_set_eq] at small
  rw [Set.Nat.card_coe_set_eq,Set.Nat.card_coe_set_eq] at eq
  exact Set.eq_of_subset_of_ncard_le inc (eq.eq_of_lt_of_lt small (lt_of_le_of_lt le small)).le

theorem align (A B : Subgroup G) (ha : IsPGroup p A) (hb : IsPGroup p B)
    (a : Nat.card (fixedPoints A X) < p) (b : Nat.card (fixedPoints B X) < p) :
    ∃ g : G, ∀ x : X, x ∈ fixedPoints A X ↔ g • x ∈ fixedPoints B X := by
  obtain ⟨P,hP⟩ := ha.exists_le_sylow
  obtain ⟨Q,hQ⟩ := hb.exists_le_sylow
  rw [← same_fixed A P ha hP a,← same_fixed B Q hb hQ b]
  obtain ⟨g,hg⟩ := exists_smul_eq G P Q
  subst Q
  refine ⟨g,?_⟩
  rw [Sylow.coe_subgroup_smul]
  intro x
  constructor
  · intro hx u
    obtain ⟨v,hv,e⟩ := u.property
    change g * v * g⁻¹ = u.val at e
    rw [Subgroup.smul_def,← e,mul_smul,inv_smul_smul,mul_smul]
    exact congrArg (fun z => g • z) (hx (⟨v,hv⟩ : P.toSubgroup))
  · intro hx u
    have a' := hx (⟨_,⟨u.val,u.property,rfl⟩⟩ : ↥(MulAut.conj g • P.toSubgroup))
    change (g * u.val * g⁻¹) • (g • x) = g • x at a'
    rw [mul_smul,inv_smul_smul,mul_smul] at a'
    exact MulAction.injective g a'

omit [Finite G] [Finite X] in
theorem cyclic_fixed (g : G) :
    fixedPoints (Subgroup.zpowers g) X = fixedBy X g := by
  ext x
  constructor
  · intro h
    exact h ⟨g,Subgroup.mem_zpowers g⟩
  · intro h u
    have le : Subgroup.zpowers g ≤ stabilizer G x := Subgroup.zpowers_le.mpr h
    exact le u.property

omit [Finite G] [Fact p.Prime] in
theorem cyclic_group {g : G} (h : g ^ p = 1) : IsPGroup p (Subgroup.zpowers g) := by
  intro x
  refine ⟨1,Subtype.ext ?_⟩
  rw [pow_one,Subgroup.coe_pow,Subgroup.coe_one]
  obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp x.property
  rw [← hk,← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,h,one_zpow]

theorem cyclic_align (g h : G) (gp : g ^ p = 1) (hp : h ^ p = 1)
    (a : Nat.card (fixedBy X g) < p) (b : Nat.card (fixedBy X h) < p) :
    ∃ w : G, ∀ x : X, g • x = x ↔ h • (w • x) = w • x := by
  have x := align (X := X) _ _ (cyclic_group gp) (cyclic_group hp)
    (by rwa [cyclic_fixed]) (by rwa [cyclic_fixed])
  rw [cyclic_fixed,cyclic_fixed] at x
  exact x

end Richardson.Alignment
#print axioms Richardson.Alignment.cyclic_align
