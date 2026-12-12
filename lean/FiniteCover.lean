import Rotations
import Mathlib.FieldTheory.AxGrothendieck
import Mathlib.RingTheory.Nullstellensatz

/-! Finite principal-open covers and fields of definition for regular maps. -/
noncomputable section
namespace Richardson.Rows
attribute [local instance] ofMathlib
variable {K : Type} [_root_.Field K] [Infinite K] {A I : Type} {S : Seeds A K}

theorem compact_cover [Finite I] (f : A → I → K) (p : A → MvPolynomial I K)
    (h : ∀ a, MvPolynomial.eval (f a) (p a) ≠ 0) :
    ∃ T : Set A, T.Finite ∧ ∀ x, ∃ a ∈ T, MvPolynomial.eval (f x) (p a) ≠ 0 := by
  classical
  let J := Ideal.span (Set.range p)
  have fg := (isNoetherianRing_iff_ideal_fg _).mp (by infer_instance) J
  obtain ⟨s,hs⟩ := fg
  have mem (a : s) : a.val ∈ J := by rw [← hs]; exact Submodule.subset_span a.property
  choose U sub hu using fun a : s => Submodule.mem_span_finite_of_mem_span (mem a)
  have pick (a : s) (b : U a) : ∃ i, p i = b.val := sub a b.property
  choose k hk using pick
  refine ⟨⋃ a, Set.range (k a),Set.finite_iUnion fun a => Set.finite_range _,?_⟩
  intro x
  by_contra no
  have vanish (a : s) : Ideal.span ((U a : Finset _) : Set _) ≤
      RingHom.ker (MvPolynomial.eval (f x)) := by
    apply Ideal.span_le.mpr
    intro b hb
    rw [SetLike.mem_coe,RingHom.mem_ker,← show p (k a ⟨b,hb⟩) = b from hk a ⟨b,hb⟩]
    exact Classical.byContradiction (fun ne =>
      no ⟨_,Set.mem_iUnion.mpr ⟨a,⟨⟨b,hb⟩,rfl⟩⟩,ne⟩)
  have le : J ≤ RingHom.ker (MvPolynomial.eval (f x)) := by
    rw [← hs,Ideal.span_le]
    intro a ha
    exact vanish ⟨a,ha⟩ (hu _)
  exact h x (RingHom.mem_ker.mp (le (Ideal.subset_span (Set.mem_range_self x))))

theorem represent (f : A → I → K)
    (seeds : ∀ u, S u → ∃ p : MvPolynomial I K, ∀ x, MvPolynomial.eval (f x) p = u x)
    {g} (h : Polynomial S g) : ∃ p : MvPolynomial I K, ∀ x, MvPolynomial.eval (f x) p = g x := by
  induction h with
  | const c => exact ⟨MvPolynomial.C c,fun _ => MvPolynomial.eval_C _⟩
  | coord a => exact seeds _ a
  | add _ _ a b =>
    obtain ⟨p,hp⟩ := a
    obtain ⟨q,hq⟩ := b
    exact ⟨p+q,fun x => by rw [map_add,hp,hq]⟩
  | mul _ _ a b =>
    obtain ⟨p,hp⟩ := a
    obtain ⟨q,hq⟩ := b
    exact ⟨p*q,fun x => by rw [map_mul,hp,hq]⟩

def RationalAt (S : Seeds A K) (B : Subring K) (a : A) := ∀ u, S u → u a ∈ B

theorem polynomial_control {g} (h : Polynomial S g) :
    ∃ L : Set K, L.Finite ∧ ∀ B : Subring K, L ⊆ B → ∀ a, RationalAt S B a → g a ∈ B := by
  induction h with
  | const c => exact ⟨{c},Set.finite_singleton _,fun _ l _ _ => l (Set.mem_singleton _)⟩
  | coord a => exact ⟨∅,Set.finite_empty,fun _ _ _ e => e _ a⟩
  | add _ _ a b =>
    obtain ⟨s,fs,h⟩ := a
    obtain ⟨t,ft,k⟩ := b
    exact ⟨s ∪ t,fs.union ft,fun B l x e => B.add_mem (h B (Set.subset_union_left.trans l) x e)
      (k B (Set.subset_union_right.trans l) x e)⟩
  | mul _ _ a b =>
    obtain ⟨s,fs,h⟩ := a
    obtain ⟨t,ft,k⟩ := b
    exact ⟨s ∪ t,fs.union ft,fun B l x e => B.mul_mem (h B (Set.subset_union_left.trans l) x e)
      (k B (Set.subset_union_right.trans l) x e)⟩

theorem finite_div (B : Subring K) [Finite B] {a b : K} (hb : b ∈ B) (nz : b ≠ 0)
    (h : a*b ∈ B) : a ∈ B := by
  let m := fun u : B => (⟨u.val*b,B.mul_mem u.property hb⟩ : B)
  have inj : Function.Injective m := fun _ _ e =>
    Subtype.ext (mul_right_cancel₀ nz (congrArg Subtype.val e))
  obtain ⟨u,hu⟩ := Finite.surjective_of_injective inj ⟨_,h⟩
  have eq : u.val = a := mul_right_cancel₀ nz (congrArg Subtype.val hu)
  exact eq ▸ u.property

theorem local_control {g} {a : A} (h : Local S a g) :
    ∃ L : Set K, L.Finite ∧ Near S a (fun x =>
      ∀ B : Subring K, Finite B → L ⊆ B → RationalAt S B x → g x ∈ B) := by
  obtain ⟨p,q,hp,hq,z,n⟩ := h
  obtain ⟨s,fs,u⟩ := polynomial_control hp
  obtain ⟨t,ft,v⟩ := polynomial_control hq
  have ne : Near S a (fun x => q x ≠ 0) := ⟨q,hq,z,fun _ e => e⟩
  refine ⟨s ∪ t,fs.union ft,(n.meet ne).mono ?_⟩
  intro x hx B f l e
  exact finite_div B (v B (Set.subset_union_right.trans l) x e) hx.2
    (hx.1.symm ▸ u B (Set.subset_union_left.trans l) x e)

theorem near_all [Finite I] {a : A} {P : I → A → Prop} (h : ∀ i, Near S a (P i)) :
    Near S a (fun x => ∀ i, P i x) := by
  classical
  letI := Fintype.ofFinite I
  suffices ∀ t : Finset I, Near S a (fun x => ∀ i ∈ t, P i x) by
    exact (this Finset.univ).mono fun _ k i => k i (Finset.mem_univ _)
  intro t
  induction t using Finset.induction_on with
  | empty => exact Near.all (by simp)
  | insert i t _ ih =>
    exact ((h i).meet ih).mono (by intro x hx; simpa using hx)

end Richardson.Rows
#print axioms Richardson.Rows.compact_cover
