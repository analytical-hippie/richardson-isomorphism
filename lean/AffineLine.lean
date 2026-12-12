import Coordinates

noncomputable section
namespace Richardson.Rows
attribute [local instance] ofMathlib
variable {K : Type} [_root_.Field K] [Infinite K]
abbrev UniSeeds (K : Type) := lineSeeds (id : K → K)
abbrev Poly (K : Type) [_root_.Field K] := _root_.Polynomial K

theorem toPoly {f : K → K} (h : Polynomial (UniSeeds K) f) :
    ∃ p : Poly K, ∀ x, p.eval x = f x := by
  induction h with
  | const c => exact ⟨_root_.Polynomial.C c,fun _ => _root_.Polynomial.eval_C⟩
  | coord h =>
    change _ = id at h
    subst_vars
    exact ⟨_root_.Polynomial.X,fun _ => _root_.Polynomial.eval_X⟩
  | add _ _ a b =>
    obtain ⟨p,hp⟩ := a
    obtain ⟨q,hq⟩ := b
    exact ⟨p+q,fun x => by rw [_root_.Polynomial.eval_add,hp,hq]⟩
  | mul _ _ a b =>
    obtain ⟨p,hp⟩ := a
    obtain ⟨q,hq⟩ := b
    exact ⟨p*q,fun x => by rw [_root_.Polynomial.eval_mul,hp,hq]⟩

theorem almost_near {a : K} {P : K → Prop} (h : Near (UniSeeds K) a P) : Almost P :=
  (generic_near h).mono (fun t e => e t rfl)

theorem local_poly {a : K} {f : K → K} (h : Local (UniSeeds K) a f) :
    ∃ p q : Poly K, q.eval a ≠ 0 ∧ f a * q.eval a = p.eval a ∧
      Almost (fun t => f t * q.eval t = p.eval t) := by
  obtain ⟨p,q,hp,hq,n,l⟩ := h
  obtain ⟨r,hr⟩ := toPoly hp
  obtain ⟨s,hs⟩ := toPoly hq
  exact ⟨r,s,by rwa [hs],by rw [hr,hs]; exact l.here,
    (almost_near l).mono (fun t k => by rw [hr,hs]; exact k)⟩

open _root_.Polynomial in
theorem almost_ext {p q : Poly K} (h : Almost (fun t => p.eval t = q.eval t)) : p = q := by
  obtain ⟨L,hL⟩ := h
  apply eq_of_infinite_eval_eq
  classical
  exact Set.Infinite.mono (s := (↑L.toFinset : Set K)ᶜ)
    (fun x hx => hL x (by simpa using hx)) L.toFinset.finite_toSet.infinite_compl

open _root_.Polynomial in
theorem local_extend {a : K} {f : K → K} (h : Local (UniSeeds K) a f)
    {p q : Poly K} (e : Almost (fun x => f x * q.eval x = p.eval x)) :
    f a * q.eval a = p.eval a := by
  obtain ⟨r,s,n,k,g⟩ := local_poly h
  have eq : r*q = p*s := almost_ext ((g.meet e).mono (by
    intro t ht
    rw [eval_mul,eval_mul,← ht.1,← ht.2,mul_right_comm]))
  have v := congrArg (fun w : Poly K => w.eval a) eq
  dsimp only at v
  rw [eval_mul,eval_mul,← k,mul_right_comm] at v
  exact mul_right_cancel₀ n v

open _root_.Polynomial in
theorem local_unique {a : K} {f g : K → K} (h : Local (UniSeeds K) a f)
    (k : Local (UniSeeds K) a g) (e : Almost (fun x => f x = g x)) : f a = g a := by
  obtain ⟨p,q,n,v,r⟩ := local_poly k
  apply mul_right_cancel₀ n
  rw [v]
  exact local_extend h ((e.meet r).mono fun t ht => by rw [ht.1]; exact ht.2)

open _root_.Polynomial in
theorem local_zero {a : K} {f : K → K} (h : Local (UniSeeds K) a f)
    (e : Almost (fun x => f x = 0)) : f a = 0 :=
  local_unique h (Local.const _) e

variable [IsAlgClosed K]

open _root_.Polynomial in
theorem entire_aux {f : K → K} (h : ∀ a, Local (UniSeeds K) a f)
    (p q : Poly K) (n : q ≠ 0) (e : Almost (fun x => f x * q.eval x = p.eval x)) :
    ∃ r : Poly K, ∀ x, f x = r.eval x := by
  by_cases d : q.natDegree = 0
  · have v := eq_C_of_natDegree_eq_zero d
    have nc : q.coeff 0 ≠ 0 := fun eq => n (by rw [v,eq,map_zero])
    refine ⟨p*C (Inv.inv (q.coeff 0)),fun x => ?_⟩
    have a := local_extend (h x) e
    rw [v,eval_C] at a
    rw [eval_mul,eval_C,← a,mul_inv_cancel_right₀ nc]
  have pos := (natDegree_pos_iff_degree_pos (p := q)).mp (Nat.pos_of_ne_zero d)
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root q pos.ne'
  have root : p.IsRoot a := by
    change p.eval a = 0
    rw [← local_extend (h a) e,show q.eval a = 0 from ha,mul_zero]
  obtain ⟨u,hu⟩ := dvd_iff_isRoot.mpr root
  obtain ⟨v,hv⟩ := dvd_iff_isRoot.mpr ha
  have vn : v ≠ 0 := by intro w; apply n; simpa [w] using hv
  have ea : Almost (fun x : K => x - a ≠ 0) :=
    ⟨[a],fun t ht => sub_ne_zero.mpr (by simpa using ht)⟩
  apply entire_aux h u v vn
  exact (e.meet ea).mono (by
    intro t ht
    have w := ht.1
    rw [hu,hv,eval_mul,eval_mul,eval_sub,eval_X,eval_C,mul_left_comm] at w
    exact mul_left_cancel₀ ht.2 w)
termination_by q.natDegree
decreasing_by
  rw [hv,natDegree_mul (X_sub_C_ne_zero _) vn,natDegree_X_sub_C]
  omega

theorem entire {f : K → K} (h : ∀ a, Local (UniSeeds K) a f) :
    ∃ r : Poly K, ∀ x, f x = r.eval x := by
  obtain ⟨p,q,n,_,e⟩ := local_poly (h 0)
  exact entire_aux h p q (fun w => n (by rw [w,_root_.Polynomial.eval_zero])) e

end Richardson.Rows
#print axioms Richardson.Rows.entire

namespace Richardson.Rows
attribute [local instance] ofMathlib
variable {K : Type} [_root_.Field K] [Infinite K]

open _root_.Polynomial in
theorem reverse_eval (p : Poly K) (x : K) (h : x ≠ 0) :
    p.reverse.eval x = p.eval (Inv.inv x) * x^p.natDegree := by
  letI := invertibleOfNonzero (inv_ne_zero h)
  have a := eval₂_reverse_mul_pow (RingHom.id K) (Inv.inv x) p
  rw [invOf_eq_inv,inv_inv] at a
  change p.reverse.eval x * (Inv.inv x)^p.natDegree = p.eval (Inv.inv x) at a
  rw [← a,inv_pow,inv_mul_cancel_right₀ (pow_ne_zero _ h)]

open _root_.Polynomial in
theorem projective_zero [IsAlgClosed K] {f g : K → K}
    (r : ∀ a, Local (UniSeeds K) a f) (k : Local (UniSeeds K) 0 g)
    (z : f 0 = 0) (u : g 0 = 0) (e : ∀ x, x ≠ 0 → f (Inv.inv x) = Inv.inv x * g x) :
    ∀ x, f x = 0 := by
  obtain ⟨p,hp⟩ := entire r
  rw [hp] at z
  obtain ⟨q,hq⟩ := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero p).trans z)
  have l : Almost (fun x => g x * (X^q.natDegree : Poly K).eval x = q.reverse.eval x) := by
    refine (nonzero_generic K).mono ?_
    intro x hx
    have eq := e x hx
    rw [hp,hq,eval_mul,eval_X] at eq
    rw [eval_pow,eval_X,reverse_eval _ x hx,mul_left_cancel₀ (inv_ne_zero hx) eq]
  have b := local_extend k l
  rw [u,zero_mul,← coeff_zero_eq_eval_zero,coeff_zero_reverse] at b
  have q0 : q = 0 := by_contra fun ne => (leadingCoeff_ne_zero.mpr ne) b.symm
  intro x
  simp [hp,hq,q0]

end Richardson.Rows
#print axioms Richardson.Rows.projective_zero
