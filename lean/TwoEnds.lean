import Division
noncomputable section
namespace Richardson.Rows
attribute [local instance] ofMathlib
variable {K : Type} [_root_.Field K] [Infinite K] {f g m : Fn K}

structure TwoEnds (f g m : Fn K) : Prop where
  left : Along f
  right : Along g
  factor : Along m
  initial : ∀ s, m (0,s) = s
  start : Almost (fun t => f (t,0) = 0)
  stop : Almost (fun t => g (t,0) = 0)
  glue : ∀ s, s ≠ 0 → Almost (fun t => f (t,s) = m (t,s) * g (t,Inv.inv s))

variable [IsAlgClosed K]

theorem TwoEnds.fibre (h : TwoEnds f g m) : (∀ s, f (0,s) = 0) ∧ ∀ s, g (0,s) = 0 := by
  have a := local_zero ((pullV 0 0).rat (h.left 0)) h.start
  have b := local_zero ((pullV 0 0).rat (h.right 0)) h.stop
  have eq (s : K) (hs : s ≠ 0) : f (0,s) = s * g (0,Inv.inv s) := by
    have t := local_unique ((pullV s 0).rat (h.left s))
      (((pullV s 0).rat (h.factor s)).mul
      ((pullV (Inv.inv s) 0).rat (h.right (Inv.inv s)))) (h.glue s hs)
    rwa [h.initial] at t
  have z : ∀ s, f (0,s) = 0 := projective_zero (f := fun s => f (0,s)) (g := fun s => g (0,s))
    (fun s => (pullH s).rat (h.left s)) ((pullH 0).rat (h.right 0)) a b
    (fun x hx => by simpa using eq _ (inv_ne_zero hx))
  refine ⟨z,fun s => ?_⟩
  by_cases hs : s = 0
  · subst s; exact b
  have c := eq _ (inv_ne_zero hs)
  rw [z,inv_inv] at c
  exact (mul_eq_zero.mp c.symm).resolve_left (inv_ne_zero hs)

theorem TwoEnds.next (h : TwoEnds f g m) : TwoEnds (divide f) (divide g) m := by
  obtain ⟨a,b⟩ := h.fibre
  refine ⟨division_local h.left a,division_local h.right b,h.factor,h.initial,?_,?_,?_⟩
  · exact ((nonzero_generic K).meet h.start).mono fun t k => by
      rw [divide_unit f _ k.1,k.2,zero_div]
  · exact ((nonzero_generic K).meet h.stop).mono fun t k => by
      rw [divide_unit g _ k.1,k.2,zero_div]
  · intro s hs
    exact ((nonzero_generic K).meet (h.glue s hs)).mono fun t k => by
      rw [divide_unit f _ k.1,divide_unit g _ k.1,k.2,mul_div_assoc]

open _root_.Polynomial in
theorem TwoEnds.vanish_aux {f g : Fn K} (h : TwoEnds f g m) (s : K) (p q : Poly K) (n : q.eval 0 ≠ 0)
    (e : Almost (fun t => f (t,s) * q.eval t = p.eval t)) : Almost (fun t => f (t,s) = 0) := by
  by_cases a : p = 0
  · have u : Polynomial (UniSeeds K) (fun t => q.eval t) := by
      clear n e
      induction q using _root_.Polynomial.induction_on' with
      | add u v i j =>
        simp only [eval_add]; exact .add i j
      | monomial k c =>
        simp only [← C_mul_X_pow_eq_monomial,eval_mul,eval_C,eval_pow,eval_X]
        apply Polynomial.mul (.const _)
        induction k with
        | zero => simp only [pow_zero]; exact .const 1
        | succ k ih => simp only [pow_succ]; exact .mul ih (.coord rfl)
    have near : Near (UniSeeds K) 0 (fun t => q.eval t ≠ 0) := ⟨_,u,n,fun _ y => y⟩
    exact (e.meet (almost_near near)).mono (fun t ht =>
      (mul_eq_zero.mp (by rw [ht.1,a,eval_zero] : f (t,s) * q.eval t = 0)).resolve_right ht.2)
  have r := local_extend ((pullV s 0).rat (h.left s)) e
  rw [h.fibre.1 s,zero_mul] at r
  obtain ⟨v,hv⟩ := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero p).trans r.symm)
  have nv : v ≠ 0 := by intro z; apply a; simpa [z] using hv
  have y : Almost (fun t => divide f (t,s) * q.eval t = v.eval t) := by
    refine ((nonzero_generic K).meet e).mono ?_
    intro t ht
    have w := ht.2
    rw [hv,eval_mul,eval_X] at w
    rw [divide_unit f _ ht.1,div_mul_eq_mul_div,w,mul_div_cancel_left₀ _ ht.1]
  have z := TwoEnds.vanish_aux h.next s v q n y
  refine ((nonzero_generic K).meet z).mono ?_
  intro t ht
  have k := ht.2
  rw [divide_unit f _ ht.1] at k
  exact (div_eq_zero_iff.mp k).resolve_right ht.1
termination_by p.natDegree
decreasing_by rw [hv,natDegree_mul X_ne_zero nv,natDegree_X]; omega

theorem TwoEnds.vanish (h : TwoEnds f g m) (s : K) : Almost (fun t => f (t,s) = 0) := by
  obtain ⟨p,q,n,_,e⟩ := local_poly ((pullV s 0).rat (h.left s))
  exact h.vanish_aux s p q n e

end Richardson.Rows
#print axioms Richardson.Rows.TwoEnds.vanish
