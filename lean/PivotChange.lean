import TwoEnds
noncomputable section
namespace Richardson.Rows
attribute [local instance] ofMathlib
variable {K : Type} [_root_.Field K] [Infinite K] {R : Corridor} {i j : Basis R}
  {a b : ℕ} {x : Plane R K}

theorem exch_nz (w : Swap i j a b) (u : Active x i) (v : Active x j) :
    normalized x i a b ≠ 0 := by
  intro h
  obtain ⟨r,e⟩ := norm_spec u a
  have z := v.inj r x.linear.zero (by
    intro t ht
    rw [← swap_mask w] at ht
    rcases ht with ⟨ht,n⟩|rfl
    · rw [e t ht]; exact if_neg n
    exact h)
  have one := e a w.xa
  rw [z] at one
  exact one_ne_zero (by simpa [unit] using one.symm : (1 : K) = 0)

theorem row_eq (w : Swap i j a b) (u : Active x i) (v : Active x j)
    {c} (hc : piv i c) (d : ℕ) :
    normalized x i c d = normalized x j c d + normalized x i c b * normalized x j b d := by
  have nc : b ≠ c := by intro z; subst c; simp [piv,w.xb] at hc
  have e := v.inj (norm_spec u c).1
    (x.linear.combine (norm_spec v c).1 (norm_spec v b).1 (normalized x i c b)) (by
      intro t ht
      rw [(norm_spec v c).2 t ht,(norm_spec v b).2 t ht]
      rw [← swap_mask w] at ht
      by_cases tb : t = b
      · subst t; simp [unit,nc]
      rw [(norm_spec u c).2 t ((ht.resolve_right tb).1)]
      simp [unit,tb])
  exact congrFun e d

theorem row_pivot (w : Swap i j a b) (u : Active x i) (v : Active x j) (d : ℕ) :
    normalized x i a d = normalized x i a b * normalized x j b d := by
  have na : ¬ piv j a := by simp [piv,w.ya]
  rw [row_eq w u v w.xa d,norm_unused v na,zero_add]

theorem row_col (w : Swap i j a b) (u : Active x i) (v : Active x j)
    {c} (hc : piv i c) :
    normalized x i c b = (unit K c a - normalized x j c a) / normalized x j b a := by
  have e := row_eq w u v hc a
  rw [(norm_spec u c).2 _ w.xa] at e
  exact (eq_div_iff (exch_nz w.symm v u)).mpr (by rw [e,add_sub_cancel_left])

theorem change_active (w : Swap i j a b) (v : Active x j) (h : normalized x j b a ≠ 0) :
    Active x i := by
  unfold Active
  rw [← swap_mask w.symm]
  exact pivot x.linear v (norm_spec v b).1 (norm_spec v b).2 w.yb h

theorem local_div {A : Type} {S : Seeds A K} {p : A} {f g : A → K}
    (hf : Local S p f) (hg : Local S p g) (n : g p ≠ 0) :
    Local S p (fun x => f x / g x) := by
  have op := hg.open_ne n
  obtain ⟨a,b,ha,hb,nb,eq⟩ := hg
  have na : a p ≠ 0 := by rw [← eq.here]; exact _root_.mul_ne_zero n nb
  have hi : Local S p (fun x => Inv.inv (g x)) :=
    ⟨b,a,hb,ha,na,(eq.meet op).mono (by
      intro x h; rw [← h.1,inv_mul_cancel_left₀ h.2])⟩
  simpa only [div_eq_mul_inv] using hf.mul hi

def InChart {A : Type} (S : Seeds A K) (y : A → Plane R K) (p : A) (i : Basis R) :=
  Near S p (fun z => Active (y z) i) ∧ ∀ c d, Local S p (fun z => normalized (y z) i c d)

theorem chart_switch {A : Type} {S : Seeds A K} {y : A → Plane R K} {p : A}
    (w : Swap i j a b) (u : Active (y p) i) (v : InChart S y p j) : InChart S y p i := by
  have nz := exch_nz w.symm v.1.here u
  have h := v.1.meet ((v.2 b a).open_ne nz)
  have active := h.mono (fun _ k => change_active w k.1 k.2)
  refine ⟨active,fun c d => ?_⟩
  by_cases hc : piv i c
  · have t := (Local.const (S := S) (a := p) (unit K c a)).add
      ((Local.const (-1 : K)).mul (v.2 c a))
    have q := local_div t (v.2 b a) nz
    apply ((v.2 c d).add (q.mul (v.2 b d))).congr
    refine (active.meet v.1).mono ?_
    intro z k
    dsimp only
    rw [row_eq w k.1 k.2 hc d,row_col w k.1 k.2 hc,neg_one_mul,sub_eq_add_neg]
  · exact (Local.const 0).congr (active.mono (fun z hz => by rw [norm_unused hz hc]))

theorem supported_chart {A : Type} {S : Seeds A K} {y : A → Plane R K} {p : A}
    (w : Swap i j a b) (h : Plot S y) (u : Active (y p) i)
    (k : ∀ l, Active (y p) l → l = i ∨ l = j) : InChart S y p i := by
  obtain ⟨l,hl⟩ := h p
  rcases k l hl.1.here with rfl|rfl
  · exact hl
  · exact chart_switch w u hl

end Richardson.Rows
#print axioms Richardson.Rows.supported_chart
