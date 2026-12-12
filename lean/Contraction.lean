import RegularMaps

/-!
In a pivot chart the orbit contracts by multiplying every nonpivot
column by t. The curve extends to t = 0, the corresponding axis.
-/
namespace Richardson.Rows
open Field
attribute [local simp] Field.add_zero Field.one_mul Field.neg_add
variable {R Q : Corridor} {K : Type} [Field K] {x : Plane R K} {i : Basis R}

noncomputable def shrink (i : Basis R) (u : K) (hu : u ≠ 0) : Scale K := by
  classical
  exact ⟨fun a => if piv i a then 1 else u,fun a => by
    dsimp only; split; exact one_ne; exact hu⟩

noncomputable def curve (x : Plane R K) (i : Basis R) (u : K) : Plane R K := by
  classical
  exact if hu : u = 0 then axis K i else act (shrink i u hu) x

theorem curve_zero (x : Plane R K) (i) : curve x i 0 = axis K i := by simp [curve]

theorem curve_unit {u : K} (hu : u ≠ 0) (x : Plane R K) (i) :
    curve x i u = act (shrink i u hu) x := by simp [curve,hu]

theorem curve_one (x : Plane R K) (i) : curve x i 1 = x := by
  have e : shrink i (1 : K) one_ne = Scale.unity K := by
    classical
    simp [shrink,Scale.unity]
  rw [curve_unit one_ne,e,act_id]

theorem curve_active (h : Active x i) (t : K) : Active (curve x i t) i := by
  by_cases e : t = 0
  · subst t; rw [curve_zero]; exact (axis_chart _ _).2 rfl
  rw [curve_unit e,active_act]
  exact h

theorem norm_unused (h : Active x i) {a} (ha : ¬ piv i a) : normalized x i a = fun _ => 0 := by
  apply h.inj (norm_spec h a).1 x.linear.zero
  intro t ht
  rw [(norm_spec h a).2 t ht]
  exact if_neg (by intro e; subst t; contradiction)

theorem norm_curve (h : Active x i) (a b) (hb : ¬ piv i b) (t : K) :
    normalized (curve x i t) i a b = t * normalized x i a b := by
  classical
  by_cases z : t = 0
  · subst t
    rw [curve_zero,zero_mul]
    exact (norm_spec ((axis_chart (K := K) i i).2 rfl) a).1 b hb
  by_cases ha : piv i a
  · rw [curve_unit z,norm_act _ h]
    have one : (1 : K)⁻¹ = 1 := by simpa using inv_mul (1 : K) one_ne
    simp [shrink,ha,hb,one]
  rw [norm_unused (curve_active h t) ha,norm_unused h ha]
  simp

theorem plot_curve (h : Active x i) : Plot (lineSeeds (fun t : K => t)) (curve x i) := by
  intro t
  refine ⟨i,Near.all (curve_active h),?_⟩
  intro a b
  by_cases hb : piv i b
  · exact (Local.const (unit K a b)).congr
      (Near.all fun u => ((norm_spec (curve_active h u) a).2 _ hb).symm)
  have v : Polynomial (lineSeeds (fun t : K => t)) (fun t => t) := .coord rfl
  exact ((v.localAt t).mul (Local.const (normalized x i a b))).congr
    (Near.all fun u => (norm_curve h a b hb u).symm)

theorem contract_hit {f : Plane R K → Plane Q K} (hf : Regular f) (h : Active x i)
    {j : Basis Q} (e : f (axis K i) = axis K j) :
    ∃ s : Scale K, Active (f (act s x)) j := by
  have p := hf (plot_curve h)
  have g := axis_hit p (a := 0) (i := j) (by rw [curve_zero,e])
  obtain ⟨t,nt,u⟩ := ((nonzero_generic K).meet g).exists
  have y := u t rfl
  rw [curve_unit nt] at y
  exact ⟨_,y⟩

theorem unique_axis {i j : Basis R} (e : axis K i = axis K j) : i = j := by
  have h := (axis_chart (K := K) i i).2 rfl
  rw [e] at h
  exact (axis_chart _ _).1 h

theorem axes_constant {z : K → Plane R K} (h : Plot (lineSeeds (fun t => t)) z)
    (onAxes : ∀ t, t ≠ 0 → ∃ i, z t = axis K i)
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : z a = z b := by
  obtain ⟨u,hu⟩ := onAxes a ha
  obtain ⟨v,hv⟩ := onAxes b hb
  obtain ⟨t,nt,p,q⟩ := ((nonzero_generic K).meet ((axis_hit h hu).meet (axis_hit h hv))).exists
  obtain ⟨k,hk⟩ := onAxes t nt
  have e := p t rfl
  have d := q t rfl
  rw [hk] at e d
  rw [hu,hv,(axis_chart k u).1 e,(axis_chart k v).1 d]

theorem constant_is_axis (h : Active x i)
    (same : ∀ c : K, c ≠ 0 → curve x i c = x) : x = axis K i := by
  obtain ⟨c,hc⟩ := infinite ([0,1] : List K)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  have nz' : c ≠ 0 := fun q => hc (.inl q)
  let s := shrink i c nz'
  have e : act s x = x := (curve_unit nz' x i).symm.trans (same c nz')
  apply eq_axis h
  intro u hu b nb
  have a : (act s x).row (mult s u) := ⟨_,hu,rfl⟩
  rw [e] at a
  have r : mult s u = u := by
    apply h.inj a hu
    intro t ht
    simp [mult,s,shrink,ht]
  have v := congrFun r b
  simp only [mult,s,shrink,if_neg nb] at v
  apply Classical.byContradiction
  intro q
  exact hc (.inr (cancel_mul q (by rw [times,v,mul_one])))

end Richardson.Rows
#print axioms Richardson.Rows.plot_curve
#print axioms Richardson.Rows.contract_hit
