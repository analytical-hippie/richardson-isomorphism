import Deformation
noncomputable section
namespace Richardson.Rows
attribute [local instance] ofMathlib
variable {K : Type} [_root_.Field K] [Infinite K] {R : Corridor} {i j k : Basis R} {a b : ℕ}

omit [_root_.Field K] [Infinite K] in
theorem almost_all {I : Type} [Finite I] {P : I → K → Prop} (h : ∀ i, Almost (P i)) :
    Almost (fun t => ∀ i, P i t) := by
  classical
  letI := Fintype.ofFinite I
  suffices ∀ l : Finset I, Almost (fun t => ∀ i ∈ l, P i t) by
    exact (this Finset.univ).mono fun _ u i => u i (Finset.mem_univ _)
  intro l
  induction l using Finset.induction_on with
  | empty => exact ⟨[],by simp⟩
  | insert i l _ ih =>
    exact ((h i).meet ih).mono (by intro t ht; simpa using ht)

theorem sparse_support (w : Swap i j a b) {x : Plane R K} (h : Active x i) (hk : Active x k)
    (sp : ∀ c d, piv i c → ¬ piv i d → c ≠ a ∨ d ≠ b → normalized x i c d = 0) :
    k = i ∨ k = j := by
  have diff (d : ℕ) (kd : piv k d) (nd : ¬ piv i d) : d = b ∧ ¬ piv k a := by
    obtain ⟨u,hu,eu⟩ := hk.onto (unit K d)
    have du : u d ≠ 0 := by rw [eu d kd]; simp [unit]
    obtain ⟨c,ic,uc,v,hv,ev,vd⟩ := detect x.linear x.padded h hu du
    have eq := h.inj hv (norm_spec h c).1 (fun t ht => (ev t ht).trans ((norm_spec h c).2 t ht).symm)
    rw [eq] at vd
    have ca : c = a := Classical.byContradiction fun n => vd (sp c d ic nd (.inl n))
    have db : d = b := Classical.byContradiction fun n => vd (sp c d ic nd (.inr n))
    refine ⟨db,fun ka => uc ?_⟩
    have ne : a ≠ d := by intro z; exact nd (z ▸ (show piv i a from w.xa))
    rw [ca,eu a ka]; exact if_neg ne
  by_cases ka : piv k a
  · exact .inl (piv_inj (fun t ht => Classical.byContradiction fun n => (diff t ht n).2 ka))
  right
  apply piv_inj
  intro t kt
  rw [← swap_mask w]
  by_cases it : piv i t
  · exact .inl ⟨it,fun e => ka (e ▸ kt)⟩
  exact .inr (diff t kt it).1

theorem Pencil.support [IsAlgClosed K] {x y : K × K → Plane R K} {w : Swap i j a b}
    (h : Pencil w x y) (s : K) (e : Almost (fun t => Active (x (t,s)) k)) : k = i ∨ k = j := by
  let P := fun z : Entries R => fun t : K =>
    piv i z.1.val → ¬ piv i z.2.val → z.1.val ≠ a ∨ z.2.val ≠ b →
      entry x i z.1.val z.2.val (t,s) = 0
  have u (z) : Almost (P z) := by
    by_cases q : piv i z.1.val ∧ ¬ piv i z.2.val ∧ (z.1.val ≠ a ∨ z.2.val ≠ b)
    · exact (h.off _ _ q.1 q.2.1 q.2.2 s).mono (fun _ k _ _ _ => k)
    exact ⟨[],fun _ _ r l o => False.elim (q ⟨r,l,o⟩)⟩
  obtain ⟨t,ht,m,l⟩ := (e.meet ((almost_near ((pullV s 0).near (h.left s).1)).meet
    (almost_all u))).exists
  apply sparse_support w m ht
  intro c d ic nd off
  by_cases r : d < R.n
  · exact l (⟨c,within ic⟩,⟨d,r⟩) ic nd off
  exact outside_data m c d (fun y => r y.2)

variable (K)
theorem link_left (w : Swap i j a b) : Active (link K w) i :=
  bridge_frame w.xa (by simp [piv,w.xb])

theorem link_right (w : Swap i j a b) : Active (link K w) j := by
  have h := link_left K w
  have z := norm_spec h a
  have e : normalized (link K w) i a b = normalized (link K w) i a a := z.1.1
  have n : normalized (link K w) i a b ≠ 0 := by rw [e,z.2 _ w.xa]; simp [unit]
  exact change_active w.symm h n

theorem link_only (w : Swap i j a b) (l : Basis R) (h : Active (link K w) l) :
    l = i ∨ l = j := by
  rcases bridge_only w h with e|e
  · exact .inl (piv_inj (fun _ a => e ▸ a))
  · exact .inr (piv_inj (fun _ a => e ▸ a))

variable {K}
theorem curve_only {z : Plane R K} (e : ∀ l, Active z l → l = i ∨ l = j) (s : K)
    (l : Basis R) (h : Active (curve z i s) l) : l = i ∨ l = j := by
  by_cases u : s = 0
  · subst s; rw [curve_zero] at h; exact .inl ((axis_chart _ _).mp h)
  rw [curve_unit u,active_act] at h
  exact e _ h

theorem link_param (w : Swap i j a b) (s : K) :
    normalized (curve (link K w) i s) i a b = s := by
  have h := link_left K w
  rw [norm_curve h a b (by simp [piv,w.xb])]
  have z := norm_spec h a
  rw [show normalized (link K w) i a b = normalized (link K w) i a a from z.1.1,z.2 _ w.xa]
  simp [unit]

theorem link_reciprocal (w : Swap i j a b) (s : K) (hs : s ≠ 0) :
    curve (link K w) i s = curve (link K w) j (Inv.inv s) := by
  classical
  rw [curve_unit hs,curve_unit (inv_ne_zero hs)]
  let r := shrink i s hs
  let t := shrink j (Inv.inv s) (inv_ne_zero hs)
  let P := fun u : Vec K => u b = s * u a ∧ ∀ d, ¬ piv i d → d ≠ b → u d = 0
  have uniq (u v : Vec K) (hu : P u) (hv : P v)
      (eq : ∀ d, piv i d → u d = v d) : u = v := by
    funext d
    by_cases db : d = b
    · subst d; rw [hu.1,hv.1,eq _ w.xa]
    by_cases di : piv i d
    · exact eq d di
    rw [hu.2 _ di db,hv.2 _ di db]
  have l : ∀ u, (act r (link K w)).row u → P u := by
    rintro _ ⟨v,hv,rfl⟩
    have nb : ¬ piv i b := by simp [piv,w.xb]
    exact ⟨by simp [mult,r,shrink,nb,show piv i a from w.xa,hv.1],
      fun d nd db => by simp [mult,hv.2 d nd db]⟩
  have m : ∀ u, (act t (link K w)).row u → P u := by
    rintro _ ⟨v,hv,rfl⟩
    have na : ¬ piv j a := by simp [piv,w.ya]
    exact ⟨by simp [mult,t,shrink,na,show piv j b from w.yb,hv.1,mul_inv_cancel_left₀ hs],
      fun d nd db => by simp [mult,hv.2 d nd db]⟩
  apply ext
  intro u
  constructor
  · intro hu
    obtain ⟨v,hv,eq⟩ := ((active_act t _ i).mpr (link_left K w)).onto u
    exact uniq v u (m v hv) (l u hu) eq ▸ hv
  · intro hu
    obtain ⟨v,hv,eq⟩ := ((active_act r _ i).mpr (link_left K w)).onto u
    exact uniq v u (l v hv) (m u hu) eq ▸ hv

end Richardson.Rows
#print axioms Richardson.Rows.Pencil.support
#print axioms Richardson.Rows.link_reciprocal
