import TraceSpace

noncomputable section
namespace Richardson.Specialize
open Filter Richardson.Rows
attribute [local instance] ofMathlib
variable {R : Corridor} {K : Type} [_root_.Field K] [Infinite K] {n : ℕ}

abbrev Planes (R : Corridor) := ∀ p, Plane R (F p)

theorem interval_limit (x : Planes R) (S : Mask)
    (h : Frame (shadow (fun p => (x p).row)) S) : ∃ i : Basis R, S = piv i := by
  have pad := fun p => (x p).padded
  have d := frame_descend pad (fun _ => independent_bound (shadow_pad pad) h.onto) h
  obtain ⟨p,hp⟩ := d.exists
  exact (x p).interval _ hp

def pt (x : Planes R) : Plane R ℂ where
  row := shadow (fun p => (x p).row)
  linear := shadow_linear (fun p => (x p).linear)
  padded := shadow_pad (fun p => (x p).padded)
  chart := by
    have h : ∀ᶠ p in D, ∃ i : Basis R, Active (x p) i := Eventually.of_forall (fun p => (x p).chart)
    obtain ⟨i,e⟩ := Ultrafilter.eventually_exists_iff.mp h
    exact ⟨i,frame_limit (fun _ => within) e⟩
  interval := interval_limit x

theorem pt_active (x : Planes R) (i : Basis R) :
    Active (pt x) i ↔ ∀ᶠ p in D, Active (x p) i :=
  ⟨frame_descend (fun p => (x p).padded) (fun _ => within),frame_limit (fun _ => within)⟩

theorem pt_norm {x : Planes R} {i : Basis R} (h : Active (pt x) i) (a b : ℕ) :
    normalized (pt x) i a b = lim (fun p => normalized (x p) i a b) := by
  let v : VSeq := fun p => normalized (x p) i a
  have e := (pt_active x i).mp h
  have hv : (pt x).row (vl v) := ⟨v,rfl,e.mono fun _ g => (norm_spec g a).1⟩
  apply congrFun (h.inj (norm_spec h a).1 hv _)
  intro t ht
  rw [(norm_spec h a).2 t ht]
  have g := (lim_eq (fun p => v p t) (fun p => unit (F p) a t)).mpr
    (e.mono fun _ g => (norm_spec g a).2 t ht)
  change unit ℂ a t = lim (fun p => v p t)
  rw [g]
  by_cases ta : t = a
  · simp only [unit,if_pos ta]; exact (map_one lim).symm
  simp only [unit,if_neg ta]; exact (map_zero lim).symm

theorem pt_eq {x y : Planes R} : pt x = pt y ↔ ∀ᶠ p in D, x p = y p := by
  constructor
  · intro e
    obtain ⟨i,h⟩ := (pt x).chart
    have k : Active (pt y) i := e ▸ h
    have eq : ∀ᶠ p in D, ∀ t : Entries R, dataAt (x p) i t = dataAt (y p) i t := by
      apply eventually_all.mpr
      intro t
      apply (lim_eq _ _).mp
      exact (pt_norm h _ _).symm.trans (by rw [e]; exact pt_norm k _ _)
    filter_upwards [(pt_active x i).mp h,(pt_active y i).mp k,eq] with p a b d
    exact data_inj a b (funext d)
  · intro e
    apply Rows.ext
    intro v
    constructor
    · rintro ⟨u,rfl,m⟩
      exact ⟨u,rfl,(m.and e).mono (fun p a => by change (y p).row _; rw [← a.2]; exact a.1)⟩
    · rintro ⟨u,rfl,m⟩
      exact ⟨u,rfl,(m.and e).mono (fun p a => by change (x p).row _; rw [a.2]; exact a.1)⟩

def generated (M : Fin n → Vec K) : Space K :=
  fun u => ∃ c : Fin n → K, ∀ j, u j = ∑ i, c i * M i j

theorem generated_linear (M : Fin n → Vec K) : Linear (generated M) := by
  constructor
  · exact ⟨fun _ => 0,fun j => by simp⟩
  · rintro u v ⟨c,hc⟩ ⟨d,hd⟩ r
    refine ⟨fun i => c i + r*d i,fun j => ?_⟩
    dsimp only
    simp only [hc,hd,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

theorem generated_pad (M : Fin n → Vec K) (h : ∀ i j, n ≤ j → M i j = 0) :
    Padded (generated M) n := by
  rintro u ⟨c,hc⟩ j hj
  rw [hc]
  exact Finset.sum_eq_zero fun i _ => by rw [h i j hj,Rows.mul_zero]

theorem generated_eq (x : Plane R K) {i : Basis R} (h : Active x i) :
    generated (n := R.n) (fun j => normalized x i j.val) = x.row := by
  have inside (c : Fin R.n → K) (s : Finset (Fin R.n)) :
      x.row (fun t => ∑ j ∈ s, c j * normalized x i j.val t) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using x.linear.zero
    | insert j s hj ih =>
      simp only [Finset.sum_insert hj,add_comm (c j * _) _]
      exact x.linear.combine ih (norm_spec h _).1 _
  funext u
  apply propext
  constructor
  · rintro ⟨c,hc⟩
    rw [funext hc]
    exact inside c _
  · intro hu
    refine ⟨fun j => u j.val,?_⟩
    apply congrFun
    apply h.inj hu (inside (fun j => u j.val) Finset.univ)
    intro t ht
    let k : Fin R.n := ⟨t,within ht⟩
    rw [Finset.sum_eq_single k]
    · simp [k,(norm_spec h t).2 t ht,unit]
    · intro l _ ne
      rw [(norm_spec h l.val).2 t ht,show unit K l.val t = 0 from
        if_neg (fun e => ne (Fin.ext e.symm)),Rows.mul_zero]
    · simp

theorem shadow_generated (M : ∀ p, Fin n → Vec (F p)) :
    shadow (fun p => generated (M p)) = generated (fun i => vl (fun p => M p i)) := by
  funext u
  apply propext
  constructor
  · rintro ⟨v,rfl,h⟩
    obtain ⟨c,hc⟩ := choose_seq (A := fun p => Fin n → F p)
      (P := fun p d => ∀ j, v p j = ∑ i, d i * M p i j) h
    refine ⟨fun i => lim (fun p => c p i),fun j => ?_⟩
    have g := (lim_eq (fun p => v p j) (∑ i, (fun p => c p i) * (fun p => M p i j))).mpr
      (hc.mono fun p k => by simpa only [Finset.sum_apply,Pi.mul_apply] using k j)
    simpa only [map_sum,map_mul] using g
  · rintro ⟨c,hc⟩
    choose d hd using fun i => onto (c i)
    refine ⟨fun p j => ∑ i, d i p * M p i j,?_,Eventually.of_forall fun p =>
      ⟨fun i => d i p,fun _ => rfl⟩⟩
    funext j
    rw [hc]
    have g := map_sum lim (fun i => d i * (fun p => M p i j)) Finset.univ
    simp only [map_mul,hd] at g
    refine Eq.trans ?_ g
    exact (lim_eq _ _).mpr (Eventually.of_forall fun p => by simp [Finset.sum_apply])

abbrev Masks (n : ℕ) := {S : Mask // ∀ i, S i → i < n}

instance mask_finite (n : ℕ) : Finite (Masks n) := by
  classical
  let f := fun S : Masks n => fun i : Fin n => decide (S.val i.val)
  refine Finite.of_injective f ?_
  intro S T h
  apply Subtype.ext
  funext i
  by_cases e : i < n
  · have a := congrFun h ⟨i,e⟩
    simpa [f] using a
  exact propext ⟨fun k => False.elim (e (S.property _ k)),fun k => False.elim (e (T.property _ k))⟩

theorem descend_plane (x : Plane R ℂ) (X : SSeq) (h : shadow X = x.row)
    (lin : ∀ p, Linear (X p)) (pad : ∀ p, Padded (X p) R.n) :
    ∃ y : Planes R, pt y = x := by
  classical
  obtain ⟨i,hi⟩ := x.chart
  have fi := frame_descend (S := piv i) pad (fun _ => within) (by rw [h]; exact hi)
  have g : ∀ᶠ p in D, ∀ S : Masks R.n, Frame (X p) S.val → ∃ j : Basis R, S.val = piv j := by
    apply eventually_all.mpr
    intro S
    rcases either (fun p => Frame (X p) S.val) with a|a
    · have e := frame_limit S.property a
      rw [h] at e
      exact Eventually.of_forall fun _ _ => x.interval _ e
    exact a.mono fun _ z k => False.elim (z k)
  letI : ∀ p, Nonempty (Plane R (F p)) := fun p => ⟨axis (F p) i⟩
  have ok : ∀ᶠ p in D, ∃ y : Plane R (F p), y.row = X p := by
    filter_upwards [fi,g] with p r s
    exact ⟨⟨X p,lin p,pad p,⟨i,r⟩,fun S fr =>
      s ⟨S,fun _ => independent_bound (pad p) fr.onto⟩ fr⟩,rfl⟩
  obtain ⟨y,hy⟩ := choose_seq ok
  refine ⟨y,?_⟩
  apply Rows.ext
  intro u
  rw [← h]
  constructor
  · rintro ⟨v,rfl,a⟩
    exact ⟨v,rfl,(a.and hy).mono fun p r => by rw [← r.2]; exact r.1⟩
  · rintro ⟨v,rfl,a⟩
    exact ⟨v,rfl,(a.and hy).mono fun p r => by change (y p).row _; rw [r.2]; exact r.1⟩

theorem lift_plane (x : Plane R ℂ) : ∃ y : Planes R, pt y = x := by
  obtain ⟨i,hi⟩ := x.chart
  choose m hm using fun (j : Fin R.n) t => onto (normalized x i j.val t)
  let M := fun p (j : Fin R.n) (t : ℕ) => if t < R.n then m j t p else 0
  have eq (j : Fin R.n) : vl (fun p => M p j) = normalized x i j.val := by
    funext t
    unfold vl M
    by_cases l : t < R.n
    · simp only [if_pos l]; exact hm _ _
    simp only [if_neg l,x.padded _ (norm_spec hi j.val).1 t (Nat.le_of_not_lt l)]
    exact map_zero lim
  refine descend_plane x (fun p => generated (M p)) ?_ (fun p => generated_linear _)
    (fun p => generated_pad _ (fun _ t h => if_neg (Nat.not_lt_of_le h)))
  rw [shadow_generated]
  simp only [eq]
  exact generated_eq x hi

end Richardson.Specialize
#print axioms Richardson.Specialize.lift_plane
