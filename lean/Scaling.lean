import PivotExchange

namespace Richardson.Rows
open Field
attribute [local simp] Field.add_zero Field.one_mul Field.neg_add
variable {K : Type} [Field K] {R : Corridor}

structure Scale (K : Type) [Field K] where
  val : Vec K
  good : ∀ i, val i ≠ 0

def Scale.unity (K : Type) [Field K] : Scale K := ⟨fun _ => 1,fun _ => one_ne⟩
def Scale.rev (s : Scale K) : Scale K := ⟨fun i => (s.val i)⁻¹,fun i => inv_nz (s.good i)⟩
def Scale.both (s r : Scale K) : Scale K :=
  ⟨fun i => s.val i * r.val i,fun i => nz (s.good i) (r.good i)⟩
def mult (s : Scale K) (u : Vec K) := fun i => s.val i * u i

theorem interchange (a b c : K) : a * (b * c) = b * (a * c) := by
  rw [← assoc,times a b,assoc]

theorem mult_inj (s : Scale K) {u v} (e : mult s u = mult s v) : u = v :=
  funext fun i => cancel_mul (s.good i) (congrFun e i)

def moved (s : Scale K) (U : Space K) : Space K := fun v => ∃ u, U u ∧ mult s u = v

theorem moved_linear (s : Scale K) {U} (lin : Linear U) : Linear (moved s U) := by
  refine ⟨⟨_, lin.zero,by funext i; simp [mult]⟩,?_⟩
  rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩ c
  refine ⟨_,lin.combine hu hv c,?_⟩
  funext i
  simp only [mult,distribute,interchange (s.val i) c]

theorem moved_frame (s : Scale K) (U : Space K) (S : Mask) :
    Frame (moved s U) S ↔ Frame U S := by
  constructor
  · intro h
    constructor
    · intro u v hu hv eq
      apply mult_inj s
      exact h.inj ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩ (fun i hi => by simp [mult,eq i hi])
    · intro z
      obtain ⟨_,⟨u,hu,rfl⟩,e⟩ := h.onto (mult s z)
      exact ⟨u,hu,fun i hi => cancel_mul (s.good i) (e _ hi)⟩
  · intro h
    constructor
    · rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩ e
      exact congrArg (mult s) (h.inj hu hv (fun i hi => cancel_mul (s.good i) (e i hi)))
    · intro z
      obtain ⟨u,hu,e⟩ := h.onto (mult s.rev z)
      refine ⟨_,⟨u,hu,rfl⟩,?_⟩
      intro i hi
      change s.val i * u i = _
      rw [e i hi]
      exact redo (s.good i) _

def act (s : Scale K) (x : Plane R K) : Plane R K where
  row := moved s x.row
  linear := moved_linear s x.linear
  padded := by
    rintro _ ⟨u,hu,rfl⟩ i hi
    simp [mult,x.padded u hu i hi]
  chart := by
    obtain ⟨i,h⟩ := x.chart
    exact ⟨i,(moved_frame _ _ _).2 h⟩
  interval S h := x.interval _ ((moved_frame _ _ _).1 h)

theorem active_act (s : Scale K) (x : Plane R K) (i) : Active (act s x) i ↔ Active x i :=
  moved_frame s x.row (piv i)

theorem act_id (x : Plane R K) : act (Scale.unity K) x = x := by
  apply ext
  intro u
  change (∃ v, x.row v ∧ mult (Scale.unity K) v = u) ↔ _
  have idm (v : Vec K) : mult (Scale.unity K) v = v := funext fun i => one_mul _
  simp [idm]

theorem act_comp (s r : Scale K) (x : Plane R K) : act s (act r x) = act (s.both r) x := by
  have eq (v) : mult s (mult r v) = mult (s.both r) v := by
    funext i; simp [mult,Scale.both,assoc]
  apply ext
  intro u
  constructor
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨v,hv,(eq v).symm⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨_,⟨v,hv,rfl⟩,eq v⟩

theorem act_inv (s : Scale K) (x : Plane R K) : act s.rev (act s x) = x := by
  have h : s.rev.both s = Scale.unity K := by
    have e : (s.rev.both s).val = (Scale.unity K).val := funext fun i => inv_mul _ (s.good i)
    exact (by cases s; simp [Scale.rev,Scale.both,Scale.unity,inv_mul] at e ⊢; exact e)
  rw [act_comp,h,act_id]

theorem norm_act (s : Scale K) {x : Plane R K} {i} (h : Active x i) (a b) :
    normalized (act s x) i a b = (s.val a)⁻¹ * (s.val b * normalized x i a b) := by
  obtain ⟨hu,eu⟩ := norm_spec h a
  have acth := (active_act s x i).2 h
  have e : normalized (act s x) i a = fun t =>
      (s.val a)⁻¹ * mult s (normalized x i a) t := by
    apply acth.inj (norm_spec acth a).1 ((act s x).linear.scale
      (u := mult s (normalized x i a)) ⟨_,hu,rfl⟩ _)
    intro t ht
    rw [(norm_spec acth a).2 t ht]
    by_cases eq : t = a
    · subst t
      simp only [mult,eu _ ht,undo (s.good _)]
    · simp [mult,eu _ ht,unit,eq]
  exact congrFun e b

theorem act_axis (s : Scale K) (i : Basis R) : act s (axis K i) = axis K i := by
  apply eq_axis ((active_act _ _ _).2 ((axis_chart i i).2 rfl))
  rintro _ ⟨u,hu,rfl⟩ t ht
  simp [mult,show u t = 0 from hu t ht]

def pin (b : Nat) (c : K) (hc : c ≠ 0) : Scale K :=
  ⟨fun i => if i = b then c else 1,fun i => by dsimp only; split; exact hc; exact one_ne⟩

theorem fixed (x : Plane R K) : (∀ s, act s x = x) ↔ ∃ i, x = axis K i := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := x.chart
    refine ⟨i,eq_axis hi ?_⟩
    intro u hu b hb
    obtain ⟨c,hc⟩ := infinite ([0,1] : List K)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    have z : c ≠ 0 := fun q => hc (.inl q)
    let s := pin b c z
    have hu' : x.row (mult s u) := by
      have a : (act s x).row (mult s u) := ⟨_,hu,rfl⟩
      rwa [h] at a
    have e : mult s u = u := by
      apply hi.inj hu' hu
      intro t ht
      have ne : t ≠ b := by intro eq; subst t; contradiction
      simp [mult,s,pin,ne]
    have eq := congrFun e b
    simp only [mult,s,pin,if_true] at eq
    apply Classical.byContradiction
    intro nz'
    exact hc (.inr (cancel_mul nz' (by rw [times,eq,mul_one])))
  · rintro ⟨i,rfl⟩ s
    exact act_axis s i

end Richardson.Rows
#print axioms Richardson.Rows.fixed
