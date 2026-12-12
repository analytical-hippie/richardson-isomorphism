import ComplexLimit
import Coordinates

noncomputable section
namespace Richardson.Specialize
open Filter Richardson.Rows
attribute [local instance] ofMathlib

abbrev VSeq := ∀ p, Vec (F p)
abbrev SSeq := ∀ p, Space (F p)
def vl (v : VSeq) : Vec ℂ := fun j => lim (fun p => v p j)
def shadow (X : SSeq) : Space ℂ := fun x => ∃ v, vl v = x ∧ ∀ᶠ p in D, X p (v p)

theorem either (P : Idx → Prop) : (∀ᶠ p in D, P p) ∨ ∀ᶠ p in D, ¬ P p :=
  Ultrafilter.eventually_or.mp (Eventually.of_forall fun _ => Classical.em _)

theorem all_seq {A : Idx → Type} [∀ p, Nonempty (A p)] {P : ∀ p, A p → Prop}
    (h : ∀ u : ∀ p, A p, ∀ᶠ p in D, P p (u p)) : ∀ᶠ p in D, ∀ a, P p a := by
  classical
  choose v hv using fun p => show ∃ b, (∀ a, P p a) ∨ ¬ P p b from by
    by_cases k : ∀ a, P p a
    · exact ⟨Classical.arbitrary _,.inl k⟩
    obtain ⟨b,g⟩ := not_forall.mp k
    exact ⟨b,.inr g⟩
  exact (h v).mono fun p e => (hv p).resolve_right (not_not.mpr e)

theorem choose_seq {A : Idx → Type} [∀ p, Nonempty (A p)] {P : ∀ p, A p → Prop}
    (h : ∀ᶠ p in D, ∃ a, P p a) : ∃ v : ∀ p, A p, ∀ᶠ p in D, P p (v p) := by
  classical
  let v := fun p => if e : ∃ a, P p a then e.choose else Classical.arbitrary _
  exact ⟨v,h.mono fun p e => by simp only [v,dif_pos e]; exact e.choose_spec⟩

theorem ev_not {P : Idx → Prop} (h : ¬ ∀ᶠ p in D, P p) : ∀ᶠ p in D, ¬ P p :=
  (either P).resolve_left h

theorem lift_vec (x : Vec ℂ) : ∃ v, vl v = x := by
  choose v hv using fun t => onto (x t)
  exact ⟨fun p j => v j p,funext hv⟩

theorem vl_eq {u v : VSeq} (h : ∀ᶠ p in D, u p = v p) : vl u = vl v :=
  funext fun j => (lim_eq _ _).mpr (h.mono fun _ e => congrFun e j)

theorem vl_bound {n : ℕ} {u v : VSeq} {S : Mask} (b : ∀ i, S i → i < n)
    (h : ∀ i, S i → vl u i = vl v i) : ∀ᶠ p in D, ∀ i, S i → u p i = v p i := by
  have sub : {i | S i}.Finite := (Set.finite_Iio n).subset (fun i hi => b i hi)
  exact (eventually_all_finite sub).mpr (fun i hi => (lim_eq _ _).mp (h i hi))

theorem vl_agree {u v : VSeq} {S : Mask}
    (h : ∀ᶠ p in D, ∀ i, S i → u p i = v p i) :
    ∀ i, S i → vl u i = vl v i :=
  fun i hi => (lim_eq _ _).mpr (h.mono fun _ e => e i hi)

variable {X : SSeq} {n : ℕ} {S : Mask}

theorem vl_full (pad : ∀ p, Padded (X p) n) {u v : VSeq}
    (a : ∀ᶠ p in D, X p (u p)) (b : ∀ᶠ p in D, X p (v p)) (eq : vl u = vl v) :
    ∀ᶠ p in D, u p = v p := by
  have h := vl_bound (u := u) (v := v) (n := n) (S := fun i => i < n)
    (fun _ h => h) (fun i _ => congrFun eq i)
  filter_upwards [a,b,h] with p hu hv e
  funext i
  by_cases l : i < n
  · exact e i l
  rw [pad p _ hu i (Nat.le_of_not_lt l),pad p _ hv i (Nat.le_of_not_lt l)]

theorem shadow_pad (pad : ∀ p, Padded (X p) n) : Padded (shadow X) n := by
  rintro _ ⟨v,rfl,h⟩ i hi
  exact ((lim_eq _ 0).mpr (h.mono fun p k => pad p _ k i hi)).trans (map_zero _)

theorem shadow_linear (l : ∀ p, Linear (X p)) : Linear (shadow X) := by
  constructor
  · exact ⟨fun _ _ => 0,funext fun _ => map_zero lim,Eventually.of_forall fun p => (l p).zero⟩
  · rintro _ _ ⟨u,rfl,hu⟩ ⟨v,rfl,hv⟩ c
    obtain ⟨d,rfl⟩ := onto c
    refine ⟨fun p i => u p i + d p*v p i,?_,(hu.and hv).mono fun p k =>
      (l p).combine k.1 k.2 (d p)⟩
    funext i
    exact (map_add lim (fun p => u p i) (d * fun p => v p i)).trans
      (congrArg (fun z => vl u i + z) (map_mul _ _ _))

theorem frame_limit (b : ∀ i, S i → i < n) (h : ∀ᶠ p in D, Frame (X p) S) :
    Frame (shadow X) S := by
  constructor
  · rintro _ _ ⟨u,rfl,hu⟩ ⟨v,rfl,hv⟩ eq
    apply vl_eq
    filter_upwards [hu,hv,h,vl_bound b eq] with p a c k e
    exact k.inj a c e
  · intro z
    obtain ⟨v,rfl⟩ := lift_vec z
    have g : ∀ᶠ p in D, ∃ u, X p u ∧ ∀ i, S i → u i = v p i := h.mono fun p k => k.onto _
    obtain ⟨u,hu⟩ := choose_seq g
    exact ⟨_,⟨u,rfl,hu.mono fun _ k => k.1⟩,vl_agree (hu.mono fun _ k => k.2)⟩

theorem frame_descend (pad : ∀ p, Padded (X p) n) (b : ∀ i, S i → i < n)
    (h : Frame (shadow X) S) : ∀ᶠ p in D, Frame (X p) S := by
  have inj : ∀ᶠ p in D, ∀ u v, X p u → X p v → (∀ i, S i → u i = v i) → u = v := by
    apply all_seq
    intro u
    apply all_seq
    intro v
    rcases either (fun p => X p (u p) ∧ X p (v p) ∧ ∀ i, S i → u p i = v p i) with m|m
    · have a := m.mono fun _ k => k.1
      have c := m.mono fun _ k => k.2.1
      have eq := h.inj ⟨u,rfl,a⟩ ⟨v,rfl,c⟩ (vl_agree (m.mono fun _ k => k.2.2))
      exact (vl_full pad a c eq).mono fun _ k _ _ _ => k
    exact m.mono fun _ k a c e => False.elim (k ⟨a,c,e⟩)
  have sur : ∀ᶠ p in D, ∀ z : Vec (F p), ∃ u, X p u ∧ ∀ i, S i → u i = z i := by
    apply all_seq
    intro z
    obtain ⟨_,⟨u,rfl,a⟩,g⟩ := h.onto (vl z)
    exact (a.and (vl_bound b g)).mono fun p k => ⟨_,k⟩
  exact (inj.and sur).mono fun _ g => ⟨g.1 _ _,g.2⟩

end Richardson.Specialize
#print axioms Richardson.Specialize.frame_descend
