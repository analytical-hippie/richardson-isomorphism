import Atlas

/-!
Elementary finite-coordinate linear algebra. Independence means that
arbitrary values on the specified coordinates extend to a vector in U.
No dimension, determinant or matroid oracle is assumed.
-/
namespace Richardson.Rows
open Field
attribute [local simp] Field.add_zero Field.one_mul Field.neg_add
variable {K : Type} [Field K] {U : Space K} {I S : Mask} {n : Nat}

def Independent (U : Space K) (S : Mask) :=
  ∀ z : Vec K, ∃ u, U u ∧ ∀ i, S i → u i = z i

def Padded (U : Space K) (n : Nat) :=
  ∀ u, U u → ∀ t, n ≤ t → u t = 0

theorem independent_bound (pad : Padded U n) (free : Independent U S)
    {i} (si : S i) : i < n := by
  by_cases e : n ≤ i
  · obtain ⟨w,hw,q⟩ := free (fun _ => 1)
    exact False.elim (one_ne ((q _ si).symm.trans (pad w hw i e)))
  omega

noncomputable def mark (S : Mask) (i : Nat) : Int := by
  classical
  exact if S i then 1 else 0

noncomputable def count (S : Mask) := Bounds.sum (mark S)

theorem mark_iff (S : Mask) (i) : mark S i = 1 ↔ S i := by
  classical
  by_cases h : S i <;> simp [mark,h]

theorem count_mono (e : ∀ i, I i → S i) (n) : count I n ≤ count S n := by
  classical
  unfold count
  induction n with
  | zero => simp [Bounds.sum]
  | succ n ih =>
    rw [Bounds.sum,Bounds.sum]
    have h : mark I n ≤ mark S n := by
      unfold mark
      by_cases a : I n
      · simp [a,e n a]
      · by_cases b : S n <;> simp [a,b]
    omega

theorem count_replace {a b} (ia : I a) (nb : ¬ I b) (an : a < n) (bn : b < n) :
    count (replace I a b) n = count I n := by
  classical
  have ab : a ≠ b := by intro h; subst a; contradiction
  have eq : mark (replace I a b) = fun t =>
      mark I t + ((if t = a then (-1 : Int) else 0) + (if t = b then (1 : Int) else 0)) := by
    funext t
    by_cases ha : t = a
    · subst t; simp [mark,replace,ia,ab]
    by_cases hb : t = b
    · subst t; simp [mark,replace,nb,Ne.symm ab]
    simp [mark,replace,ha,hb]
  unfold count
  rw [eq,Bounds.sum_add,Bounds.sum_add,Bounds.single,Bounds.single,if_pos an,if_pos bn]
  omega

/-- If u is nonzero at b, some normalized row indexed by a nonzero
coordinate of u is also nonzero at b. Eliminate coordinates in order. -/
theorem detect (lin : Linear U) (pad : Padded U n) (h : Frame U I)
    {u} (hu : U u) {b} (ub : u b ≠ 0) :
    ∃ a, I a ∧ u a ≠ 0 ∧ ∃ w, U w ∧ (∀ t, I t → w t = unit K a t) ∧ w b ≠ 0 := by
  apply Classical.byContradiction
  intro none
  have kill (m : Nat) : ∃ v, U v ∧ v b = u b ∧
      ∀ i, I i → (i < m → v i = 0) ∧ (m ≤ i → v i = u i) := by
    induction m with
    | zero => exact ⟨u,hu,rfl,fun _ _ => ⟨fun q => by omega,fun _ => rfl⟩⟩
    | succ m ih =>
      obtain ⟨v,hv,eq,e⟩ := ih
      by_cases good : I m ∧ u m ≠ 0
      · obtain ⟨w,hw,z⟩ := h.onto (unit K m)
        have wb : w b = 0 :=
          Classical.byContradiction fun q => none ⟨m,good.1,good.2,w,hw,z,q⟩
        refine ⟨_,lin.combine hv hw (-(v m)),by simp [wb,eq],?_⟩
        intro i hi
        have r := e _ hi
        by_cases a : i = m
        · subst i; simp [z m hi,unit]; intro q; omega
        have zz : w i = 0 := by rw [z i hi]; simp [unit,a]
        simp only [zz,mul_zero,add_zero]
        exact ⟨fun l => r.1 (by omega),fun l => r.2 (by omega)⟩
      refine ⟨v,hv,eq,?_⟩
      intro i hi
      refine ⟨?_,fun e' => (e i hi).2 (by omega)⟩
      intro l
      by_cases a : i = m
      · subst i
        rw [(e m hi).2 (Nat.le_refl _)]
        exact Classical.byContradiction (fun q => good ⟨hi,q⟩)
      exact (e i hi).1 (by omega)
  obtain ⟨v,hv,eq,e⟩ := kill n
  have zero := h.inj hv lin.zero (fun i hi => (e i hi).1 (independent_bound pad h.onto hi))
  rw [zero] at eq
  exact ub eq.symm

theorem extend_free (lin : Linear U) (pad : Padded U n)
    (h : Frame U I) (free : Independent U S) :
    ∃ J, Frame U J ∧ count J n = count I n ∧ ∀ i, S i → J i := by
  have aux (m : Nat) : ∃ J, Frame U J ∧ count J n = count I n ∧ ∀ i, i < m → S i → J i := by
    induction m with
    | zero => exact ⟨I,h,rfl,fun _ q => by omega⟩
    | succ m ih =>
      obtain ⟨J,hj,c,old⟩ := ih
      by_cases need : S m ∧ ¬ J m
      · obtain ⟨u,hu,z⟩ := free (unit K m)
        have um : u m ≠ 0 := by rw [z m need.1]; simp [unit,one_ne]
        obtain ⟨a,ja,ua,w,hw,e,wm⟩ := detect lin pad hj hu um
        have na : ¬ S a := by
          intro sa
          have ne : a ≠ m := by intro q; subst a; exact need.2 ja
          exact ua (by rw [z a sa]; simp [unit,ne])
        have an := independent_bound pad hj.onto ja
        have mn := independent_bound pad free need.1
        refine ⟨_,pivot lin hj hw e ja wm,(count_replace ja need.2 an mn).trans c,?_⟩
        intro i hi si
        by_cases e' : i = m
        · exact .inr e'
        exact .inl ⟨old _ (by omega) si,fun q => na (q ▸ si)⟩
      refine ⟨J,hj,c,?_⟩
      intro i hi si
      by_cases e : i = m
      · subst i; exact Classical.byContradiction fun q => need ⟨si,q⟩
      exact old _ (by omega) si
  obtain ⟨J,hj,c,e⟩ := aux n
  exact ⟨J,hj,c,fun i si => e i (independent_bound pad free si) si⟩

theorem frame_size (lin : Linear U) (pad : Padded U n) (h : Frame U I) (g : Frame U S) :
    count S n = count I n := by
  have upper {A B} (a : Frame U A) (b : Frame U B) : count A n ≤ count B n := by
    obtain ⟨J,_,e,f⟩ := extend_free lin pad b a.onto
    rw [← e]
    exact count_mono f _
  exact Int.le_antisymm (upper g h) (upper h g)

def RankLE (U : Space K) (n : Nat) (D : Mask) (r : Int) :=
  ∀ S, (∀ i, S i → D i) → Independent U S → count S n ≤ r

end Richardson.Rows
#print axioms Richardson.Rows.extend_free
#print axioms Richardson.Rows.frame_size
