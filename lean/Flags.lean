import Rank
import Conjecture15

/-!
Incidence model for the two opposite flags. Prefix and suffix ranks
are measured by free coordinate subsets. Every equivalence below is
proved for arbitrary finite widths and ranks.
-/
namespace Richardson.Rows
variable {K : Type} [Field K] {R Q : Corridor} {U : Space K} {n t : Nat}
  {S : Mask}

def Grass (n : Nat) (k : Int) (U : Space K) :=
  Linear U ∧ Padded U n ∧ ∃ I, Frame U I ∧ count I n = k

def Flags (R : Corridor) (U : Space K) :=
  ∀ t, t ≤ R.n →
    RankLE U R.n (fun i => i < t) (R.hi t) ∧
    RankLE U R.n (fun i => t ≤ i) (R.k - R.lo t)

def RichardsonPoint (R : Corridor) (U : Space K) := Grass R.n R.k U ∧ Flags R U

theorem count_step (S : Mask) (t) : step (count S) t = mark S t := by
  unfold step count
  rw [Bounds.sum]
  omega

theorem count_piv (i : Basis R) : count (piv i) = i.val := by
  have eq : mark (piv i) = step i.val := by
    funext t
    have h := i.property.1.bit t
    by_cases e : step i.val t = 1
    · simp [mark,piv,bit,e]
    · have a : step i.val t = 0 := by omega
      simp [mark,piv,bit,a]
  funext t
  unfold count
  rw [eq,Bounds.telescope,i.property.1.start]
  omega

theorem count_initial (S : Mask) (ht : t ≤ n) :
    count (fun a => S a ∧ a < t) n = count S t := by
  have e : mark (fun a => S a ∧ a < t) = fun a => if a < t then mark S a else 0 := by
    funext a
    by_cases h : a < t <;> by_cases z : S a <;> simp [mark,h,z]
  unfold count
  rw [e,Bounds.initial _ ht]

theorem count_tail (S : Mask) (ht : t ≤ n) :
    count (fun a => S a ∧ t ≤ a) n = count S n - count S t := by
  have e : mark (fun a => S a ∧ t ≤ a) = fun a => if t ≤ a then mark S a else 0 := by
    funext a
    by_cases h : t ≤ a <;> by_cases z : S a <;> simp [mark,h,z]
  unfold count
  rw [e,Bounds.terminal _ ht]

theorem frame_walk (pad : Padded U n) (h : Frame U S) :
    Walk n (count S n) (count S) := by
  constructor
  · rfl
  · intro r hr
    induction r with
    | zero => have : n = 0 := by omega
              subst n; rfl
    | succ r ih =>
      by_cases e : n = r+1
      · rw [e]
      have a : ¬ S r := fun k => by have := independent_bound pad h.onto k; omega
      have b := count_step S r
      have c : mark S r = 0 := by simp [mark,a]
      have d := ih (by omega)
      unfold step at b
      omega
  · intro j
    rw [count_step]
    unfold mark
    split <;> omega

theorem frame_allowed (v : Valid R) (h : RichardsonPoint R U) (f : Frame U S) :
    Allowed R (count S) := by
  obtain ⟨⟨lin,pad,I,base,k⟩,flags⟩ := h
  have size := (frame_size lin pad base f).trans k
  have walk := frame_walk pad f
  rw [size] at walk
  refine ⟨walk,?_⟩
  intro t
  by_cases ht : t ≤ R.n
  · obtain ⟨l,r⟩ := flags t ht
    have pre := l (fun a => S a ∧ a < t) (fun _ e => e.2) (by
      intro z
      obtain ⟨u,hu,a⟩ := f.onto z
      exact ⟨u,hu,fun i hi => a _ hi.1⟩)
    have post := r (fun a => S a ∧ t ≤ a) (fun _ e => e.2) (by
      intro z
      obtain ⟨u,hu,a⟩ := f.onto z
      exact ⟨u,hu,fun i hi => a _ hi.1⟩)
    rw [count_initial _ ht] at pre
    rw [count_tail _ ht] at post
    omega
  · have a : R.n ≤ t := by omega
    rw [v.lower.finish _ a,v.upper.finish _ a,walk.finish _ a]
    omega

def ofFlags (v : Valid R) (h : RichardsonPoint R U) : Plane R K where
  row := U
  linear := h.1.1
  padded := h.1.2.1
  chart := by
    obtain ⟨I,f,_⟩ := h.1.2.2
    let i : Basis R := ⟨count I,frame_allowed v h f⟩
    have e : piv i = I := by
      funext t
      change (step (count I) t = 1) = I t
      rw [count_step,propext (mark_iff _ _)]
    exact ⟨i,by rw [e]; exact f⟩
  interval S f := by
    refine ⟨⟨count S,frame_allowed v h f⟩,?_⟩
    funext t
    change S t = (step (count S) t = 1)
    rw [count_step,propext (mark_iff _ _)]

theorem toFlags (x : Plane R K) : RichardsonPoint R x.row := by
  obtain ⟨i,h⟩ := x.chart
  refine ⟨⟨x.linear,x.padded,piv i,h,?_⟩,?_⟩
  · rw [count_piv,i.property.1.finish _ (Nat.le_refl _)]
  intro t ht
  have extend (S) (free : Independent x.row S) : ∃ j : Basis R, ∀ a, S a → piv j a := by
    obtain ⟨J,f,_,e⟩ := extend_free x.linear x.padded h free
    obtain ⟨j,rfl⟩ := x.interval J f
    exact ⟨j,e⟩
  constructor
  · intro S pre free
    obtain ⟨j,e⟩ := extend S free
    have le := count_mono (I := S) (S := fun a => piv j a ∧ a < t)
      (fun a ha => ⟨e a ha,pre a ha⟩) R.n
    rw [count_initial _ ht,count_piv] at le
    exact Int.le_trans le (j.property.2 _).2
  · intro S post free
    obtain ⟨j,e⟩ := extend S free
    have le := count_mono (I := S) (S := fun a => piv j a ∧ t ≤ a)
      (fun a ha => ⟨e a ha,post a ha⟩) R.n
    rw [count_tail _ ht,count_piv,j.property.1.finish _ (Nat.le_refl _)] at le
    have := (j.property.2 t).1
    omega

theorem flags_iff (v : Valid R) (U : Space K) :
    RichardsonPoint R U ↔ ∃ x : Plane R K, x.row = U := by
  constructor
  · exact fun h => ⟨ofFlags v h,rfl⟩
  · rintro ⟨x,rfl⟩
    exact toFlags x

abbrev Locus (R : Corridor) (K : Type) [Field K] := {U : Space K // RichardsonPoint R U}

def atlas (K : Type) [Field K] (v : Valid R) : Bij (Locus R K) (Plane R K) where
  f x := ofFlags v x.property
  b x := ⟨x.row,toFlags x⟩
  left _ := rfl
  right _ := ext (fun _ => Iff.rfl)

end Richardson.Rows
#print axioms Richardson.Rows.flags_iff
