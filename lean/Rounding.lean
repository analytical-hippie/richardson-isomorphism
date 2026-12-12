import Prefix

namespace Richardson.Bounds
variable {D E : Band} {t : Nat} {r : Rename D E}

def bump (a b t : Nat) : Int := (if a < t then 1 else 0) - (if b < t then 1 else 0)

theorem step_bump (a b i : Nat) : step (bump a b) i =
    (if i = a then 1 else 0) - (if i = b then 1 else 0) := by
  have h (k : Nat) : (if k < i+1 then (1:Int) else 0) - (if k < i then 1 else 0) =
      if i = k then 1 else 0 := by split <;> split <;> split <;> omega
  have := h a
  have := h b
  unfold step bump
  omega

def Triple (D : Band) (x : Path) :=
  x 0 = 0 ∧ (∀ i, i < D.n → 0 ≤ step x i ∧ step x i ≤ 3) ∧
  ∀ i, i ≤ D.n → 3 * D.lo i ≤ x i ∧ x i ≤ 3 * D.hi i

theorem round_three {x} (h : Triple D x) :
    ∃ a b c, Trace D a ∧ Trace D b ∧ Trace D c ∧
      ∀ i, step x i = step a i + step b i + step c i := by
  let y := fun (k : Int) (i : Nat) => (x i + k) / 3
  have ok (k : Int) (l : 0 ≤ k) (u : k ≤ 2) : Trace D (y k) := by
    constructor
    · unfold y; rw [h.1]; omega
    · intro i hi
      have a := h.2.1 i hi
      unfold step at a ⊢
      unfold y
      omega
    · intro i hi
      have a := h.2.2 i hi
      unfold y
      omega
  refine ⟨y 0,y 1,y 2,ok _ (by omega) (by omega),ok _ (by omega) (by omega),
    ok _ (by omega) (by omega),?_⟩
  have eq (i) : x i = y 0 i + y 1 i + y 2 i := by unfold y; omega
  intro i
  have := eq i
  have := eq (i+1)
  unfold step
  omega

/-- A triple of maximal words cannot be improved by moving a single
aggregated unit from the suffix to the prefix, even after relabelling. -/
theorem cannot_raise (r : Rename D E) (ht : t ≤ D.n) {x y z u v w : Path}
    (hx : x t = D.hi t) (hy : y t = D.hi t) (hz : z t = D.hi t)
    (sx : x 0 = 0) (sy : y 0 = 0) (sz : z 0 = 0)
    (mx : ∀ i, i < D.n → step u (perm r i) = step x i)
    (my : ∀ i, i < D.n → step v (perm r i) = step y i)
    (mz : ∀ i, i < D.n → step w (perm r i) = step z i)
    {a b} (ha : a < t) (hb : t ≤ b) (bn : b < D.n)
    (h : Triple E (fun j => u j + v j + w j + bump (perm r a) (perm r b) j)) : False := by
  obtain ⟨i,j,k,hi,hj,hk,he⟩ := round_three h
  obtain ⟨i',hi',ei⟩ := maps r.inv hi
  obtain ⟨j',hj',ej⟩ := maps r.inv hj
  obtain ⟨k',hk',ek⟩ := maps r.inv hk
  have inv (l) (hl : l < D.n) : perm r.inv (perm r l) = l := ext_inv r.toBij hl
  have inj (l m) (hl : l < D.n) (hm : m < D.n) :
      perm r l = perm r m ↔ l = m :=
    ⟨fun e => by rw [← inv l hl,e,inv m hm],fun e => by rw [e]⟩
  have steps (l) (hl : l < t) :
      step (fun n => x n + y n + z n + bump a b n) l =
      step (fun n => i' n + j' n + k' n) l := by
    have ln : l < D.n := by omega
    have pl : perm r l < E.n := ext_lt r.toBij ln
    have q := he (perm r l)
    have e1 := ei _ pl
    have e2 := ej _ pl
    have e3 := ek _ pl
    rw [inv l ln] at e1 e2 e3
    have b1 := step_bump (perm r a) (perm r b) (perm r l)
    simp only [inj l a ln (by omega),inj l b ln bn] at b1
    have b2 := step_bump a b l
    have := mx l ln
    have := my l ln
    have := mz l ln
    simp only [step] at *
    omega
  have eq := sum_eq steps
  rw [telescope,telescope] at eq
  have a1 := (hi'.bound t ht).2
  have a2 := (hj'.bound t ht).2
  have a3 := (hk'.bound t ht).2
  simp only [hi'.start,hj'.start,hk'.start,bump,if_pos ha,if_neg (show ¬ b < t by omega),
    Nat.not_lt_zero,if_false] at eq
  omega

theorem make_triple {u v w : Path} (hu : Trace E u) (hv : Trace E v) (hw : Trace E w)
    {j k m : Nat} (adj : (j+1 = m ∧ k = m) ∨ (k+1 = m ∧ j = m))
    (uj : step u j = 0) (vk : step v k = 1)
    (slack : (j < k → w m < E.hi m) ∧ (k < j → E.lo m < w m)) :
    Triple E (fun i => u i + v i + w i + bump j k i) := by
  refine ⟨by simp [hu.start,hv.start,hw.start,bump],?_,?_⟩
  · intro i hi
    have a := hu.bit i hi
    have b := hv.bit i hi
    have c := hw.bit i hi
    have d := step_bump j k i
    have ej : i = j → step u i = 0 := fun h => h.symm ▸ uj
    have ek : i = k → step v i = 1 := fun h => h.symm ▸ vk
    simp only [step] at a b c d ej ek ⊢
    split at d <;> split at d <;> omega
  · intro i hi
    have a := hu.bound i hi
    have b := hv.bound i hi
    have c := hw.bound i hi
    dsimp only
    by_cases eq : i = m
    · subst i
      unfold bump
      split <;> split <;> omega
    have z : bump j k i = 0 := by unfold bump; split <;> split <;> omega
    rw [z]
    omega

end Richardson.Bounds
#print axioms Richardson.Bounds.cannot_raise
