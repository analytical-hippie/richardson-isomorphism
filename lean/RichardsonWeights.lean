import Std

/-!
# Column weights for an arbitrary interval of lattice paths

Lean 4.19.0, standard library only. Run: lean RichardsonWeights.lean
Positions are zero based. A path x records prefix counts: x t is the number
of selected columns strictly before t. The endpoints and the binary step
condition encode k-element subsets of {0,...,n-1}. All paths are constant
from n on. No fixed upper bound on n or k is used.

The main theorem is Richardson.diagonal_is_column_scaling. It assumes
abstract scalar character laws and a three-term identity on each
admissible exchange square. The result factors all diagonal actions
using the same column characters and one common character.

For endpoints A ≤ B in Gale order, use lo(t) = |B ∩ [0,t)| and
hi(t) = |A ∩ [0,t)|. The proof works for arbitrary lower and upper
profiles, even when the corridor is empty.

Read exchange_connected for the combinatorics, column_decomposition
for single-coordinate weights, three_terms for the cancellation
argument, and torus_column_weights for the vector version.

Scope: the algebraic-geometric derivation of OrbitRelations, conjugacy
of maximal tori and reconstruction of diagrams from orbit graphs are
outside this file. It does not assert an isomorphism theorem.
-/

namespace Richardson

abbrev Path := Nat → Int

def step (x : Path) (i : Nat) : Int := x (i+1) - x i

structure Walk (n : Nat) (k : Int) (x : Path) : Prop where
  start : x 0 = 0
  finish : ∀ t, n ≤ t → x t = k
  bit : ∀ i, 0 ≤ step x i ∧ step x i ≤ 1

structure Corridor where
  n : Nat
  k : Int
  lo : Path
  hi : Path

def Allowed (R : Corridor) (x : Path) : Prop :=
  Walk R.n R.k x ∧ ∀ t, R.lo t ≤ x t ∧ x t ≤ R.hi t

/-- Move a selected column at a to a vacant column at b, for a < b. -/
def shift (x : Path) (a b t : Nat) : Int :=
  x t - (if a < t ∧ t ≤ b then 1 else 0)

def swapAt (x : Path) (i : Nat) := shift x i (i+1)

theorem step_shift (x : Path) {a b : Nat} (h : a < b) (t : Nat) :
    step (shift x a b) t =
      step x t - (if t = a then 1 else 0) + (if t = b then 1 else 0) := by
  unfold step shift
  split <;> split <;> split <;> split <;> omega

theorem shift_walk {n a b : Nat} {k : Int} {x : Path}
    (hx : Walk n k x) (hab : a < b) (hb : b < n)
    (ha1 : step x a = 1) (hb0 : step x b = 0) : Walk n k (shift x a b) := by
  constructor
  · simp [shift, hx.start]
  · intro t ht
    simp [shift, hx.finish t ht, show ¬ t ≤ b by omega]
  · intro i
    rw [step_shift x hab]
    have := hx.bit i
    by_cases ia : i = a
    · subst i
      simp [ha1, Nat.ne_of_lt hab]
    by_cases ib : i = b
    · subst i
      simp [hb0, ia]
    simpa [ia, ib]

/-- A corridor with some step positions held fixed. This abstraction
covers both the full interval and the contexts of a given swap. -/
structure Family (n : Nat) (k : Int) (P : Path → Prop) (fixed : Nat → Prop) : Prop where
  walk : ∀ {x}, P x → Walk n k x
  agree : ∀ {x y}, P x → P y → ∀ i, fixed i → step x i = step y i
  close : ∀ {x y z}, P x → P y → Walk n k z →
    (∀ t, min (x t) (y t) ≤ z t ∧ z t ≤ max (x t) (y t)) →
    (∀ t, fixed t → step z t = step x t) → P z

variable {n : Nat} {k : Int} {P : Path → Prop} {fixed : Nat → Prop}
  {x y : Path}

theorem meet_mem (F : Family n k P fixed) (hx : P x) (hy : P y) :
    P (fun t => min (x t) (y t)) := by
  have X := F.walk hx
  have Y := F.walk hy
  apply F.close hx hy
  · constructor
    · simp [X.start, Y.start]
    · intro t ht
      simp [X.finish t ht, Y.finish t ht]
    · intro i
      have h := X.bit i
      have g := Y.bit i
      unfold step at *
      dsimp
      omega
  · intro t
    dsimp
    omega
  · intro t ht
    have he := F.agree hx hy t ht
    unfold step at *
    dsimp
    omega

private theorem first_nat {Q : Nat → Prop} {t : Nat} (h : Q t) :
    ∃ m, Q m ∧ ∀ j, j < m → ¬ Q j := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases ex : ∃ j, j < t ∧ Q j
    · obtain ⟨j, hj, hq⟩ := ex
      exact ih j hj hq
    · exact ⟨t, h, fun j hj hq => ex ⟨j, hj, hq⟩⟩

/-- A downward move between successive unfrozen columns. -/
structure Move (fixed : Nat → Prop) (x : Path) (a b : Nat) : Prop where
  lt : a < b
  left : ¬ fixed a
  right : ¬ fixed b
  gap : ∀ j, a < j → j < b → fixed j
  one : step x a = 1
  zero : step x b = 0

private theorem shrink (hx : Walk n k x) {a b : Nat}
    (hab : a < b) (ha : ¬ fixed a) (hb : ¬ fixed b)
    (ha1 : step x a = 1) (hb0 : step x b = 0) :
    ∃ i j, a ≤ i ∧ j ≤ b ∧ Move fixed x i j := by
  by_cases h : ∃ l, a < l ∧ l < b ∧ ¬ fixed l
  · obtain ⟨l, al, lb, hl⟩ := h
    have bits := hx.bit l
    by_cases hz : step x l = 0
    · obtain ⟨i,j,ai,jl,m⟩ := shrink hx al ha hl ha1 hz
      exact ⟨i,j,ai,by omega,m⟩
    · obtain ⟨i,j,li,jb,m⟩ := shrink hx lb hl hb (by omega) hb0
      exact ⟨i,j,by omega,jb,m⟩
  · refine ⟨a,b,Nat.le_refl _,Nat.le_refl _,hab,ha,hb,?_,ha1,hb0⟩
    intro j aj jb
    exact Classical.byContradiction fun hj => h ⟨j,aj,jb,hj⟩
termination_by b - a
decreasing_by all_goals omega


/-- In a positive excursion of x above y, the first step selects a
column and the last step leaves one vacant. Neither can be fixed. -/
theorem descent (F : Family n k P fixed) (hx : P x) (hy : P y)
    (le : ∀ t, y t ≤ x t) (ne : x ≠ y) :
    ∃ a b, Move fixed x a b ∧ b < n ∧ P (shift x a b) ∧
      ∀ t, y t ≤ shift x a b t := by
  have X := F.walk hx
  have Y := F.walk hy
  have existsGap : ∃ t, y t < x t := by
    apply Classical.byContradiction
    intro none
    apply ne
    funext t
    have h : ¬ y t < x t := fun h => none ⟨t,h⟩
    have := le t
    omega
  obtain ⟨t, ht⟩ := existsGap
  obtain ⟨u, hu, least⟩ := first_nat (Q := fun j => y j < x j) ht
  have pos : 0 < u := by
    have h := X.start
    have g := Y.start
    by_cases z : u = 0
    · subst u
      omega
    omega
  have un : u < n := by
    by_cases z : n ≤ u
    · have h := X.finish u z
      have g := Y.finish u z
      omega
    omega
  have endGap : u < n ∧ x n ≤ y n := by
    rw [X.finish n (Nat.le_refl _), Y.finish n (Nat.le_refl _)]
    omega
  obtain ⟨v, ⟨uv, hv⟩, stop⟩ :=
    first_nat (Q := fun j => u < j ∧ x j ≤ y j) endGap
  have vn : v ≤ n := by
    have h : ¬ n < v := fun q => stop n q endGap
    omega
  have gap : ∀ j, u ≤ j → j < v → y j < x j := by
    intro j uj jv
    have h := stop j jv
    by_cases h' : j = u
    · subst j
      exact hu
    omega
  have atStart := least (u-1) (by omega)
  have atEnd := gap (v-1) (by omega) (by omega)
  have startBits : step x (u-1) = 1 ∧ step y (u-1) = 0 := by
    have p := X.bit (u-1)
    have q := Y.bit (u-1)
    unfold step at *
    rw [Nat.sub_add_cancel pos] at p q ⊢
    omega
  have endBits : step x (v-1) = 0 ∧ step y (v-1) = 1 := by
    have p := X.bit (v-1)
    have q := Y.bit (v-1)
    unfold step at p q ⊢
    rw [Nat.sub_add_cancel (show 1 ≤ v by omega)] at p q ⊢
    omega
  have freeStart : ¬ fixed (u-1) := by
    intro h
    have := F.agree hx hy _ h
    omega
  have freeEnd : ¬ fixed (v-1) := by
    intro h
    have := F.agree hx hy _ h
    omega
  obtain ⟨a,b,ua,bv,m⟩ := shrink X (by omega) freeStart freeEnd startBits.1 endBits.1
  have bn : b < n := by omega
  have lower : ∀ j, y j ≤ shift x a b j := by
    intro j
    unfold shift
    split
    · have h := gap j (by omega) (by omega)
      omega
    · have := le j
      omega
  refine ⟨a,b,m,bn,?_,lower⟩
  apply F.close hx hy (shift_walk X m.lt bn m.one m.zero)
  · intro j
    have l := lower j
    have r : shift x a b j ≤ x j := by unfold shift; split <;> omega
    omega
  · intro j hj
    rw [step_shift x m.lt]
    have ja : j ≠ a := fun e => m.left (e ▸ hj)
    have jb : j ≠ b := fun e => m.right (e ▸ hj)
    simp [ja,jb]

private def area (x y : Path) : Nat → Nat
  | 0 => 0
  | t+1 => area x y t + (x (t+1) - y (t+1)).toNat

private theorem area_drop {a b : Nat} (hab : a < b)
    (lo : ∀ t, y t ≤ shift x a b t) (n : Nat) :
    area (shift x a b) y n ≤ area x y n ∧
      (a < n → area (shift x a b) y n < area x y n) := by
  induction n with
  | zero => simp [area]
  | succ t ih =>
    have l := lo (t+1)
    rw [area, area]
    unfold shift at l
    by_cases inside : a < t+1 ∧ t+1 ≤ b
    · simp only [shift,if_pos inside] at *
      omega
    · have h : shift x a b (t+1) = x (t+1) := by simp [shift,inside]
      rw [h]
      omega

private theorem comparable {α : Type} {x y : Path} (F : Family n k P fixed) (f : Path → α)
    (localEq : ∀ z a b, P z → Move fixed z a b → b < n →
      P (shift z a b) → f z = f (shift z a b))
    (hx : P x) (hy : P y) (le : ∀ t, y t ≤ x t) : f x = f y := by
  by_cases eq : x = y
  · rw [eq]
  obtain ⟨a,b,m,bn,hz,lo⟩ := descent F hx hy le eq
  have lt := (area_drop m.lt lo n).2 (Nat.lt_trans m.lt bn)
  exact (localEq x a b hx m bn hz).trans (comparable F f localEq hz hy lo)
termination_by area x y n

/-- A function constant on all successive free exchanges is constant
on the family. This is the connectedness statement in elimination form. -/
theorem exchange_connected {α : Type} (F : Family n k P fixed) (f : Path → α)
    (localEq : ∀ z a b, P z → Move fixed z a b → b < n →
      P (shift z a b) → f z = f (shift z a b))
    (hx : P x) (hy : P y) : f x = f y := by
  have hm := meet_mem F hx hy
  have h1 := comparable F f localEq hx hm (by intro t; omega)
  have h2 := comparable F f localEq hy hm (by intro t; omega)
  exact h1.trans h2.symm


variable {R : Corridor} {i : Nat}

def Context (R : Corridor) (i : Nat) (x : Path) : Prop :=
  Allowed R x ∧ Allowed R (swapAt x i)

def locked (i t : Nat) : Prop := t = i ∨ t = i+1

theorem context_bits (h : Context R i x) :
    step x i = 1 ∧ step x (i+1) = 0 ∧ i+1 < R.n := by
  have hi := h.1.1.bit i
  have hj := h.1.1.bit (i+1)
  have a := h.2.1.bit i
  have b := h.2.1.bit (i+1)
  unfold swapAt at a b
  rw [step_shift x (Nat.lt_succ_self i)] at a b
  simp at a b
  have hn : i+1 < R.n := by
    by_cases le : R.n ≤ i+1
    · have e := h.2.1.finish (i+1) le
      have e' := h.1.1.finish (i+1) le
      simp [swapAt,shift] at e
      omega
    omega
  omega

theorem allowed_family (R : Corridor) :
    Family R.n R.k (Allowed R) (fun _ => False) where
  walk h := h.1
  agree _ _ _ h := False.elim h
  close := by
    intro x y z hx hy hz between _
    refine ⟨hz, fun t => ?_⟩
    have h := hx.2 t
    have g := hy.2 t
    have e := between t
    omega

theorem context_family (R : Corridor) (i : Nat) :
    Family R.n R.k (Context R i) (locked i) where
  walk h := h.1.1
  agree := by
    intro x y hx hy t ht
    obtain ⟨a,b,_⟩ := context_bits hx
    obtain ⟨c,d,_⟩ := context_bits hy
    rcases ht with rfl | rfl <;> omega
  close := by
    intro x y z hx hy hz between agree
    obtain ⟨a,b,bound⟩ := context_bits hx
    have zi := (agree i (Or.inl rfl)).trans a
    have zj := (agree (i+1) (Or.inr rfl)).trans b
    constructor
    · exact (allowed_family R).close hx.1 hy.1 hz between (by simp)
    · refine ⟨shift_walk hz (Nat.lt_succ_self i) bound zi zj, fun t => ?_⟩
      have u := hx.2.2 t
      have v := hy.2.2 t
      have w := between t
      unfold swapAt shift at u v ⊢
      split <;> split at u <;> split at v <;> omega

/-- The weight identity on a single exchange square. The starting basis
x and its a → b exchange must both allow the adjacent i → i+1 swap. -/
def Squares (R : Corridor) (w : Path → Int) : Prop :=
  ∀ (x : Path) (i a b : Nat), a < b → b < R.n →
    ¬ locked i a → ¬ locked i b → step x a = 1 → step x b = 0 →
    Context R i x → Context R i (shift x a b) →
    w x + w (swapAt (shift x a b) i) = w (swapAt x i) + w (shift x a b)

/-- Lemma 1 in the manuscript. This conclusion includes all contexts,
even when the moving column changes its position in the ordered subset. -/
theorem increment_independent {w : Path → Int} (sq : Squares R w)
    (hx : Context R i x) (hy : Context R i y) :
    w (swapAt x i) - w x = w (swapAt y i) - w y := by
  apply exchange_connected (context_family R i) (fun z => w (swapAt z i) - w z) _ hx hy
  intro z a b hz m bn ht
  have eq := sq z i a b m.lt bn m.left m.right m.one m.zero hz ht
  dsimp
  omega

theorem increments {w : Path → Int} (sq : Squares R w) :
    ∃ d : Nat → Int, ∀ i x, Context R i x → w (swapAt x i) - w x = d i := by
  refine Classical.axiomOfChoice (r := fun (i : Nat) (v : Int) =>
    ∀ x, Context R i x → w (swapAt x i) - w x = v) ?_
  intro i
  by_cases h : ∃ z, Context R i z
  · obtain ⟨z,hz⟩ := h
    exact ⟨w (swapAt z i) - w z, fun _ hx => increment_independent sq hx hz⟩
  · exact ⟨0, fun z hz => False.elim (h ⟨z,hz⟩)⟩

/-- Sum of the weights of the selected columns among positions 0,...,n-1. -/
def columnSum (z : Nat → Int) (x : Path) : Nat → Int
  | 0 => 0
  | t+1 => columnSum z x t + z t * step x t

def integrate (d : Nat → Int) : Nat → Int
  | 0 => 0
  | t+1 => integrate d t + d t

theorem sum_shift (z : Nat → Int) (x : Path) {a b : Nat} (hab : a < b) (n : Nat) :
    columnSum z (shift x a b) n = columnSum z x n -
      (if a < n then z a else 0) + (if b < n then z b else 0) := by
  induction n with
  | zero => simp [columnSum]
  | succ t ih =>
    rw [columnSum, columnSum, ih, step_shift x hab, Int.mul_add, Int.mul_sub]
    by_cases ta : t = a
    · subst t
      simp [Nat.ne_of_lt hab, show ¬ b < a by omega, show ¬ b < a+1 by omega]
      omega
    by_cases tb : t = b
    · subst t
      simp [ta,hab,show a < b+1 by omega]
      omega
    have ea : (a < t+1) = (a < t) := propext (by omega)
    have eb : (b < t+1) = (b < t) := propext (by omega)
    simp only [ta,tb,if_false,Int.mul_zero,ea,eb]
    omega

/-- For all ranks and dimensions, the local exchange equations suffice
for a global affine decomposition of integer-valued weights. -/
theorem column_decomposition {w : Path → Int} (sq : Squares R w) :
    ∃ (c : Int) (z : Nat → Int), ∀ x, Allowed R x →
      w x = c + columnSum z x R.n := by
  obtain ⟨d,hd⟩ := increments sq
  let z := integrate d
  let f := fun x => w x - columnSum z x R.n
  have same : ∀ x y, Allowed R x → Allowed R y → f x = f y := by
    intro x y hx hy
    apply exchange_connected (allowed_family R) f _ hx hy
    intro v a b hv m bn ht
    have ab := m.lt
    have ba : b = a+1 := by
      by_cases q : a+1 < b
      · exact False.elim (m.gap (a+1) (by omega) q)
      omega
    subst b
    have inc := hd a v ⟨hv,ht⟩
    have diff := sum_shift z v ab R.n
    have zz : z (a+1) = z a + d a := rfl
    rw [if_pos (Nat.lt_trans ab bn), if_pos bn] at diff
    unfold swapAt at inc
    unfold f
    omega
  by_cases ex : ∃ x, Allowed R x
  · obtain ⟨v,hv⟩ := ex
    refine ⟨f v,z,fun x hx => ?_⟩
    have h := same x v hx hv
    unfold f at *
    omega
  · exact ⟨0,z,fun x hx => False.elim (ex ⟨x,hx⟩)⟩


/-!
The next step uses only elementary laws of scalar character actions.
For a torus T and a field C, act u t p means χᵤ(t) p. Faithfulness of
the character parametrization and cancellation by p ≠ 0 imply `separate`.
The signed coefficients can absorb any signs in a Plücker relation.
-/

structure CharacterAction (T C W : Type) [OfNat T 1] [Mul T]
    [OfNat C 0] [Add C] [Sub C] where
  act : W → T → C → C
  unit : ∀ w p, act w 1 p = p
  mul : ∀ w s t p, act w (s*t) p = act w s (act w t p)
  commute : ∀ a b s t p, act a s (act b t p) = act b t (act a s p)
  add : ∀ w t p q, act w t (p+q) = act w t p + act w t q
  sub : ∀ w t p q, act w t (p-q) = act w t p - act w t q
  separate : ∀ {a b p}, p ≠ 0 → (∀ t, act a t p = act b t p) → a = b
  rearrange : ∀ {p q r s : C}, p + q = r + s → p - r = s - q
  sub_zero : ∀ {p q : C}, p - q = 0 → p = q

variable {T C W : Type} [OfNat T 1] [Mul T] [OfNat C 0] [Add C] [Sub C]

/-- Two nonzero terms in a three-term identity must have equal weights.
The third coefficient may vanish. We eliminate the third character by
comparing a translate of the identity with a scalar multiple of it. -/
theorem three_terms (A : CharacterAction T C W) {p q r : C} {a b d : W}
    (hp : p ≠ 0) (hq : q ≠ 0)
    (rel : ∀ t, A.act a t p + A.act b t q = A.act d t r) : a = b := by
  by_cases eq : a = b
  · exact eq
  have diffs : ∀ s t, A.act a t (A.act a s p - A.act d s p) =
      A.act b t (A.act d s q - A.act b s q) := by
    intro s t
    have h := (rel (t*s)).trans
      ((A.mul d t s r).trans ((A.commute d d t s r).trans
        (congrArg (A.act d s) (rel t).symm)))
    rw [A.mul, A.mul, A.add, A.commute d a, A.commute d b] at h
    rw [A.sub, A.sub]
    exact A.rearrange h
  have vanish : ∀ s, A.act a s p - A.act d s p = 0 ∧
      A.act d s q - A.act b s q = 0 := by
    intro s
    have same := diffs s 1
    rw [A.unit, A.unit] at same
    have zero : A.act a s p - A.act d s p = 0 := by
      apply Classical.byContradiction
      intro nz
      apply eq
      apply A.separate nz
      intro t
      exact (diffs s t).trans (congrArg (A.act b t) same.symm)
    exact ⟨zero, same.symm.trans zero⟩
  have ad : a = d := A.separate hp (fun s => A.sub_zero (vanish s).1)
  have db : d = b := A.separate hq (fun s => A.sub_zero (vanish s).2)
  exact ad.trans db

/-- Vectors of integral character coordinates. A finite index type is
sufficient for a finite-dimensional torus. -/
abbrev Weight (ι : Type) := ι → Int

def pairWeight {ι : Type} (w : Path → Weight ι) (x y : Path) : Weight ι :=
  fun l => w x l + w y l

/-- This is the boundary with geometry: on each admissible Plücker square
the two opposite products are nonzero at a common point, and the signed
three-term identity holds on its entire torus orbit. -/
def OrbitRelations {ι : Type} (R : Corridor) (w : Path → Weight ι)
    (A : CharacterAction T C (Weight ι)) : Prop :=
  ∀ (x : Path) (i a b : Nat), a < b → b < R.n →
    ¬ locked i a → ¬ locked i b → step x a = 1 → step x b = 0 →
    Context R i x → Context R i (shift x a b) →
    ∃ (p q r : C) (d : Weight ι), p ≠ 0 ∧ q ≠ 0 ∧ ∀ t,
      A.act (pairWeight w x (swapAt (shift x a b) i)) t p +
      A.act (pairWeight w (swapAt x i) (shift x a b)) t q = A.act d t r

theorem square_from_orbit {ι : Type} {w : Path → Weight ι}
    {A : CharacterAction T C (Weight ι)} (rel : OrbitRelations R w A) (l : ι) :
    Squares R (fun x => w x l) := by
  intro x i a b ab bn fa fb sa sb hx hy
  obtain ⟨p,q,r,d,hp,hq,h⟩ := rel x i a b ab bn fa fb sa sb hx hy
  exact congrFun (three_terms A hp hq h) l

/-- The character-weight conclusion in Lemmas 1 and 2, simultaneously
in every coordinate. The hypotheses do not assume equal exchange weights
or the existence of a column decomposition. -/
theorem torus_column_weights {ι : Type} {w : Path → Weight ι}
    {A : CharacterAction T C (Weight ι)} (rel : OrbitRelations R w A) :
    ∃ (c : Weight ι) (z : Nat → Weight ι), ∀ x, Allowed R x → ∀ l,
      w x l = c l + columnSum (fun j => z j l) x R.n := by
  have per (l : ι) := column_decomposition (square_from_orbit rel l)
  let c : Weight ι := fun l => Classical.choose (per l)
  let z : Nat → Weight ι := fun j l =>
    Classical.choose (Classical.choose_spec (per l)) j
  exact ⟨c,z, fun x hx l =>
    Classical.choose_spec (Classical.choose_spec (per l)) x hx⟩

/-- Compatibility of the character coordinates with multiplication
of scalars. For a scalar action these say χ₀ = 1 and χ(u+v) = χ(u)χ(v). -/
structure CharacterLaws {ι : Type} (A : CharacterAction T C (Weight ι)) : Prop where
  trivial : ∀ t p, A.act (fun _ => 0) t p = p
  product : ∀ (u v : Weight ι) t p,
    A.act (fun l => u l + v l) t p = A.act u t (A.act v t p)

/-- Apply the scalings for exactly the selected columns. The step at
index j is one precisely when the corresponding Plücker basis uses j. -/
def scaleColumns (scale : Nat → C → C) (x : Path) (p : C) : Nat → C
  | 0 => p
  | j+1 => if step x j = 1 then scale j (scaleColumns scale x p j)
           else scaleColumns scale x p j

theorem sum_action {ι : Type} {A : CharacterAction T C (Weight ι)}
    (laws : CharacterLaws A) (z : Nat → Weight ι) (t : T) (p : C)
    (hx : Walk n k x) (m : Nat) :
    A.act (fun l => columnSum (fun j => z j l) x m) t p =
      scaleColumns (fun j => A.act (z j) t) x p m := by
  induction m with
  | zero => exact laws.trivial t p
  | succ j ih =>
    have bits := hx.bit j
    by_cases used : step x j = 1
    · simp only [columnSum, scaleColumns, used, Int.mul_one, if_true]
      rw [laws.product (fun l => columnSum (fun i => z i l) x j) (z j),
          A.commute, ih]
    · have zero : step x j = 0 := by omega
      simp only [columnSum, scaleColumns, zero, Int.mul_zero, Int.add_zero]
      exact ih

/-- Final action-level result. Each diagonal transformation factors as
the selected column actions followed by one common character action.
The common action is invisible in projective space for scalar characters.
No global column weights are included in OrbitRelations. -/
theorem diagonal_is_column_scaling {ι : Type} {w : Path → Weight ι}
    {A : CharacterAction T C (Weight ι)} (laws : CharacterLaws A)
    (rel : OrbitRelations R w A) :
    ∃ (c : Weight ι) (z : Nat → Weight ι), ∀ t x, Allowed R x → ∀ p,
      A.act (w x) t p =
        A.act c t (scaleColumns (fun j => A.act (z j) t) x p R.n) := by
  obtain ⟨c,z,h⟩ := torus_column_weights rel
  refine ⟨c,z,?_⟩
  intro t x hx p
  have eq : w x = fun l => c l + columnSum (fun j => z j l) x R.n :=
    funext (h x hx)
  rw [eq, laws.product c (fun l => columnSum (fun j => z j l) x R.n),
      sum_action laws z t p hx.1 R.n]


end Richardson

#print axioms Richardson.exchange_connected
#print axioms Richardson.increment_independent
#print axioms Richardson.column_decomposition
#print axioms Richardson.three_terms
#print axioms Richardson.torus_column_weights
#print axioms Richardson.diagonal_is_column_scaling

