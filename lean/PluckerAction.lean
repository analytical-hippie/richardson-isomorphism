import RichardsonWeights

/-!
Projective points are accessed through homogeneous representatives. This
module proves the passage from signed Plücker quadrics to OrbitRelations
and from a diagonal representation to inclusion in the column group.
The structures below are hypotheses on a presentation, not declarations
of the existence of a geometric instance.
-/

namespace Richardson

abbrev Coords (C : Type) := Path → C
abbrev Maps (X : Type) := (X → X) → Prop

structure Square (R : Corridor) (x : Path) (i a b : Nat) : Prop where
  lt : a < b
  bound : b < R.n
  free₁ : ¬ locked i a
  free₂ : ¬ locked i b
  one : step x a = 1
  zero : step x b = 0
  first : Context R i x
  second : Context R i (shift x a b)

variable {X C : Type} [OfNat C 0] [OfNat C 1] [Mul C] [Add C] [Sub C]

/-- Multiplicative laws used by the homogeneous coordinate model. -/
structure Scalars (C : Type) [OfNat C 0] [OfNat C 1] [Mul C] : Prop where
  one_ne : (1 : C) ≠ 0
  one_mul : ∀ c : C, 1 * c = c
  mul_zero : ∀ c : C, c * 0 = 0
  zero_mul : ∀ c : C, 0 * c = 0
  assoc : ∀ a b c : C, a * (b * c) = (a * b) * c
  nonzero : ∀ {a b : C}, a ≠ 0 → b ≠ 0 → a * b ≠ 0
  cancel : ∀ {a b c : C}, c ≠ 0 → a * c = b * c → a = b
  divide : ∀ {a b : C}, a ≠ 0 → b ≠ 0 → ∃ c : C, c ≠ 0 ∧ c * a = b
  other : ∃ c : C, c ≠ 0 ∧ c ≠ 1

/-- The cone is the union of the nonzero representatives of projective
points. The equations are pointwise, before any group action is chosen.
The combine field is the intersection property for two nonempty basic opens,
phrased as simultaneous survival of their finite coordinate supports. -/
structure Presentation (R : Corridor) (X C : Type) [OfNat C 0] [OfNat C 1]
    [Mul C] [Add C] [Sub C] where
  sc : Scalars C
  lift : X → Coords C → Prop
  exists_lift : ∀ x, ∃ p, lift x p
  nonempty : ∀ {x p}, lift x p → ∃ i, p i ≠ 0
  proportional : ∀ {x p q}, lift x p → lift x q → ∃ c : C, c ≠ 0 ∧ ∀ i, p i = c * q i
  unique : ∀ {x y p q}, lift x p → lift y q → (∃ c : C, c ≠ 0 ∧ ∀ i, p i = c * q i) → x = y
  outside : ∀ {x p}, lift x p → ∀ i, ¬ Allowed R i → p i = 0
  axes : ∀ i, Allowed R i → ∃ x p, lift x p ∧ ∀ j, p j ≠ 0 ↔ j = i
  combine : ∀ {x y p q}, lift x p → lift y q →
    ∃ z r, lift z r ∧ ∀ i, p i ≠ 0 ∨ q i ≠ 0 → r i ≠ 0
  quadric : ∀ {x i a b}, Square R x i a b →
    ∃ (u v : Path) (ε η : C), ε ≠ 0 ∧ ∀ z p, lift z p →
      p x * p (swapAt (shift x a b) i) + ε * (p (swapAt x i) * p (shift x a b)) =
        η * (p u * p v)

variable {R : Corridor}

def scaled (R : Corridor) (s : Nat → C) (p : Coords C) : Coords C :=
  fun x => scaleColumns (fun j c => s j * c) x (p x) R.n

def Column (G : Presentation R X C) : Maps X := fun f =>
  ∃ s : Nat → C, (∀ j, s j ≠ 0) ∧ ∀ z p, G.lift z p →
    ∃ q, G.lift (f z) q ∧ ∃ c : C, c ≠ 0 ∧ ∀ x, q x = c * scaled R s p x

/-- A diagonal action on the affine cone and a parametrization
of the transformations in S. Scalar characters are given explicitly. -/
structure Diagonal (G : Presentation R X C) (S : Maps X) where
  T : Type
  index : Type
  unitT : OfNat T 1
  mulT : Mul T
  A : @CharacterAction T C (Weight index) unitT mulT _ _ _
  laws : @CharacterLaws T C unitT mulT _ _ _ index A
  χ : Weight index → T → C
  nz : ∀ w t, χ w t ≠ 0
  scalar : ∀ w t p, A.act w t p = χ w t * p
  factor : ∀ u v t p q,
    A.act u t p * A.act v t q = A.act (fun l => u l + v l) t (p*q)
  const_mul : ∀ w t a p, A.act w t (a*p) = a * A.act w t p
  weight : Path → Weight index
  action : T → X → X
  covers : ∀ f, S f → ∃ t, action t = f
  preserves : ∀ t x p, G.lift x p →
    G.lift (action t x) (fun y => A.act (weight y) t (p y))

variable {G : Presentation R X C} {S : Maps X}

theorem common_four (G : Presentation R X C) {x y u v : Path}
    (hx : Allowed R x) (hy : Allowed R y) (hu : Allowed R u) (hv : Allowed R v) :
    ∃ z p, G.lift z p ∧ p x ≠ 0 ∧ p y ≠ 0 ∧ p u ≠ 0 ∧ p v ≠ 0 := by
  obtain ⟨_,_,px,ax⟩ := G.axes x hx
  obtain ⟨_,_,py,ay⟩ := G.axes y hy
  obtain ⟨_,_,pu,au⟩ := G.axes u hu
  obtain ⟨_,_,pv,av⟩ := G.axes v hv
  obtain ⟨_,_,p₁,h₁⟩ := G.combine px py
  obtain ⟨_,_,p₂,h₂⟩ := G.combine pu pv
  obtain ⟨z,p,hp,h⟩ := G.combine p₁ p₂
  exact ⟨z,p,hp,h x (.inl (h₁ x (.inl ((ax x).2 rfl)))),
    h y (.inl (h₁ y (.inr ((ay y).2 rfl)))),
    h u (.inr (h₂ u (.inl ((au u).2 rfl)))),
    h v (.inr (h₂ v (.inr ((av v).2 rfl))))⟩

theorem orbit_from_cone (D : Diagonal G S) :
    @OrbitRelations D.T C D.unitT D.mulT _ _ _ D.index R D.weight D.A := by
  intro x i a b ab bn fa fb sa sb hx hy
  obtain ⟨u,v,ε,η,ne,hq⟩ := G.quadric ⟨ab,bn,fa,fb,sa,sb,hx,hy⟩
  obtain ⟨z,p,hp,h1,h2,h3,h4⟩ := common_four G hx.1 hy.2 hx.2 hy.1
  refine ⟨p x * p (swapAt (shift x a b) i), ε * (p (swapAt x i) * p (shift x a b)),
    η * (p u * p v), pairWeight D.weight u v, G.sc.nonzero h1 h2,
    G.sc.nonzero ne (G.sc.nonzero h3 h4), ?_⟩
  intro t
  have h := hq _ _ (D.preserves t z p hp)
  rw [D.factor, D.factor, D.factor, ← D.const_mul, ← D.const_mul] at h
  exact h

theorem diagonal_contained (D : Diagonal G S) : ∀ f, S f → Column G f := by
  letI := D.unitT
  letI := D.mulT
  obtain ⟨c,z,hw⟩ := diagonal_is_column_scaling D.laws (orbit_from_cone D)
  intro f hf
  obtain ⟨t,rfl⟩ := D.covers f hf
  refine ⟨fun j => D.χ (z j) t, fun j => D.nz _ _, ?_⟩
  intro x p hp
  refine ⟨_, D.preserves t x p hp, D.χ c t, D.nz _ _, ?_⟩
  intro y
  by_cases h : Allowed R y
  · rw [hw t y h, D.scalar]
    unfold scaled
    have eq : (fun j => D.A.act (z j) t) = (fun j (u : C) => D.χ (z j) t * u) :=
      funext (fun j => funext (D.scalar (z j) t))
    rw [eq]
  · unfold scaled
    rw [G.outside hp y h, D.scalar, G.sc.mul_zero]
    have zero (n : Nat) : scaleColumns (fun j u => D.χ (z j) t * u) y (0 : C) n = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => simp [scaleColumns, ih, G.sc.mul_zero]
    rw [zero, G.sc.mul_zero]

end Richardson
#print axioms Richardson.orbit_from_cone
#print axioms Richardson.diagonal_contained

