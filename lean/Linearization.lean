import PluckerAction

/-!
A lifted action need not be assumed diagonal. A degree-one section
is determined by its evaluations on the coordinate axes. Use this
uniqueness to diagonalize pullbacks, and the group law to show that
the scalar functions are characters.
-/
namespace Richardson

variable {X C : Type} [OfNat C 0] [OfNat C 1] [Mul C] [Add C] [Sub C]
  {R : Corridor} {G : Presentation R X C} {S : Maps X}

/-- The uniqueness clause is the part of completeness of the
restricted Plücker linear system used by the argument. -/
structure Sections (G : Presentation R X C) where
  degreeOne : (Coords C → C) → Prop
  coord : ∀ (i : Path) (c : C), degreeOne (fun p => c * p i)
  determine : ∀ f g, degreeOne f → degreeOne g →
    (∀ i, Allowed R i → ∃ x p, G.lift x p ∧ (∀ j, p j ≠ 0 ↔ j = i) ∧ f p = g p) →
    ∀ x p, G.lift x p → f p = g p

/-- A genuine lift to the punctured cone, a character system for the
parameter torus, and regularity of matrix coefficients. There is no
assumption that the lift is diagonal or that any coordinate is fixed. -/
structure Lifted (G : Presentation R X C) (S : Maps X) (L : Sections G) where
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
  action : T → X → X
  covers : ∀ f, S f → ∃ t, action t = f
  member : ∀ t, S (action t)
  up : T → Coords C → Coords C
  preserves : ∀ t x p, G.lift x p → G.lift (action t x) (up t p)
  unit : ∀ x p, G.lift x p → up unitT.ofNat p = p
  product : ∀ s t x p, G.lift x p → up (mulT.mul s t) p = up s (up t p)
  pullback : ∀ t i, L.degreeOne (fun p => up t p i)
  regular : (T → C) → Prop
  coefficient : ∀ i x p, G.lift x p → p i ≠ 0 →
    ∀ a : T → C, (∀ t, up t p i = a t * p i) → regular a
  classify : ∀ a : T → C, regular a → (∀ t, a t ≠ 0) → a unitT.ofNat = 1 →
    (∀ s t, a (mulT.mul s t) = a s * a t) → ∃ w, ∀ t, a t = χ w t

variable {L : Sections G}

/-- If every coordinate point is fixed then a single scalar works
on the entire cone, even at points where the coordinate vanishes. -/
theorem axis_scalar (d : Lifted G S L)
    (fix : ∀ f, S f → ∀ i x p, G.lift x p → (∀ j, p j ≠ 0 ↔ j = i) → f x = x)
    (i : Path) (hi : Allowed R i) (t : d.T) :
    ∃ a : C, a ≠ 0 ∧ ∀ x p, G.lift x p → d.up t p i = a * p i := by
  obtain ⟨x,p,hp,e⟩ := G.axes i hi
  have lift := d.preserves t x p hp
  rw [fix _ (d.member t) i x p hp e] at lift
  obtain ⟨a,ha,h⟩ := G.proportional lift hp
  refine ⟨a,ha,L.determine _ _ (d.pullback t i) (L.coord i a) ?_⟩
  intro j hj
  by_cases ij : i = j
  · subst j
    exact ⟨x,p,hp,e,h i⟩
  obtain ⟨y,q,hq,eq⟩ := G.axes j hj
  refine ⟨y,q,hq,eq,?_⟩
  change d.up t q i = a * q i
  have ly := d.preserves t y q hq
  rw [fix _ (d.member t) j y q hq eq] at ly
  obtain ⟨b,_,eb⟩ := G.proportional ly hq
  have qi : q i = 0 := Classical.byContradiction fun hh => ij ((eq i).1 hh)
  rw [eb,qi,G.sc.mul_zero,G.sc.mul_zero]

theorem axis_weight (d : Lifted G S L)
    (fix : ∀ f, S f → ∀ i x p, G.lift x p → (∀ j, p j ≠ 0 ↔ j = i) → f x = x)
    (i : Path) : ∃ w, ∀ t x p, G.lift x p → d.up t p i = d.χ w t * p i := by
  by_cases hi : Allowed R i
  · let a := fun t => Classical.choose (axis_scalar d fix i hi t)
    have nz (t) : a t ≠ 0 := (Classical.choose_spec (axis_scalar d fix i hi t)).1
    have e (t x p) (hp : G.lift x p) : d.up t p i = a t * p i :=
      (Classical.choose_spec (axis_scalar d fix i hi t)).2 x p hp
    obtain ⟨x,p,hp,r⟩ := G.axes i hi
    have pi := (r i).2 rfl
    have reg := d.coefficient i x p hp pi a (fun t => e t x p hp)
    have unit : a d.unitT.ofNat = 1 := by
      apply G.sc.cancel pi
      rw [← e _ x p hp,d.unit _ _ hp,G.sc.one_mul]
    have mul (s t) : a (d.mulT.mul s t) = a s * a t := by
      apply G.sc.cancel pi
      rw [← e _ x p hp,d.product _ _ x p hp,e s _ _ (d.preserves t x p hp),
        e t x p hp,G.sc.assoc]
    obtain ⟨w,hw⟩ := d.classify a reg nz unit mul
    exact ⟨w,fun t y q hq => by rw [e t y q hq,hw]⟩
  · refine ⟨fun _ => 0,?_⟩
    intro t x p hp
    rw [G.outside (d.preserves t x p hp) i hi,G.outside hp i hi,G.sc.mul_zero]

theorem diagonalize (d : Lifted G S L)
    (fix : ∀ f, S f → ∀ i x p, G.lift x p → (∀ j, p j ≠ 0 ↔ j = i) → f x = x) :
    Nonempty (Diagonal G S) := by
  letI := d.unitT
  letI := d.mulT
  let w := fun i => Classical.choose (axis_weight d fix i)
  refine ⟨⟨d.T,d.index,d.unitT,d.mulT,d.A,d.laws,d.χ,d.nz,d.scalar,d.factor,
    d.const_mul,w,d.action,d.covers,?_⟩⟩
  intro t x p hp
  have e : d.up t p = fun i => d.A.act (w i) t (p i) :=
    funext fun i => by rw [d.scalar]; exact Classical.choose_spec (axis_weight d fix i) t x p hp
  rw [← e]
  exact d.preserves _ _ _ hp

end Richardson
#print axioms Richardson.diagonalize
