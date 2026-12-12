import TorusActions

/-!
Tarigradschi–Xu, Conjecture 15, in the classical row-space model.

The proposition itself has no torus hypotheses. The main reduction
accepts a separate result on conjugation of actions. The files in this
project do not assume that result as an axiom.
-/
namespace Richardson.Rows
variable {R Q : Corridor} {K : Type} [Field K]

/-- The implication conjectured in Section 4, with arbitrary ambient
dimensions and ranks, formulated for a fixed ground field K. -/
def Conjecture15 (K : Type) [Field K] :=
  ∀ {R Q : Corridor}, Valid R → Valid Q → ChartIsomorphic K R Q →
    SemiIsomorphic (full R) (full Q)

/-- A general property of algebraic torus actions on one variety.
This statement mentions no other variety, basis graph or diagram. -/
def TorusPosition (R : Corridor) (K : Type) [Field K] :=
  ∀ d e : Action R K, ∃ g : Iso R R K, Centralizes d (e.transport g)

/-- The two external algebraic-group facts in the language of action
images. These fields are obligations, not theorems asserted here. -/
structure MaximalTori (R : Corridor) (K : Type) [Field K] : Prop where
  extend : ∀ d : Action R K, ∃ a, Inside d a ∧ Maximal a
  conjugate : ∀ a b : Action R K, Maximal a → Maximal b → Conjugate a b

theorem position_of_maximal (h : MaximalTori R K) : TorusPosition R K := by
  intro d e
  obtain ⟨a,da,ma⟩ := h.extend d
  obtain ⟨b,eb,mb⟩ := h.extend e
  obtain ⟨g,ba,_⟩ := h.conjugate b a mb ma
  exact ⟨g,included_commute da ((eb.transport g).trans ba)⟩

theorem finite_position (e : Iso R Q K)
    (h : Centralizes (columns R K) ((columns Q K).transport e.rev)) :
    InPosition e := by
  intro s t x
  have a := h (truncate R.n s) (truncate Q.n t) x
  simpa only [columns,Action.transport,Iso.rev,Bij.rev,finite_columns] using a

theorem reposition (h : TorusPosition R K) (e : Iso R Q K) :
    ∃ d : Iso R Q K, InPosition d := by
  obtain ⟨g,k⟩ := h (columns R K) ((columns Q K).transport e.rev)
  exact ⟨g.rev.thenIso e,finite_position _ k⟩

theorem abstract_converse (v : Valid R) (w : Valid Q) (h : TorusPosition R K)
    (e : ChartIsomorphic K R Q) : SemiIsomorphic (full R) (full Q) := by
  obtain ⟨f⟩ := iso_iff.mp e
  obtain ⟨d,k⟩ := reposition h f
  exact commuting_converse v w d k

theorem conjecture15_of_position (h : ∀ R, Valid R → TorusPosition R K) :
    Conjecture15 K :=
  fun {_ _} v w e => abstract_converse v w (h _ v) e

theorem conjecture15_of_maximal_tori (h : ∀ R, Valid R → MaximalTori R K) :
    Conjecture15 K :=
  conjecture15_of_position fun R v => position_of_maximal (h R v)

end Richardson.Rows

#print Richardson.Rows.Conjecture15
#check Richardson.Rows.conjecture15_of_position
#print axioms Richardson.Rows.conjecture15_of_position
#print axioms Richardson.Rows.conjecture15_of_maximal_tori
