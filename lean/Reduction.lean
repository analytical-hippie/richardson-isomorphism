import Rigidity

/-!
Final assembly. Both reconstruction steps are proved for arbitrary valid corridors. The conclusion is about actual connected components of
the box diagrams, with the order inherited from the entire diagram.
-/
namespace Richardson

abbrev Component (D : Band) := {U : Box D → Prop // ∃ x, ∀ y, U y ↔ Linked x y}
abbrev Member {D : Band} (c : Component D) := {x : Box D // c.val x}
variable {R R' : Corridor} {D E : Band}

def part (v : Valid R) (p : Piece R) : Component (full R) :=
  ⟨InPiece p,embed p (firstBox p),fun y => (component_iff v p _ y (embed_in p _)).symm⟩

theorem part_inj (v : Valid R) {p q : Piece R} (e : part v p = part v q) : p = q := by
  have h : (part v q).val (embed p (firstBox p)) := by rw [← e]; exact embed_in _ _
  exact unique_piece (embed_in p (firstBox p)) h

theorem part_onto (v : Valid R) (c : Component (full R)) : ∃ p, part v p = c := by
  obtain ⟨x,hx⟩ := c.property
  obtain ⟨p,hp,_⟩ := partition v x
  exact ⟨p,Subtype.ext (funext fun y => propext
    ((component_iff v p x y hp).symm.trans (hx y).symm))⟩

noncomputable def parts (v : Valid R) : Bij (Piece R) (Component (full R)) where
  f := part v
  b c := Classical.choose (part_onto v c)
  left p := part_inj v (Classical.choose_spec (part_onto v (part v p)))
  right c := Classical.choose_spec (part_onto v c)

def InheritedSemi (c : Component D) (d : Component E) :=
  ∃ b : Bij (Member c) (Member d),
    (∀ x y, LeBox x.val y.val ↔ LeBox (b.f x).val (b.f y).val) ∨
    (∀ x y, LeBox x.val y.val ↔ LeBox (b.f y).val (b.f x).val)

def SemiIsomorphic (D E : Band) :=
  ∃ b : Bij (Component D) (Component E), ∀ c, InheritedSemi c (b.f c)

def localBox (v : Valid R) (p : Piece R) : Bij (Member (part v p)) (Box p.band) where
  f x := pull p x.val x.property
  b x := ⟨embed p x,embed_in p x⟩
  left _ := Subtype.ext (embed_pull p _ _)
  right _ := pull_embed _ _ _

def Bij.comp {P Q U : Type} (a : Bij P Q) (b : Bij Q U) : Bij P U where
  f x := b.f (a.f x)
  b y := a.b (b.b y)
  left _ := by simp [b.left,a.left]
  right _ := by simp [a.right,b.right]

theorem inherited (v : Valid R) (w : Valid R') (p : Piece R) (q : Piece R')
    (h : Semi p.band q.band) : InheritedSemi (part v p) (part w q) := by
  obtain ⟨b,eq⟩ := h
  have localOrder (x y : Member (part v p)) :
      LeBox x.val y.val ↔ LeBox ((localBox v p).f x) ((localBox v p).f y) := by
    have a := embed_order p ((localBox v p).f x) ((localBox v p).f y)
    simp only [localBox,embed_pull] at a
    exact a
  refine ⟨((localBox v p).comp b).comp (localBox w q).rev,?_⟩
  rcases eq with e|e
  · exact .inl (fun x y => (localOrder x y).trans ((e _ _).trans (embed_order q _ _).symm))
  · exact .inr (fun x y => (localOrder x y).trans ((e _ _).trans (embed_order q _ _).symm))

/-- The content required from basis-graph reconstruction, factorization at
common vertices, and the connectedness criterion for lattice path matroids. -/
def GraphRecovery (R R' : Corridor) :=
  GraphIso R R' → ∃ b : Bij (Piece R) (Piece R'), ∀ p,
    Relabel p.band (b.f p).band ∨ Relabel p.band.dual (b.f p).band

theorem graph_reconstruction (v : Valid R) (w : Valid R') : GraphRecovery R R' := by
  intro e
  obtain ⟨u,hu⟩ := match_pieces v w e
  refine ⟨u,?_⟩
  intro p
  let q := u.f p
  obtain ⟨s,b,h⟩ := match_indices v w (hu p).1 (hu p).2
  have eq (a : Index p → Int) : Fits p.band (fun i => flip s (a i)) ↔
      Fits q.band (fun j => a (b.b j)) := by
    constructor
    · intro ha
      obtain ⟨x,hx⟩ := extend_word v p ha
      have hy : word q (e.f x) = fun j => a (b.b j) := by
        funext j
        have g := h x (b.b j)
        rw [hx,b.right] at g
        exact (flip_twice s _).symm.trans ((congrArg (flip s) g.symm).trans (flip_twice s _))
      rw [← hy]
      exact restrict_word _ _
    · intro ha
      obtain ⟨y,hy⟩ := extend_word w q ha
      have hx : word p (e.b y) = fun i => flip s (a i) := by
        funext i
        have g := h (e.b y) i
        change _ = flip s (word q (e.f (e.b y)) (b.f i)) at g
        rw [e.right,hy] at g
        simpa only [b.left] using g
      rw [← hx]
      exact restrict_word _ _
  cases s
  · exact .inl ⟨b,eq⟩
  · refine .inr ⟨b,?_⟩
    intro a
    have t := fits_dual p.band (fun i => 1-a i)
    have g : (fun i => 1 - (1 - a i)) = a := by funext i; omega
    rw [g] at t
    exact t.trans (eq a)

/-- Connected bounding-path uniqueness, including dual pieces. -/
def Rigidity (R R' : Corridor) :=
  ∀ (p : Piece R) (q : Piece R') (D : Band), D = p.band ∨ D = p.band.dual →
    Relabel D q.band → SameBounds D q.band ∨ TurnBounds D q.band

theorem path_rigidity (v : Valid R) (w : Valid R') : Rigidity R R' := by
  intro p q D hd h
  apply Bounds.rigidity _ (Bounds.good_piece w q) h
  rcases hd with rfl|rfl
  · exact Bounds.good_piece v p
  · exact (Bounds.good_piece v p).dual

theorem from_graph (v : Valid R) (w : Valid R') (iso : GraphIso R R') :
    SemiIsomorphic (full R) (full R') := by
  obtain ⟨b,h⟩ := graph_reconstruction v w iso
  refine ⟨((parts v).rev.comp b).comp (parts w),?_⟩
  intro c
  obtain ⟨p,rfl⟩ := part_onto v c
  change InheritedSemi (part v p) (part w (b.f ((parts v).b ((parts v).f p))))
  rw [(parts v).left]
  apply inherited
  have u (D) (hd : D = p.band ∨ D = p.band.dual) (rel : Relabel D (b.f p).band) :
      Semi D (b.f p).band := by
    rcases path_rigidity v w p _ D hd rel with a|a
    · exact same_semi a
    · exact turn_semi a
  rcases h p with a|a
  · exact u _ (.inl rfl) a
  · exact semi_trans (dual_semi _) (u _ (.inr rfl) a)

variable {X Y C : Type} [OfNat C 0] [OfNat C 1] [Mul C] [Add C] [Sub C]
  {F : ClosedSets X} {H : ClosedSets Y}
  {G : Presentation R X C} {G' : Presentation R' Y C}

/-- Conditional converse. The geometric data are parameters. No concrete complex Richardson instance is asserted. -/
theorem conditional_converse (v : Valid R) (w : Valid R')
    (g : Geometry G F) (g' : Geometry G' H)
    (allX : F (fun _ => True)) (allY : H (fun _ => True))
    {A : TorusTheory G F} {B : TorusTheory G' H} (iso : IsoInput A B) :
    SemiIsomorphic (full R) (full R') := by
  obtain ⟨e⟩ := graph_recovered g g' allX allY iso
  exact from_graph v w e

end Richardson

#print axioms Richardson.graph_reconstruction
#print axioms Richardson.path_rigidity
#check Richardson.from_graph
#print axioms Richardson.from_graph
#check Richardson.conditional_converse
#print axioms Richardson.conditional_converse
#print axioms Richardson.fits_dual
