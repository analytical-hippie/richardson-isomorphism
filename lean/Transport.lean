import OrbitGraph
import Linearization

/-!
Transport through an abstract isomorphism. A homeomorphism need not
transport algebraic tori, so that property is a separate input.
-/
namespace Richardson
variable {X Y Z : Type} {F : ClosedSets X} {H : ClosedSets Y} {K : ClosedSets Z}

structure Homeo (F : ClosedSets X) (H : ClosedSets Y) where
  toFun : X → Y
  inv : Y → X
  left : ∀ x, inv (toFun x) = x
  right : ∀ y, toFun (inv y) = y
  pre : ∀ U, H U → F (fun x => U (toFun x))
  post : ∀ U, F U → H (fun y => U (inv y))

def Homeo.symm (e : Homeo F H) : Homeo H F :=
  ⟨e.inv,e.toFun,e.right,e.left,e.post,e.pre⟩
def Homeo.thenMap (e : Homeo F H) (d : Homeo H K) : Homeo F K where
  toFun x := d.toFun (e.toFun x)
  inv y := e.inv (d.inv y)
  left x := by rw [d.left,e.left]
  right y := by rw [e.right,d.right]
  pre _ h := e.pre _ (d.pre _ h)
  post _ h := d.post _ (e.post _ h)

def Push (e : Homeo F H) (S : Maps X) : Maps Y :=
  fun g => ∃ f, S f ∧ ∀ x, g (e.toFun x) = e.toFun (f x)
def Included (S T : Maps X) := ∀ f, S f → T f
def MaxTorus (A : Maps X → Prop) (T : Maps X) :=
  A T ∧ ∀ S, A S → Included T S → Included S T

theorem push_mono (e : Homeo F H) {S T} (h : Included S T) : Included (Push e S) (Push e T) := by
  rintro _ ⟨f,hf,a⟩
  exact ⟨f,h f hf,a⟩

theorem push_back (e : Homeo F H) (S : Maps X) : Push e.symm (Push e S) = S := by
  funext f
  apply propext
  constructor
  · rintro ⟨g,⟨t,ht,a⟩,b⟩
    have eq : f = t := by
      funext x
      have c := b (e.toFun x)
      change f (e.inv (e.toFun x)) = e.inv (g (e.toFun x)) at c
      rwa [e.left,a,e.left] at c
    exact eq.symm ▸ ht
  · intro hf
    refine ⟨fun y => e.toFun (f (e.inv y)),⟨f,hf,fun x => ?_⟩,fun y => ?_⟩
    · simp [e.left]
    · exact (e.left _).symm

theorem push_then (e : Homeo F H) (d : Homeo H K) (S : Maps X) :
    Push (e.thenMap d) S = Push d (Push e S) := by
  funext g
  apply propext
  constructor
  · rintro ⟨f,hf,a⟩
    refine ⟨fun y => e.toFun (f (e.inv y)),⟨f,hf,fun x => ?_⟩,fun y => ?_⟩
    · simp [e.left]
    · have h := a (e.inv y)
      simp only [Homeo.thenMap,e.right] at h
      exact h
  · rintro ⟨t,⟨f,hf,a⟩,b⟩
    exact ⟨f,hf,fun x => by simp only [Homeo.thenMap,b,a]⟩

theorem push_max (e : Homeo F H) {A : Maps X → Prop} {B : Maps Y → Prop}
    (forward : ∀ S, A S → B (Push e S)) (backward : ∀ S, B S → A (Push e.symm S))
    {T} (h : MaxTorus A T) : MaxTorus B (Push e T) := by
  refine ⟨forward _ h.1,?_⟩
  intro S hs hin
  have sub := push_mono e.symm hin
  rw [push_back] at sub
  have r := push_mono e (h.2 _ (backward _ hs) sub)
  have b : Push e (Push e.symm S) = S := push_back e.symm S
  rwa [b] at r

theorem pull_stable (e : Homeo F H) {S : Maps X} {U} (h : Stable (Push e S) U) :
    Stable S (fun x => U (e.toFun x)) := by
  intro f hf x hx
  have a := h (fun y => e.toFun (f (e.inv y)))
    ⟨f,hf,fun z => by simp [e.left]⟩ _ hx
  simpa only [e.left] using a

theorem below_map (e : Homeo F H) {S : Maps X} {T : Maps Y} (eq : Push e S = T)
    {x y} (h : Below F S x y) : Below H T (e.toFun x) (e.toFun y) := by
  subst T
  exact fun U hu hs => h _ (e.pre U hu) (pull_stable e hs)

theorem below_iff (e : Homeo F H) {S : Maps X} {T : Maps Y} (eq : Push e S = T)
    (x y) : Below H T (e.toFun x) (e.toFun y) ↔ Below F S x y := by
  refine ⟨?_,below_map e eq⟩
  intro h
  subst T
  have a := below_map e.symm (push_back e S) h
  simpa only [Homeo.symm,e.left] using a

theorem minimal_map (e : Homeo F H) {S : Maps X} {T : Maps Y} (eq : Push e S = T)
    {x} (h : Minimal F S x) : Minimal H T (e.toFun x) := by
  intro y hy
  have a : Below H T (e.toFun x) (e.toFun (e.inv y)) := by rwa [e.right]
  rw [← e.right y, h _ ((below_iff e eq _ _).1 a)]

variable {R R' : Corridor} {C : Type} [OfNat C 0] [OfNat C 1] [Mul C] [Add C] [Sub C]
  {G : Presentation R X C} {G' : Presentation R' Y C}

theorem fixes_axis {f} (hf : Column G f) (i) : f (vertex G i) = vertex G i :=
  only_vertex (fun j h => (at_vertex G i j).1 ((column_has hf _ j).1 h))

/-- External inputs about algebraic tori. 'meet' is irreducibility of
each orbit tested on two basic open sets. 'lift' supplies a torus lift and the
degree-one section data before the axis argument. -/
structure TorusTheory (G : Presentation R X C) (F : ClosedSets X) where
  torus : Maps X → Prop
  columns : torus (Column G)
  singleton : ∀ x, F (fun y => y = x)
  identity : ∀ S, torus S → S id
  commute : ∀ S, torus S → ∀ f, S f → ∀ g, S g → ∀ x, f (g x) = g (f x)
  meet : ∀ S, torus S → ∀ x i j, (∃ f, S f ∧ Has G (f x) i) →
    (∃ f, S f ∧ Has G (f x) j) → ∃ f, S f ∧ Has G (f x) i ∧ Has G (f x) j
  sections : Sections G
  lift : ∀ S, torus S → Nonempty (Lifted G S sections)
  conjugacy : ∀ S T, MaxTorus torus S → MaxTorus torus T →
    ∃ e : Homeo F F, Push e S = T

theorem columns_maximal (g : Geometry G F) (A : TorusTheory G F) :
    MaxTorus A.torus (Column G) := by
  refine ⟨A.columns,?_⟩
  intro S hs hin
  have axis (f) (hf : S f) (i) : ∃ j, vertex G j = f (vertex G i) := by
    apply (minimal_iff g _).1
    intro y hy
    refine hy _ (A.singleton (f (vertex G i))) ?_ rfl
    intro t ht x hx
    change x = f (vertex G i) at hx
    subst x
    rw [A.commute S hs t (hin t ht) f hf,fixes_axis ht]
  have fix (f) (hf : S f) (i) : f (vertex G i) = vertex G i := by
    obtain ⟨j,ej⟩ := axis f hf i
    have fj := (at_vertex G j j).2 rfl
    rw [ej] at fj
    obtain ⟨t,ht,ti,tj⟩ := A.meet S hs (vertex G i) i j
      ⟨id,A.identity S hs,(at_vertex G i i).2 rfl⟩ ⟨f,hf,fj⟩
    obtain ⟨k,ek⟩ := axis t ht i
    rw [← ek] at ti tj
    rw [← ej,(at_vertex G k j).1 tj,(at_vertex G k i).1 ti]
  obtain ⟨d⟩ := A.lift S hs
  have fixes : ∀ f, S f → ∀ i x p, G.lift x p → (∀ j, p j ≠ 0 ↔ j = i) → f x = x := by
    intro f hf i x p hp e
    have hi : Allowed R i := Classical.byContradiction fun h =>
      ((e i).2 rfl) (G.outside hp i h)
    have a : x = vertex G ⟨i,hi⟩ :=
      only_vertex (fun j hj => Subtype.ext ((e _).1 ((has_iff hp j).1 hj)))
    rw [a,fix f hf]
  obtain ⟨diag⟩ := diagonalize d fixes
  exact diagonal_contained diag

structure IsoInput (A : TorusTheory G F) (B : TorusTheory G' H) where
  e : Homeo F H
  forward : ∀ S, A.torus S → B.torus (Push e S)
  backward : ∀ T, B.torus T → A.torus (Push e.symm T)

theorem match_columns (g : Geometry G F) (g' : Geometry G' H)
    {A : TorusTheory G F} {B : TorusTheory G' H} (f : IsoInput A B) :
    ∃ e : Homeo F H, Push e (Column G) = Column G' := by
  have h := push_max f.e f.forward f.backward (columns_maximal g A)
  obtain ⟨d,hd⟩ := B.conjugacy _ _ h (columns_maximal g' B)
  exact ⟨f.e.thenMap d,by rw [push_then,hd]⟩


structure Bij (P Q : Type) where
  f : P → Q
  b : Q → P
  left : ∀ p, b (f p) = p
  right : ∀ q, f (b q) = q

def Bij.rev {P Q : Type} (b : Bij P Q) : Bij Q P := ⟨b.b,b.f,b.right,b.left⟩

structure GraphIso (R R' : Corridor) extends Bij (Basis R) (Basis R') where
  edges : ∀ i j, Adj i j ↔ Adj (f i) (f j)

theorem vertex_map (g : Geometry G F) (g' : Geometry G' H)
    (e : Homeo F H) (eq : Push e (Column G) = Column G') :
    ∃ b : Bij (Basis R) (Basis R'), ∀ x i, Has G' (e.toFun x) (b.f i) ↔ Has G x i := by
  have h (i) : ∃ j, vertex G' j = e.toFun (vertex G i) :=
    (minimal_iff g' _).1 (minimal_map e eq ((minimal_iff g _).2 ⟨i,rfl⟩))
  have back : Push e.symm (Column G') = Column G := by rw [← eq,push_back]
  have a (j) : ∃ i, vertex G i = e.inv (vertex G' j) :=
    (minimal_iff g _).1 (minimal_map e.symm back ((minimal_iff g' _).2 ⟨j,rfl⟩))
  let u := fun i => Classical.choose (h i)
  let v := fun j => Classical.choose (a j)
  have hu (i) : vertex G' (u i) = e.toFun (vertex G i) := Classical.choose_spec (h i)
  have hv (j) : vertex G (v j) = e.inv (vertex G' j) := Classical.choose_spec (a j)
  have l (i) : v (u i) = i := vertex_inj (G := G) (by rw [hv,hu,e.left])
  have r (j) : u (v j) = j := vertex_inj (G := G') (by rw [hu,hv,e.right])
  refine ⟨⟨u,v,l,r⟩,?_⟩
  intro x i
  change Has G' (e.toFun x) (u i) ↔ _
  rw [← below_vertex g', ← below_vertex g, hu, below_iff e eq]

theorem two_map (e : Homeo F H) (b : Bij (Basis R) (Basis R'))
    (h : ∀ x i, Has G' (e.toFun x) (b.f i) ↔ Has G x i) {i j} (a : Two G i j) :
    Two G' (b.f i) (b.f j) := by
  obtain ⟨ne,x,hx⟩ := a
  refine ⟨fun eq => ne (by simpa only [b.left] using congrArg b.b eq),e.toFun x,?_⟩
  intro k
  constructor
  · intro hk
    have hh := (h x (b.b k)).1 (by rwa [b.right])
    rcases (hx _).1 hh with hi|hj
    · exact .inl (by rw [← hi,b.right])
    · exact .inr (by rw [← hj,b.right])
  · rintro (rfl|rfl)
    · exact (h _ _).2 ((hx _).2 (.inl rfl))
    · exact (h _ _).2 ((hx _).2 (.inr rfl))

theorem graph_recovered (g : Geometry G F) (g' : Geometry G' H)
    (univ : F (fun _ => True)) (univ' : H (fun _ => True))
    {A : TorusTheory G F} {B : TorusTheory G' H} (iso : IsoInput A B) :
    Nonempty (GraphIso R R') := by
  obtain ⟨e,eq⟩ := match_columns g g' iso
  obtain ⟨b,h⟩ := vertex_map g g' e eq
  refine ⟨⟨b,?_⟩⟩
  intro i j
  rw [edge_iff g univ,edge_iff g' univ']
  refine ⟨two_map e b h,?_⟩
  have hb (y k) : Has G (e.symm.toFun y) (b.rev.f k) ↔ Has G' y k := by
    have a := (h (e.inv y) (b.b k)).symm
    rwa [e.right,b.right] at a
  intro a
  have result := two_map e.symm b.rev hb a
  simpa only [Bij.rev,b.left] using result

end Richardson
#print axioms Richardson.columns_maximal
#print axioms Richardson.graph_recovered
