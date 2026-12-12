import TracePatch

/-! Compactness reduces each complex chart to finitely many patches.
The resulting relation defines a regular map wherever it has a section. -/
noncomputable section
namespace Richardson.Specialize
open Filter Richardson.Rows
attribute [local instance] ofMathlib
variable {R Q : Corridor} {i : Basis R}

instance chart_nonempty (p : Idx) (i : Basis R) : Nonempty (Chart (F p) i) :=
  ⟨⟨axis _ i,(axis_chart _ _).mpr rfl⟩⟩

def ChartRel (i : Basis R) (Q : Corridor) := ∀ p, Chart (F p) i → Plane Q (F p) → Prop

def Sections (r : ChartRel i Q) (p : Idx) :=
  ∀ f : Chart (F p) i → Plane Q (F p), (∀ x, r p x (f x)) → Plot (chartSeeds (F p) i) f

theorem local_rule {p : Idx} (b : Patch i Q) {a : Chart (F p) i}
    {f : Chart (F p) i → Plane Q (F p)}
    (k : b.guard.run p a ≠ 0) (h : ∀ x, b.holds p x (f x)) :
    Near (chartSeeds (F p) i) a (fun x => Active (f x) b.target) ∧
      ∀ c d, Local (chartSeeds (F p) i) a (fun x => normalized (f x) b.target c d) := by
  have g : Near (chartSeeds (F p) i) a (fun x => b.good p x (f x)) :=
    ⟨_,b.guard.poly p,k,h⟩
  refine ⟨g.mono fun _ v => v.1,fun c d => ?_⟩
  by_cases u : c < Q.n ∧ d < Q.n
  · let t : Entries Q := (⟨c,u.1⟩,⟨d,u.2⟩)
    exact ⟨_,_,(b.num t).poly p,(b.den t).poly p,(g.here.2 t).1,g.mono fun _ v => (v.2 t).2⟩
  exact (Local.const 0).congr (g.mono fun _ v => (outside_data v.1 c d u).symm)

theorem transfer_chart {f : Chart ℂ i → Plane Q ℂ} (h : Plot (chartSeeds ℂ i) f) :
    ∃ r : ChartRel i Q, (∀ᶠ p in D, Sections r p) ∧
      ∀ (x : Charts i) (y : Planes Q), (∀ᶠ p in D, r p (x p) (y p)) ↔ pt y = f (cp x) := by
  classical
  choose b g poly nz eval eq using patch_exists h
  choose q qeq using fun a => represent (fun z : Chart ℂ i => dataAt z.val i)
    (seed_rep i) (poly a)
  obtain ⟨T,fin,cover⟩ := compact_cover (fun z : Chart ℂ i => dataAt z.val i) q
    (fun a => by rw [qeq]; exact nz a)
  have pick (x : Charts i) : ∃ a ∈ T, g a (cp x) ≠ 0 := by
    obtain ⟨a,ha,r⟩ := cover (cp x)
    rw [qeq] at r
    exact ⟨a,ha,r⟩
  let r : ChartRel i Q := fun p x y => ∀ a ∈ T, (b a).holds p x y
  have large_guard (x : Charts i) (a) (e : g a (cp x) ≠ 0) :
      ∀ᶠ p in D, (b a).guard.run p (x p) ≠ 0 :=
    (lim_nonzero _).mp (by rw [eval]; exact e)
  have total : ∀ᶠ p in D, ∀ x : Chart (F p) i, ∃ a ∈ T, (b a).guard.run p x ≠ 0 := by
    apply all_seq
    intro x
    obtain ⟨a,u,v⟩ := pick x
    exact (large_guard x a v).mono fun _ y => ⟨a,u,y⟩
  refine ⟨r,?_,?_⟩
  · filter_upwards [total] with p hp
    intro z hz a
    obtain ⟨l,hl,c⟩ := hp a
    exact ⟨_,local_rule (b l) c (fun x => hz x l hl)⟩
  intro x y
  constructor
  · intro ok
    obtain ⟨a,u,v⟩ := pick x
    exact (eq a x y v).mp ((ok.and (large_guard x a v)).mono fun _ e => e.1 a u e.2)
  · intro e
    apply (eventually_all_finite fin).mpr
    intro a _
    by_cases z : g a (cp x) = 0
    · have w := (lim_zero _).mp ((eval a x).trans z)
      exact w.mono fun _ v n => (n v).elim
    exact ((eq a x y z).mpr e).mono fun _ v _ => v

theorem on_chart (x : Planes R) (i : Basis R) (h : Active (pt x) i) :
    ∃ z : Charts i, (∀ᶠ p in D, (z p).val = x p) ∧ (cp z).val = pt x := by
  classical
  let z : Charts i := fun p => if a : Active (x p) i then ⟨_,a⟩ else Classical.arbitrary _
  have e : ∀ᶠ p in D, (z p).val = x p :=
    ((pt_active x i).mp h).mono fun p k => by simp [z,k]
  exact ⟨z,e,pt_eq.mpr e⟩

abbrev Relation (R Q : Corridor) := ∀ p, Plane R (F p) → Plane Q (F p) → Prop

theorem transfer_relation {f : Plane R ℂ → Plane Q ℂ} (h : ChartRegular f) :
    ∃ r : Relation R Q, (∀ᶠ p in D, ∀ u : Plane R (F p) → Plane Q (F p),
      (∀ x, r p x (u x)) → ChartRegular u) ∧
      ∀ (x : Planes R) (y : Planes Q), (∀ᶠ p in D, r p (x p) (y p)) ↔ pt y = f (pt x) := by
  classical
  choose rules hr eq using fun i => transfer_chart (h i)
  let r : Relation R Q := fun p x y => ∀ i, ∀ hi : Active x i, rules i p ⟨x,hi⟩ y
  refine ⟨r,?_,?_⟩
  · filter_upwards [eventually_all.mpr hr] with p hp
    exact fun u hu i => hp i (fun x => u x.val) (fun x => hu _ i x.property)
  intro x y
  constructor
  · intro e
    obtain ⟨i,k⟩ := (pt x).chart
    obtain ⟨z,g,m⟩ := on_chart x i k
    rw [← m]
    apply (eq i z y).mp
    filter_upwards [e,g] with p v w
    rw [← w] at v
    exact v i (z p).property
  · intro e
    apply eventually_all.mpr
    intro i
    by_cases a : Active (pt x) i
    · obtain ⟨z,g,m⟩ := on_chart x i a
      have u := (eq i z y).mpr (by rw [m,e])
      filter_upwards [u,g] with p v w
      intro t
      exact (show z p = ⟨x p,t⟩ from Subtype.ext w) ▸ v
    exact (ev_not (fun w => a ((pt_active x i).mpr w))).mono fun _ k t => (k t).elim

end Richardson.Specialize
#print axioms Richardson.Specialize.transfer_relation
