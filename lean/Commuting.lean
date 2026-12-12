import Contraction

/-!
Central observation. Commuting column actions suffice. Neither column
action has to be maximal and no extension to projective space is used.
-/
namespace Richardson.Rows
open Field
variable {R Q : Corridor} {K : Type} [Field K] {e : Iso R Q K}

def InPosition (e : Iso R Q K) :=
  ∀ (s t : Scale K) (x : Plane R K),
    act s (e.b (act t (e.f x))) = e.b (act t (e.f (act s x)))

theorem InPosition.symm (h : InPosition e) : InPosition e.rev := by
  intro t s y
  change act t (e.f (act s (e.b y))) = e.f (act s (e.b (act t y)))
  have a := congrArg e.f (h s t (e.b y))
  rw [e.right,e.right] at a
  exact a.symm

theorem axis_image (h : InPosition e) (i : Basis R) : ∃ j, e.f (axis K i) = axis K j := by
  let y := e.f (axis K i)
  obtain ⟨j,hj⟩ := y.chart
  refine ⟨j,constant_is_axis (x := y) hj ?_⟩
  let z := fun t => e.b (curve y j t)
  have pl : Plot (lineSeeds (fun t : K => t)) z := e.back (plot_curve hj)
  have onAxes (t : K) (ht : t ≠ 0) : ∃ k, z t = axis K k := by
    apply (fixed _).1
    intro s
    unfold z y
    rw [curve_unit ht,h,act_axis]
  intro t ht
  have a := congrArg e.f (axes_constant pl onAxes ht one_ne)
  unfold z at a
  rwa [e.right,e.right,curve_one] at a

theorem fixed_other (h : InPosition e) (s : Scale K) (j : Basis Q) :
    e.f (act s (e.b (axis K j))) = axis K j := by
  obtain ⟨i,hi⟩ := axis_image h.symm j
  change e.b (axis K j) = axis K i at hi
  rw [hi,act_axis,← hi,e.right]

/-- A commuting transported action fixes every coordinate point and
therefore preserves membership in every pivot chart. -/
theorem keep_chart (h : InPosition e) (s : Scale K) {y : Plane Q K} {j} (hy : Active y j) :
    Active (e.f (act s (e.b y))) j := by
  let f := fun z => e.f (act s (e.b z))
  have reg : Regular f := fun a => e.reg (regular_act s (e.back a))
  obtain ⟨t,p⟩ := contract_hit reg hy (fixed_other h s j)
  have a := h.symm t s y
  change act t (f y) = f (act t y) at a
  rw [← a,active_act] at p
  exact p

theorem transport_chart (h : InPosition e) {i j} (eq : e.f (axis K i) = axis K j)
    {x} (hx : Active x i) : Active (e.f x) j := by
  obtain ⟨s,p⟩ := contract_hit e.reg hx eq
  have a := keep_chart h s.rev p
  rwa [e.left,act_inv] at a

theorem transport_iff (h : InPosition e) {i j} (eq : e.f (axis K i) = axis K j)
    (x) : Active (e.f x) j ↔ Active x i := by
  refine ⟨?_,transport_chart h eq⟩
  intro hx
  have inv : e.rev.f (axis K j) = axis K i := by rw [← eq]; exact e.left _
  have p := transport_chart h.symm inv hx
  change Active (e.b (e.f x)) i at p
  rwa [e.left] at p

theorem axis_bijection (h : InPosition e) :
    ∃ b : Bij (Basis R) (Basis Q), ∀ i, e.f (axis K i) = axis K (b.f i) := by
  let f := fun i => Classical.choose (axis_image h i)
  let g := fun j => Classical.choose (axis_image h.symm j)
  have a (i) : e.f (axis K i) = axis K (f i) := Classical.choose_spec (axis_image h i)
  have b (j) : e.b (axis K j) = axis K (g j) := Classical.choose_spec (axis_image h.symm j)
  have l (i) : g (f i) = i := unique_axis (K := K) (by rw [← b,← a,e.left])
  have r (j) : f (g j) = j := unique_axis (K := K) (by rw [← a,← b,e.right])
  exact ⟨⟨f,g,l,r⟩,a⟩

theorem map_edge (h : InPosition e) (b : Bij (Basis R) (Basis Q))
    (eq : ∀ i, e.f (axis K i) = axis K (b.f i)) {i j} (edge : Adj i j) :
    Adj (b.f i) (b.f j) := by
  obtain ⟨ne,x,hx⟩ := (pair_iff K i j).2 edge
  apply (pair_iff K _ _).1
  refine ⟨fun u => ne (by simpa only [b.left] using congrArg b.b u),e.f x,?_⟩
  intro k
  have a := transport_iff h (eq (b.b k)) x
  rw [b.right,hx] at a
  have inv (l) : b.b k = l ↔ k = b.f l := by
    constructor
    · intro u; rw [← u,b.right]
    · intro u; rw [u,b.left]
  rwa [inv,inv] at a

theorem commuting_graph (h : InPosition e) : Nonempty (GraphIso R Q) := by
  obtain ⟨b,eq⟩ := axis_bijection h
  have inv (j) : e.rev.f (axis K j) = axis K (b.rev.f j) := by
    have p := eq (b.b j)
    rw [b.right] at p
    rw [← p]
    exact e.left _
  refine ⟨⟨b,fun i j => ⟨map_edge h b eq,?_⟩⟩⟩
  intro a
  have p := map_edge h.symm b.rev inv a
  simpa only [Bij.rev,b.left] using p

theorem commuting_converse (v : Valid R) (w : Valid Q) (e : Iso R Q K)
    (h : InPosition e) : SemiIsomorphic (full R) (full Q) := by
  obtain ⟨g⟩ := commuting_graph h
  exact from_graph v w g

end Richardson.Rows
#check Richardson.Rows.commuting_converse
#print axioms Richardson.Rows.commuting_converse
