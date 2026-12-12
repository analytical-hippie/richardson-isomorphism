import FiniteCover

noncomputable section
namespace Richardson.Rows
attribute [local instance] ofMathlib
variable {K : Type} [_root_.Field K] [Infinite K] {R Q : Corridor} {i : Basis R}

abbrev Entries (R : Corridor) := Fin R.n × Fin R.n

def dataAt (x : Plane R K) (i : Basis R) (t : Entries R) :=
  normalized x i t.1.val t.2.val

theorem outside_data {x : Plane R K} (h : Active x i) (a b : ℕ)
    (e : ¬ (a < R.n ∧ b < R.n)) : normalized x i a b = 0 := by
  by_cases l : a < R.n
  · exact x.padded _ (norm_spec h a).1 _ (Nat.le_of_not_lt (fun r => e ⟨l,r⟩))
  rw [norm_unused h (fun g => l (within g))]

theorem seed_rep (i : Basis R) (u : Chart K i → K) (h : chartSeeds K i u) :
    ∃ p : MvPolynomial (Entries R) K,
      ∀ x : Chart K i, MvPolynomial.eval (dataAt x.val i) p = u x := by
  obtain ⟨a,b,rfl⟩ := h
  by_cases e : a < R.n ∧ b < R.n
  · exact ⟨MvPolynomial.X (⟨a,e.1⟩,⟨b,e.2⟩),fun _ => MvPolynomial.eval_X _⟩
  exact ⟨0,fun x => (map_zero _).trans (outside_data x.property a b e).symm⟩

theorem row_span {x y : Plane R K} (h : Active x i)
    (e : ∀ a, y.row (normalized x i a)) {u} (hu : x.row u) : y.row u := by
  have aux (n : ℕ) : ∃ v, x.row v ∧ y.row v ∧
      ∀ t, piv i t → t < n → v t = u t := by
    induction n with
    | zero => exact ⟨_,x.linear.zero,y.linear.zero,fun _ _ ht => False.elim (Nat.not_lt_zero _ ht)⟩
    | succ n ih =>
      obtain ⟨v,vx,vy,m⟩ := ih
      let c := u n - v n
      refine ⟨_,x.linear.combine vx (norm_spec h n).1 c,y.linear.combine vy (e n) c,?_⟩
      intro t ht lt
      rw [(norm_spec h n).2 t ht]
      by_cases tn : t = n
      · subst t; simp [unit,c,add_sub_cancel]
      simp [unit,tn,m t ht (by omega)]
  obtain ⟨v,hv,k,m⟩ := aux R.n
  exact (h.inj hv hu (fun t ht => m t ht (within ht))) ▸ k

theorem data_inj {x y : Plane R K} (h : Active x i) (k : Active y i)
    (e : dataAt x i = dataAt y i) : x = y := by
  have eq (a : ℕ) : normalized x i a = normalized y i a := by
    funext b
    by_cases r : a < R.n ∧ b < R.n
    · exact congrFun e (⟨a,r.1⟩,⟨b,r.2⟩)
    rw [outside_data h a b r,outside_data k a b r]
  apply ext
  intro u
  exact ⟨row_span h (fun a => by rw [eq]; exact (norm_spec k a).1),
    row_span k (fun a => by rw [← eq]; exact (norm_spec h a).1)⟩

def Rational (B : Subring K) (x : Plane R K) :=
  ∃ i, Active x i ∧ ∀ t, dataAt x i t ∈ B

theorem axis_rational (B : Subring K) (i : Basis R) : Rational B (axis K i) := by
  have h := (axis_chart (K := K) i i).mpr rfl
  refine ⟨i,h,fun t => ?_⟩
  unfold dataAt
  by_cases k : piv i t.2.val
  · rw [(norm_spec h _).2 _ k]
    unfold unit
    split
    · exact B.one_mem
    · exact B.zero_mem
  rw [show normalized (axis K i) i t.1.val t.2.val = 0 from (norm_spec h _).1 _ k]
  exact B.zero_mem

theorem rational_finite (B : Subring K) [Finite B] :
    {x : Plane R K | Rational B x}.Finite := by
  let D := fun i : Basis R => {x : Plane R K | Active x i ∧ ∀ t, dataAt x i t ∈ B}
  have fin (i : Basis R) : (D i).Finite := by
    let f : D i → Entries R → B := fun x t => ⟨dataAt x.val i t,x.property.2 t⟩
    apply Finite.of_injective f
    intro x y e
    exact Subtype.ext (data_inj x.property.1 y.property.1
      (funext fun t => congrArg Subtype.val (congrFun e t)))
  exact (Set.finite_iUnion fin).subset (fun _ h => Set.mem_iUnion.mpr h)

theorem local_patch {A : Type} {S : Seeds A K} {x : A → Plane R K} (h : Plot S x) (a : A) :
    ∃ L : Set K, L.Finite ∧ Near S a (fun u =>
      ∀ B : Subring K, Finite B → L ⊆ B → RationalAt S B u → Rational B (x u)) := by
  obtain ⟨i,op,g⟩ := h a
  choose l fl hl using fun t : Entries R => local_control (g t.1.val t.2.val)
  refine ⟨⋃ t, l t, Set.finite_iUnion fl,(op.meet (near_all hl)).mono ?_⟩
  intro u hu B f sub r
  exact ⟨i,hu.1,fun t => hu.2 t B f ((Set.subset_iUnion l t).trans sub) r⟩

theorem chart_control (i : Basis R) {f : Plane R K → Plane Q K} (hf : ChartRegular f) :
    ∃ L : Set K, L.Finite ∧ ∀ B : Subring K, Finite B → L ⊆ B →
      ∀ x : Chart K i, (∀ t, dataAt x.val i t ∈ B) → Rational B (f x.val) := by
  choose l fl p hp np usep using local_patch (hf i)
  choose q eq using fun x => represent (fun a : Chart K i => dataAt a.val i) (seed_rep i) (hp x)
  obtain ⟨T,ft,w⟩ := compact_cover (fun a : Chart K i => dataAt a.val i) q
    (fun a => by rw [eq]; exact np a)
  refine ⟨⋃ a ∈ T, l a,ft.biUnion (fun a _ => fl a),?_⟩
  intro B fin sub x r
  obtain ⟨a,ha,k⟩ := w x
  rw [eq] at k
  apply usep a x k B fin ((Set.subset_biUnion_of_mem ha).trans sub)
  rintro u ⟨c,d,rfl⟩
  by_cases cd : c < R.n ∧ d < R.n
  · exact r (⟨c,cd.1⟩,⟨d,cd.2⟩)
  dsimp only
  rw [outside_data x.property c d cd]
  exact B.zero_mem

theorem field_of_definition {f : Plane R K → Plane Q K} (hf : Regular f) :
    ∃ L : Set K, L.Finite ∧ ∀ B : Subring K, Finite B → L ⊆ B →
      ∀ x, Rational B x → Rational B (f x) := by
  choose l fl ctl using fun i => chart_control i ((regular_iff _).mp hf)
  refine ⟨⋃ i, l i,Set.finite_iUnion fl,?_⟩
  rintro B fB sub x ⟨i,hi,r⟩
  exact ctl i B fB ((Set.subset_iUnion l i).trans sub) ⟨x,hi⟩ r

end Richardson.Rows
#print axioms Richardson.Rows.field_of_definition
#print axioms Richardson.Rows.rational_finite
