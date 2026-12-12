import LineSupport
import LocallyFinite

/-! Pull target contractions back through an isomorphism matching axes.
The two affine charts on an exchange line glue by inversion. -/
noncomputable section
namespace Richardson.Rows
attribute [local instance] ofMathlib
variable {K : Type} [_root_.Field K] [Infinite K] {R Q : Corridor} {i j : Basis R}
  {a b : ℕ} {e : Iso R Q K}

def safe (t : K) : K := by
  classical
  exact if t = 1 then 1 else 1-t

theorem safe_ne (t : K) : safe t ≠ 0 := by
  unfold safe
  split
  · exact one_ne_zero
  · exact sub_ne_zero.mpr (Ne.symm ‹_›)

def extras (K : Type) [_root_.Field K] [Infinite K] : Seeds (K × K) K :=
  fun f => f = (fun p => safe p.1) ∨ f = Prod.snd

theorem pull_safe (s : K) : PullAt (two K) (extras K) (0,s) id := by
  rintro u (rfl|rfl)
  · have p : Polynomial (two K) (fun z => 1 + (-1 : K)*z.1) :=
      .add (.const _) (.mul (.const _) firstPoly)
    have g := p.localAt (0,s)
    apply g.congr
    refine (g.open_ne (by simp)).mono ?_
    intro z h
    have n : z.1 ≠ 1 := fun w => h (by simp [w])
    simp [safe,n,sub_eq_add_neg]
  · exact secondPoly.localAt _

def swing (e : Iso R Q K) (k : Basis Q) (u : Plane R K) (i : Basis R) (p : K × K) :=
  e.b (act (shrink k (safe p.1) (safe_ne _)) (e.f (curve u i p.2)))

theorem swing_zero (k : Basis Q) (u : Plane R K) (i : Basis R) (s : K) :
    swing e k u i (0,s) = curve u i s := by
  have eq : shrink k (safe (0 : K)) (safe_ne _) = Scale.unity K := by
    exact ext_scale (fun d => by simp [shrink,safe,Scale.unity])
  simp only [swing,eq,act_id,e.left]

theorem swing_end (h : Matched e) (k : Basis Q) (u : Plane R K) (i : Basis R) (t : K) :
    swing e k u i (t,0) = axis K i := by
  obtain ⟨l,hl⟩ := (h (axis K i)).mp ⟨i,rfl⟩
  simp only [swing,curve_zero,hl,act_axis]
  rw [← hl,e.left]

theorem swing_plot (e : Iso R Q K) (k : Basis Q) {u : Plane R K} (hu : Active u i) :
    Plot (extras K) (swing e k u i) := by
  have p : Plot (extras K) (fun z => curve u i z.2) := by
    intro z
    refine ⟨i,Near.all (fun _ => curve_active hu _),?_⟩
    intro c d
    by_cases hd : piv i d
    · exact (Local.const _).congr
        (Near.all fun t => ((norm_spec (curve_active hu t.2) c).2 _ hd).symm)
    exact ((Polynomial.coord (.inr rfl) : Polynomial (extras K) Prod.snd).localAt z
      |>.mul (Local.const (normalized u i c d))).congr
      (Near.all fun t => (norm_curve hu c d hd t.2).symm)
  apply e.back
  refine plot_act (e.reg p) (s := fun z => shrink k (safe z.1) (safe_ne _)) ?_
  intro z d
  by_cases a : piv k d
  · simp only [shrink,if_pos a]
    exact Local.const _
  simp only [shrink,if_neg a]
  exact (Polynomial.coord (.inl rfl)).localAt _

theorem swing_chart (e : Iso R Q K) (k : Basis Q) {u : Plane R K} (w : Swap i j a b)
    (hu : Active u i) (sup : ∀ l, Active u l → l = i ∨ l = j) (s : K) :
    InChart (two K) (swing e k u i) (0,s) i := by
  have v := supported_chart (p := (0,s)) w (swing_plot e k hu)
    (by rw [swing_zero]; exact curve_active hu s)
    (by rw [swing_zero]; exact curve_only sup s)
  exact ⟨(pull_safe s).near v.1,fun c d => (pull_safe s).rat (v.2 c d)⟩

theorem swing_pencil (h : Matched e) (k : Basis Q) (w : Swap i j a b) :
    Pencil w (swing e k (link K w) i) (swing e k (link K w) j) := by
  exact ⟨swing_chart e k w (link_left K w) (link_only K w),
    swing_chart e k w.symm (link_right K w) (fun l g => (link_only K w l g).symm),
    swing_end h k _ _,swing_end h k _ _,
    fun t s hs => by simp only [swing,link_reciprocal w s hs],
    fun s => by unfold entry; rw [swing_zero,link_param]⟩

theorem target_hit (u : Plane R K) (k : Basis Q) (hk : Active (e.f u) k)
    {l : Basis R} (hl : e.b (axis K k) = axis K l) :
    Almost (fun t => Active (swing e k u i (t,1)) l) := by
  have p := e.back (plot_curve hk)
  obtain ⟨j,hj,_⟩ := p (0 : K)
  have v := hj.here
  dsimp only at v
  rw [curve_zero,hl] at v
  obtain rfl := (axis_chart _ _).mp v
  have tr : PullAt (UniSeeds K) (UniSeeds K) 1 (fun t => 1-t) := by
    rintro z rfl
    have m : Polynomial (UniSeeds K) (fun t => 1 + (-1 : K)*t) :=
      .add (.const _) (.mul (.const _) (.coord rfl))
    simpa [sub_eq_add_neg] using m.localAt 1
  have near : Near (UniSeeds K) ((fun t : K => 1-t) 1)
      (fun t => Active (e.b (curve (e.f u) k t)) j) := by simpa using hj
  have ne : Almost (fun t : K => t ≠ 1) := ⟨[1],by simp⟩
  refine ((almost_near (tr.near near)).meet ne).mono ?_
  intro t ht
  have q := ht.1
  rw [curve_unit (sub_ne_zero.mpr (Ne.symm ht.2))] at q
  simpa only [swing,curve_one,safe,if_neg ht.2] using q

theorem singleton_axis {x : Plane R K} {i : Basis R} (h : Active x i)
    (u : ∀ k, Active x k → k = i) : x = axis K i := by
  apply eq_axis h
  intro v hv b nb
  by_contra n
  obtain ⟨a,ia,_,y,hy,eq,yb⟩ := detect x.linear x.padded h hv n
  have w := pivot x.linear h hy eq ia yb
  obtain ⟨k,hk⟩ := x.interval _ w
  have act : Active x k := by unfold Active; rwa [← hk]
  exact nb (by rw [← u k act,← hk]; exact .inr rfl)

variable [IsAlgClosed K]

theorem marked_edge (h : Matched e) (f : Bij (Basis R) (Basis Q))
    (eq : ∀ l, e.f (axis K l) = axis K (f.f l)) (edge : Adj i j) :
    Adj (f.f i) (f.f j) := by
  obtain ⟨a,b,w⟩ := adj_swap edge
  let z := link K w
  have sup (k) (hk : Active (e.f z) k) : k = f.f i ∨ k = f.f j := by
    have g : e.b (axis K k) = axis K (f.b k) := by rw [← e.left (axis K (f.b k)),eq,f.right]
    have a' := (swing_pencil h k w).support 1 (target_hit z k hk g)
    rcases a' with u|u
    · exact .inl (by rw [← u,f.right])
    · exact .inr (by rw [← u,f.right])
  have notaxis : ¬ AxisPoint (e.f z) := by
    intro m
    obtain ⟨l,hl⟩ := (h z).mpr m
    have p : Active z i := link_left K w
    have q : Active z j := link_right K w
    rw [hl,axis_chart] at p q
    exact edge.1 (p.trans q.symm)
  have both (l k : Basis Q) (a' : ∀ m, Active (e.f z) m → m = l ∨ m = k) :
      Active (e.f z) l := by
    by_contra bad
    have only := fun m u => (a' m u).resolve_left (fun e' => bad (e' ▸ u))
    obtain ⟨r,hr⟩ := (e.f z).chart
    exact notaxis ⟨r,singleton_axis hr (fun m u => (only m u).trans (only r hr).symm)⟩
  have l := both _ _ sup
  have r := both _ _ (fun m u => (sup m u).symm)
  apply (pair_iff K _ _).mp
  refine ⟨fun ne => edge.1 (by simpa only [f.left] using congrArg f.b ne),e.f z,fun k => ⟨sup k,?_⟩⟩
  rintro (rfl|rfl) <;> assumption

theorem matched_graph (h : Matched e) : Nonempty (GraphIso R Q) := by
  obtain ⟨f,eq⟩ := h.bij
  have inv (j) : e.rev.f (axis K j) = axis K (f.rev.f j) := by
    have a := eq (f.b j)
    rw [f.right] at a
    rw [← a]
    exact e.left _
  refine ⟨⟨f,fun i j => ⟨marked_edge h f eq,fun d => ?_⟩⟩⟩
  simpa only [Bij.rev,f.left] using marked_edge h.rev f.rev inv d

theorem marked_converse (v : Valid R) (w : Valid Q) (h : Matched e) :
    SemiIsomorphic (full R) (full Q) := by
  obtain ⟨g⟩ := matched_graph h
  exact from_graph v w g

theorem finite_closure_conjecture (F : Type) [_root_.Field F] [Finite F] :
    FlagConjecture15 (AlgebraicClosure F) := by
  intro R Q v w iso
  obtain ⟨_,h,_⟩ := finite_closure_axes v w iso
  exact marked_converse v w h

end Richardson.Rows
#check Richardson.Rows.finite_closure_conjecture
#print axioms Richardson.Rows.marked_converse
#print axioms Richardson.Rows.finite_closure_conjecture
