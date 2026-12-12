import PivotChange

noncomputable section
namespace Richardson.Rows
attribute [local instance] ofMathlib
variable {K : Type} [_root_.Field K] [Infinite K] {R : Corridor} {i j : Basis R}
  {a b : ℕ} {x y : K × K → Plane R K}

def entry (x : K × K → Plane R K) (i : Basis R) (a b : ℕ) : Fn K :=
  fun z => normalized (x z) i a b

structure Pencil (w : Swap i j a b) (x y : K × K → Plane R K) : Prop where
  left : ∀ s, InChart (two K) x (0,s) i
  right : ∀ s, InChart (two K) y (0,s) j
  start : ∀ t, x (t,0) = axis K i
  stop : ∀ t, y (t,0) = axis K j
  glue : ∀ t s, s ≠ 0 → x (t,s) = y (t,Inv.inv s)
  base : ∀ s, entry x i a b (0,s) = s

variable {w : Swap i j a b}
theorem Pencil.overlap (h : Pencil w x y) {s : K} (hs : s ≠ 0) :
    Almost (fun t => Active (x (t,s)) i ∧ Active (x (t,s)) j) := by
  have l := almost_near ((pullV s 0).near (h.left s).1)
  have r := almost_near ((pullV (Inv.inv s) 0).near (h.right _).1)
  exact (l.meet r).mono (fun t k => ⟨k.1,by rw [h.glue t s hs]; exact k.2⟩)

theorem axis_entry (i : Basis R) (c d) (hd : ¬ piv i d) :
    normalized (axis K i) i c d = 0 :=
  (norm_spec ((axis_chart i i).mpr rfl) c).1 d hd

theorem Pencil.start_zero (h : Pencil w x y) (c d) (hd : ¬ piv i d) :
    Almost (fun t => entry x i c d (t,0) = 0) :=
  ⟨[],fun t _ => by dsimp only [entry]; rw [h.start]; exact axis_entry _ _ _ hd⟩

theorem Pencil.end_zero (h : Pencil w x y) (c d) (hd : ¬ piv j d) :
    Almost (fun t => entry y j c d (t,0) = 0) :=
  ⟨[],fun t _ => by dsimp only [entry]; rw [h.stop]; exact axis_entry _ _ _ hd⟩

variable [IsAlgClosed K]

theorem Pencil.away_row (h : Pencil w x y) (d) (hd : ¬ piv i d) (db : d ≠ b) (s : K) :
    Almost (fun t => entry x i a d (t,s) = 0) := by
  have nd : ¬ piv j d := by rw [← swap_mask w]; exact fun k => hd (k.resolve_right db).1
  have m : TwoEnds (entry x i a d) (entry y j b d) (entry x i a b) := by
    refine ⟨fun r => (h.left r).2 _ _,fun r => (h.right r).2 _ _,
      fun r => (h.left r).2 _ _,h.base,h.start_zero a d hd,h.end_zero b d nd,?_⟩
    intro r hr
    exact (h.overlap hr).mono (fun t k => by
      unfold entry
      rw [← h.glue t r hr]
      exact row_pivot w k.1 k.2 d)
  exact m.vanish s

theorem Pencil.away_col (h : Pencil w x y) (c) (hc : piv i c) (ca : c ≠ a) (s : K) :
    Almost (fun t => entry x i c b (t,s) = 0) := by
  have nb : ¬ piv i b := by simp [piv,w.xb]
  have na : ¬ piv j a := by simp [piv,w.ya]
  have m : TwoEnds (entry x i c b) (fun z => (-1 : K)*entry y j c a z) (entry x i a b) := by
    refine ⟨fun r => (h.left r).2 _ _,fun r => (Local.const _).mul ((h.right r).2 _ _),
      fun r => (h.left r).2 _ _,h.base,h.start_zero c b nb,
      (h.end_zero c a na).mono (by intro t k; rw [k,mul_zero]),?_⟩
    intro r hr
    refine (h.overlap hr).mono ?_
    intro t k
    unfold entry
    rw [← h.glue t r hr,neg_one_mul]
    have g := row_eq w k.1 k.2 hc a
    rw [(norm_spec k.1 c).2 a w.xa,show unit K c a = 0 from if_neg (Ne.symm ca)] at g
    have u := row_pivot w k.1 k.2 a
    rw [(norm_spec k.1 a).2 _ w.xa,show unit K a a = 1 from if_pos rfl] at u
    rw [eq_neg_of_add_eq_zero_left g.symm,neg_neg,mul_left_comm,← u,mul_one]
  exact m.vanish s

theorem Pencil.off (h : Pencil w x y) (c d) (hc : piv i c) (hd : ¬ piv i d)
    (off : c ≠ a ∨ d ≠ b) (s : K) : Almost (fun t => entry x i c d (t,s) = 0) := by
  by_cases ca : c = a
  · subst c; exact h.away_row d hd (off.resolve_left (not_not.mpr rfl)) s
  by_cases db : d = b
  · subst d; exact h.away_col c hc ca s
  have m : TwoEnds (entry x i c d) (fun z => z.2 * entry y j c d z) (fun z => z.2) := by
    refine ⟨fun r => (h.left r).2 _ _,fun r =>
      (secondPoly.localAt _).mul ((h.right r).2 _ _),fun r => secondPoly.localAt _,
      fun _ => rfl,h.start_zero c d hd,⟨[],fun _ _ => zero_mul _⟩,?_⟩
    intro r hr
    refine ((h.overlap hr).meet (h.away_col c hc ca r)).mono ?_
    intro t k
    have e := k.2
    unfold entry at *
    rw [← h.glue t r hr,row_eq w k.1.1 k.1.2 hc d,e,zero_mul,add_zero,mul_inv_cancel_left₀ hr]
  exact m.vanish s

end Richardson.Rows
#print axioms Richardson.Rows.Pencil.off
