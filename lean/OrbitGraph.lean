import PluckerAction

/-!
Recover the basis graph using minimal orbits and closed invariant sets.
A single column degeneration deletes the coordinates with an unwanted bit.
Iterating this operation avoids any orbit dimension calculation.
-/
namespace Richardson
variable {R : Corridor} {X C : Type} [OfNat C 0] [OfNat C 1] [Mul C] [Add C] [Sub C]

abbrev Basis (R : Corridor) := {i : Path // Allowed R i}

def Adj (i j : Basis R) : Prop :=
  i ≠ j ∧ ∃ a : Nat, ∀ t, t < R.n → step i.val t = 1 → step j.val t = 0 → t = a

theorem differs {i j : Basis R} (ne : i ≠ j) :
    ∃ t, t < R.n ∧ step i.val t = 1 ∧ step j.val t = 0 := by
  apply Classical.byContradiction
  intro h
  have hi := i.property.1
  have hj := j.property.1
  have gap (t s : Nat) (ht : t ≤ s) (hs : s ≤ R.n) :
      j.val t - i.val t ≤ j.val s - i.val s := by
    induction s with
    | zero => have : t = 0 := by omega
              subst t
              omega
    | succ s ih =>
      by_cases he : t = s + 1
      · subst t
        omega
      specialize ih (by omega) (by omega)
      have hn : ¬(step i.val s = 1 ∧ step j.val s = 0) :=
        fun hh => h ⟨s,hs,hh⟩
      have a := hi.bit s
      have b := hj.bit s
      unfold step at *
      omega
  apply ne
  apply Subtype.ext
  funext t
  by_cases ht : t ≤ R.n
  · have a := gap 0 t (Nat.zero_le _) ht
    have b := gap t R.n ht (Nat.le_refl _)
    rw [hi.start, hj.start] at a
    rw [hi.finish _ (Nat.le_refl _), hj.finish _ (Nat.le_refl _)] at b
    omega
  · rw [hi.finish t (by omega), hj.finish t (by omega)]

theorem common_bits {i j k : Basis R} (adj : Adj i j)
    (agree : ∀ t, t < R.n → step i.val t = step j.val t → step k.val t = step i.val t) :
    k = i ∨ k = j := by
  by_cases hi : i = k
  · exact .inl hi.symm
  by_cases hj : k = j
  · exact .inr hj
  obtain ⟨a,ha⟩ := adj.2
  obtain ⟨b,hb,ib,kb⟩ := differs hi
  obtain ⟨c,hc,kc,jc⟩ := differs hj
  have jb := j.property.1.bit b
  have ic := i.property.1.bit c
  have e : step i.val b ≠ step j.val b := fun he => by have := agree b hb he; omega
  have f : step i.val c ≠ step j.val c := fun he => by have := agree c hc he; omega
  have u := ha b hb ib (by omega)
  have v := ha c hc (by omega) jc
  rw [u] at kb
  rw [v] at kc
  omega

variable (G : Presentation R X C)
def Has (x : X) (i : Basis R) := ∃ p, G.lift x p ∧ p i.val ≠ 0

noncomputable def vertex (i : Basis R) : X := Classical.choose (G.axes i.val i.property)

variable {G}
theorem has_iff {x : X} {p} (hp : G.lift x p) (i : Basis R) :
    Has G x i ↔ p i.val ≠ 0 := by
  constructor
  · rintro ⟨q,hq,h⟩ e
    obtain ⟨c,_,hc⟩ := G.proportional hq hp
    exact h (by rw [hc, e, G.sc.mul_zero])
  · exact fun h => ⟨p,hp,h⟩

theorem has_some (G : Presentation R X C) (x : X) : ∃ i, Has G x i := by
  obtain ⟨p,hp⟩ := G.exists_lift x
  obtain ⟨i,hi⟩ := G.nonempty hp
  exact ⟨⟨i,Classical.byContradiction (fun h => hi (G.outside hp i h))⟩,p,hp,hi⟩

theorem at_vertex (G : Presentation R X C) (i j : Basis R) :
    Has G (vertex G i) j ↔ j = i := by
  obtain ⟨p,hp,h⟩ := Classical.choose_spec (G.axes i.val i.property)
  exact (has_iff hp j).trans ((h j.val).trans ⟨Subtype.ext, congrArg Subtype.val⟩)

theorem vertex_inj {i j : Basis R} (h : vertex G i = vertex G j) : i = j := by
  have e := (at_vertex G i i).2 rfl
  rw [h] at e
  exact (at_vertex G j i).1 e

theorem only_vertex {x : X} {i : Basis R} (h : ∀ j, Has G x j → j = i) :
    x = vertex G i := by
  obtain ⟨j,hj⟩ := has_some G x
  have he := h j hj
  subst j
  obtain ⟨p,hp,hi⟩ := hj
  obtain ⟨q,hq,eq⟩ := Classical.choose_spec (G.axes i.val i.property)
  obtain ⟨c,hc,hci⟩ := G.sc.divide ((eq i.val).2 rfl) hi
  refine G.unique hp hq ⟨c,hc,?_⟩
  intro k
  by_cases hk : k = i.val
  · subst k
    exact hci.symm
  have pk : p k = 0 := Classical.byContradiction fun ne =>
    hk (congrArg Subtype.val (h ⟨k,Classical.byContradiction fun hh => ne (G.outside hp k hh)⟩
      ⟨p,hp,ne⟩))
  have qk : q k = 0 := Classical.byContradiction fun ne => hk ((eq k).1 ne)
  rw [pk,qk,G.sc.mul_zero]

omit [Add C] [Sub C] in
theorem scale_nz (sc : Scalars C) {s : Nat → C} (hs : ∀ j, s j ≠ 0)
    (i : Path) (p : C) (n : Nat) :
    scaleColumns (fun j u => s j * u) i p n ≠ 0 ↔ p ≠ 0 := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih =>
    rw [scaleColumns]
    split
    · exact Iff.trans ⟨fun h e => h (by rw [e,sc.mul_zero]), sc.nonzero (hs _)⟩ ih
    · exact ih

theorem column_has {f} (hf : Column G f) (x : X) (i : Basis R) :
    Has G (f x) i ↔ Has G x i := by
  obtain ⟨s,hs,h⟩ := hf
  obtain ⟨p,hp⟩ := G.exists_lift x
  obtain ⟨q,hq,c,hc,e⟩ := h x p hp
  rw [has_iff hp,has_iff hq,e]
  exact Iff.trans ⟨fun hn hh => hn (by rw [hh,G.sc.mul_zero]), G.sc.nonzero hc⟩
    (scale_nz G.sc hs i.val (p i.val) R.n)

abbrev ClosedSets (X : Type) := (X → Prop) → Prop

def Stable (S : Maps X) (U : X → Prop) := ∀ f, S f → ∀ x, U x → U (f x)
def Below (F : ClosedSets X) (S : Maps X) (x y : X) :=
  ∀ U, F U → Stable S U → U x → U y
def Minimal (F : ClosedSets X) (S : Maps X) (x : X) :=
  ∀ y, Below F S x y → y = x

/-- Specialization is required just for curves with each coordinate constant
or t times a constant, and with a nonzero value at the origin. -/
structure Geometry (G : Presentation R X C) (F : ClosedSets X) : Prop where
  hyper : ∀ i, F (fun x => ¬ Has G x i)
  realize : ∀ s : Nat → C, (∀ j, s j ≠ 0) →
    ∃ f, Column G f ∧ ∀ x p, G.lift x p → G.lift (f x) (scaled R s p)
  rescale : ∀ {x p}, G.lift x p → ∀ c : C, c ≠ 0 → G.lift x (fun i => c * p i)
  specialize : ∀ U, F U → ∀ q : C → Coords C,
    (∀ i, ∃ a, (∀ t, q t i = a) ∨ (∀ t, q t i = t * a)) →
    (∃ i, q 0 i ≠ 0) → (∀ t, t ≠ 0 → ∃ x, U x ∧ G.lift x (q t)) →
    ∃ x, U x ∧ G.lift x (q 0)
  exchange : ∀ x i j, Has G x i → Has G x j → i ≠ j →
    ∃ k, Has G x k ∧ Adj i k


omit [Add C] [Sub C] in
theorem scale_one (sc : Scalars C) (i : Path) (a : Nat) (t p : C) (n : Nat) :
    scaleColumns (fun j u => (if j = a then t else 1) * u) i p n =
      if a < n ∧ step i a = 1 then t * p else p := by
  induction n with
  | zero => simp [scaleColumns]
  | succ n ih =>
    rw [scaleColumns, ih]
    by_cases h : n = a
    · subst n
      simp
    · have he : a < n + 1 ↔ a < n := by omega
      simp [h,sc.one_mul,he]

variable {F : ClosedSets X}

theorem cut (g : Geometry G F) {U} (hu : F U) (hs : Stable (Column G) U)
    {x : X} (hx : U x) {a : Nat} (ha : a < R.n) {i} (hi : Has G x i) :
    ∃ y, U y ∧ ∀ j, Has G y j ↔ Has G x j ∧ step j.val a = step i.val a := by
  obtain ⟨p,hp,hpi⟩ := hi
  let q : C → Coords C := fun t j => if step j a = step i.val a then p j else t * p j
  have form (j : Path) : ∃ b, (∀ t, q t j = b) ∨ (∀ t, q t j = t * b) := by
    refine ⟨p j,?_⟩
    by_cases he : step j a = step i.val a
    · exact .inl (fun _ => if_pos he)
    · exact .inr (fun _ => if_neg he)
  have gen (t : C) (ht : t ≠ 0) : ∃ y, U y ∧ G.lift y (q t) := by
    obtain ⟨v,hv,ev⟩ := G.sc.divide ht G.sc.one_ne
    have tv : t * v = 1 := by
      apply G.sc.cancel ht
      rw [← G.sc.assoc,ev]
      have e := G.sc.assoc t (1 : C) t
      rw [G.sc.one_mul] at e
      have r : t * 1 = t := by
        apply G.sc.cancel ht
        rw [← e]
      rw [r,G.sc.one_mul]
    let w := if step i.val a = 1 then v else t
    have hw : w ≠ 0 := by unfold w; split <;> assumption
    obtain ⟨f,hf,hf'⟩ := g.realize (fun j => if j = a then w else 1)
      (fun j => by by_cases he : j = a <;> simp [he,hw,G.sc.one_ne])
    refine ⟨f x,hs f hf x hx,?_⟩
    have lift := hf' x p hp
    have val (j : Path) : scaled R (fun l => if l = a then w else 1) p j =
        if step j a = 1 then w * p j else p j := by
      unfold scaled
      rw [scale_one G.sc]
      simp [ha]
    by_cases one : step i.val a = 1
    · have eq : q t = fun j => t * scaled R (fun l => if l = a then w else 1) p j := by
        funext j
        rw [val]
        by_cases hj : step j a = 1
        · simp [q,w,one,hj,G.sc.assoc,tv,G.sc.one_mul]
        · simp [q,one,hj]
      rw [eq]
      exact g.rescale lift t ht
    · have eq : q t = scaled R (fun l => if l = a then w else 1) p := by
        funext j
        rw [val]
        by_cases hj : Allowed R j
        · have b := hj.1.bit a
          have c := i.property.1.bit a
          by_cases d : step j a = 1
          · simp [q,w,one,d,Ne.symm one]
          · have e : step j a = step i.val a := by omega
            simp [q,d,e,one]
        · simp [q,G.outside hp j hj,G.sc.mul_zero]
      rw [eq]
      exact lift
  obtain ⟨y,hy,py⟩ := g.specialize U hu q form ⟨i.val,by simpa [q] using hpi⟩ gen
  refine ⟨y,hy,fun j => ?_⟩
  rw [has_iff py,has_iff hp]
  by_cases h : step j.val a = step i.val a <;> simp [q,h,G.sc.zero_mul]

/-- Keep precisely those coordinates agreeing on every common bit. -/
theorem face (g : Geometry G F) {U} (hu : F U) (hs : Stable (Column G) U)
    {x : X} (hx : U x) {i j} (hi : Has G x i) (hj : Has G x j) (n : Nat) (hn : n ≤ R.n) :
    ∃ y, U y ∧ Has G y i ∧ Has G y j ∧ ∀ k, Has G y k →
      ∀ t, t < n → step i.val t = step j.val t → step k.val t = step i.val t := by
  induction n with
  | zero => exact ⟨x,hx,hi,hj,fun _ _ _ h => by omega⟩
  | succ n ih =>
    obtain ⟨y,hy,yi,yj,h⟩ := ih (by omega)
    by_cases e : step i.val n = step j.val n
    · obtain ⟨z,hz,a⟩ := cut g hu hs hy hn yi
      refine ⟨z,hz,(a i).2 ⟨yi,rfl⟩,(a j).2 ⟨yj,e.symm⟩,?_⟩
      intro k hk t ht he
      obtain ⟨yk,ek⟩ := (a k).1 hk
      by_cases te : t = n
      · subst t
        exact ek
      exact h k yk t (by omega) he
    · refine ⟨y,hy,yi,yj,?_⟩
      intro k hk t ht he
      have ne : t ≠ n := by intro a; subst t; contradiction
      exact h k hk t (by omega) he

theorem subset_below (g : Geometry G F) {x y : X} (h : Below F (Column G) x y)
    (i) (hi : Has G y i) : Has G x i := by
  apply Classical.byContradiction
  intro hn
  exact h _ (g.hyper i) (fun f hf z hz e => hz ((column_has hf z i).1 e)) hn hi

theorem below_vertex (g : Geometry G F) (x : X) (i : Basis R) :
    Below F (Column G) x (vertex G i) ↔ Has G x i := by
  refine ⟨fun h => subset_below g h i ((at_vertex G i i).2 rfl),?_⟩
  intro hi U hu hs hx
  obtain ⟨y,hy,_,_,h⟩ := face g hu hs hx hi hi R.n (Nat.le_refl _)
  have e : y = vertex G i := by
    apply only_vertex
    intro k hk
    apply Classical.byContradiction
    intro ne
    obtain ⟨t,ht,kt,it⟩ := differs ne
    have := h k hk t ht rfl
    omega
  exact e ▸ hy

theorem minimal_iff (g : Geometry G F) (x : X) :
    Minimal F (Column G) x ↔ ∃ i, vertex G i = x := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := has_some G x
    exact ⟨i,h _ ((below_vertex g x i).2 hi)⟩
  · rintro ⟨i,rfl⟩ y hy
    exact only_vertex (fun j hj => (at_vertex G i j).1 (subset_below g hy j hj))

def Two (G : Presentation R X C) (i j : Basis R) :=
  i ≠ j ∧ ∃ x, ∀ k, Has G x k ↔ k = i ∨ k = j

theorem edge_iff (g : Geometry G F) (allClosed : F (fun _ => True)) (i j : Basis R) :
    Adj i j ↔ Two G i j := by
  constructor
  · intro h
    obtain ⟨_,_,hp,a⟩ := G.axes i.val i.property
    obtain ⟨_,_,hq,b⟩ := G.axes j.val j.property
    obtain ⟨x,r,hr,c⟩ := G.combine hp hq
    have hi : Has G x i := ⟨r,hr,c _ (.inl ((a i.val).2 rfl))⟩
    have hj : Has G x j := ⟨r,hr,c _ (.inr ((b j.val).2 rfl))⟩
    obtain ⟨y,_,yi,yj,e⟩ := face g allClosed (fun _ _ _ _ => trivial) trivial hi hj R.n (Nat.le_refl _)
    refine ⟨h.1,y,fun k => ⟨fun hk => common_bits h (e k hk),?_⟩⟩
    rintro (rfl|rfl) <;> assumption
  · rintro ⟨ne,x,h⟩
    obtain ⟨k,hk,adj⟩ := g.exchange x i j ((h i).2 (.inl rfl)) ((h j).2 (.inr rfl)) ne
    rcases (h k).1 hk with e|e
    · exact False.elim (adj.1 e.symm)
    · exact e ▸ adj

end Richardson
#print axioms Richardson.below_vertex
#print axioms Richardson.edge_iff
