import Diagram

namespace Richardson
variable {R : Corridor} {D E : Band}

/-- A path in the undirected graph of right and down neighbours. -/
inductive Linked {D : Band} : Box D → Box D → Prop
  | refl (x) : Linked x x
  | edge {x y} : Next x.val y.val → Linked x y
  | sym {x y} : Linked x y → Linked y x
  | trans {x y z} : Linked x y → Linked y z → Linked x z

def full (R : Corridor) : Band := ⟨R.n,R.lo,R.hi⟩

theorem bounds_step (v : Valid R) (p : Piece R) (t : Nat) :
    (0 ≤ p.band.lo (t+1) - p.band.lo t ∧ p.band.lo (t+1) - p.band.lo t ≤ 1) ∧
    (0 ≤ p.band.hi (t+1) - p.band.hi t ∧ p.band.hi (t+1) - p.band.hi t ≤ 1) := by
  have l := v.lower.bit (p.a+t)
  have u := v.upper.bit (p.a+t)
  unfold step at l u
  simp only [Piece.band,← Nat.add_assoc]
  omega

theorem local_gap (p : Piece R) {t : Nat} (ht : 0 < t) (hn : t < p.len) :
    p.band.lo t < p.band.hi t := by
  have := p.gap t ht hn
  have := p.start
  simp only [Piece.band]
  omega

def firstBox (p : Piece R) : Box p.band :=
  ⟨⟨1,p.band.lo 1⟩,by
    have n : 1 < p.band.n := p.size
    have a := local_gap p (t := 1) (by omega) p.size
    simp only [Inside,show (1 : Int).toNat = 1 from rfl]
    omega⟩

theorem local_link (v : Valid R) (p : Piece R) (x : Box p.band) :
    Linked x (firstBox p) := by
  suffices ∀ n : Nat, ∀ y : Box p.band, y.val.t = n → Linked y (firstBox p) from
    this x.val.t.toNat x (by have a := x.property; unfold Inside at a; omega)
  intro n
  induction n with
  | zero =>
    intro y e
    have a := y.property
    unfold Inside at a
    omega
  | succ n ih =>
    intro y e
    have a := y.property
    unfold Inside at a
    rw [e,Int.toNat_ofNat] at a
    have b := bounds_step v p n
    have len : p.band.n = p.len := rfl
    by_cases hn : n = 0
    · subst n
      have l : p.band.lo 0 = 0 := by simp [Piece.band]
      have u : p.band.hi 0 = 0 := by simp [Piece.band]
      have h : y.val.h = p.band.lo (0+1) := by omega
      have he : y = firstBox p := by
        apply Subtype.ext
        change y.val = ⟨1,p.band.lo 1⟩
        rw [← h,show (1 : Int) = y.val.t by omega]
      rw [he]
      exact .refl _
    have gap := local_gap p (t := n) (by omega) (by omega)
    let z : Box p.band := ⟨⟨n,max (p.band.lo n) (y.val.h - 1)⟩,by
      simp only [Inside,Int.toNat_ofNat]
      omega⟩
    have edge : Linked y z := by
      by_cases he : y.val.h = p.band.lo n
      · apply Linked.sym
        apply Linked.edge
        simp only [Next,z]
        omega
      · apply Linked.edge
        simp only [Next,z]
        omega
    exact .trans edge (ih z rfl)

theorem piece_connected (v : Valid R) (p : Piece R) (x y : Box p.band) : Linked x y :=
  .trans (local_link v p x) (.sym (local_link v p y))

/-- Locate an arbitrary strict gap between the most recent and next
coincidences of the boundary paths. -/
private theorem leastAt {P : Nat → Prop} {i} (h : P i) :
    ∃ j, P j ∧ ∀ k, k < j → ¬ P k := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases ex : ∃ k, k < i ∧ P k
    · obtain ⟨k,hk,hp⟩ := ex
      exact ih k hk hp
    · exact ⟨i,h,fun k hk a => ex ⟨k,hk,a⟩⟩

def Covers (p : Piece R) (t : Nat) := p.a < t ∧ t < p.a + p.len

theorem find_piece (v : Valid R) (t : Nat) (h : R.lo t < R.hi t) :
    ∃ p : Piece R, Covers p t := by
  have s : R.lo 0 = R.hi 0 := by rw [v.lower.start,v.upper.start]
  have f : R.lo R.n = R.hi R.n := by
    rw [v.lower.finish _ (Nat.le_refl _),v.upper.finish _ (Nat.le_refl _)]
  have tn : t < R.n := by
    by_cases ht : R.n ≤ t
    · rw [v.lower.finish t ht,v.upper.finish t ht] at h
      omega
    omega
  obtain ⟨d,⟨hd,ad⟩,first⟩ := leastAt (P := fun d => d ≤ t ∧ R.lo (t-d) = R.hi (t-d))
    (i := t) ⟨Nat.le_refl _,by simpa using s⟩
  obtain ⟨b,⟨tb,ab⟩,last⟩ := leastAt (P := fun b => t < b ∧ R.lo b = R.hi b)
    (i := R.n) ⟨tn,f⟩
  have bn : b ≤ R.n := by
    have : ¬ R.n < b := fun e => last R.n e ⟨tn,f⟩
    omega
  have lt : t-d < t := by
    have : t-d ≠ t := by intro e; rw [e] at ad; omega
    omega
  have endpt : t-d+(b-(t-d)) = b := by omega
  refine ⟨⟨t-d,b-(t-d),by omega,by omega,ad,by rw [endpt]; exact ab,?_⟩,?_⟩
  · intro j hj hj'
    let u := t-d+j
    have le := v.le u
    change R.lo u < R.hi u
    have ne : R.lo u ≠ R.hi u := by
      intro he
      by_cases hu : u ≤ t
      · have e : t-(t-u) = u := by omega
        exact first (t-u) (by unfold u; omega) ⟨by omega,by rw [e]; exact he⟩
      · exact last u (by unfold u; omega) ⟨by omega,he⟩
    omega
  · simp only [Covers]
    omega

theorem gap_at {p : Piece R} {t : Nat} (h : Covers p t) : R.lo t < R.hi t := by
  unfold Covers at h
  have g := p.gap (t-p.a) (by omega) (by omega)
  rwa [Nat.add_sub_of_le (by omega : p.a ≤ t)] at g

theorem unique_piece {p q : Piece R} {t : Nat} (hp : Covers p t) (hq : Covers q t) :
    p = q := by
  unfold Covers at hp hq
  have sa : p.a = q.a := by
    have a : ¬ p.a < q.a := by
      intro e
      have h := gap_at (p := p) (t := q.a) ⟨e,by omega⟩
      rw [q.start] at h
      omega
    have b : ¬ q.a < p.a := by
      intro e
      have h := gap_at (p := q) (t := p.a) ⟨e,by omega⟩
      rw [p.start] at h
      omega
    omega
  have le : p.len = q.len := by
    have a : ¬ p.len < q.len := by
      intro e
      have h := gap_at (p := q) (t := p.a+p.len) ⟨by omega,by omega⟩
      rw [p.stop] at h
      omega
    have b : ¬ q.len < p.len := by
      intro e
      have h := gap_at (p := p) (t := q.a+q.len) ⟨by omega,by omega⟩
      rw [q.stop] at h
      omega
    omega
  cases p
  cases q
  simp only at sa le
  subst_vars
  rfl


def InPiece (p : Piece R) (x : Box (full R)) := Covers p x.val.t.toNat

theorem on_grid (x : Box (full R)) : 0 < x.val.t ∧ x.val.t < R.n ∧
    R.lo x.val.t.toNat ≤ x.val.h ∧ x.val.h < R.hi x.val.t.toNat := x.property

theorem partition (v : Valid R) (x : Box (full R)) :
    ∃ p, InPiece p x ∧ ∀ q, InPiece q x → q = p := by
  have a := on_grid x
  obtain ⟨p,hp⟩ := find_piece v x.val.t.toNat (by omega)
  exact ⟨p,hp,fun _ h => unique_piece h hp⟩

theorem nearby {p : Piece R} {x y : Box (full R)} (h : InPiece p x)
    (step' : Next x.val y.val ∨ Next y.val x.val) : InPiece p y := by
  have a := on_grid x
  have b := on_grid y
  have s := p.start
  have f := p.stop
  have neq : y.val.t.toNat ≠ p.a := by intro he; rw [he] at b; omega
  have ne : y.val.t.toNat ≠ p.a+p.len := by intro he; rw [he] at b; omega
  unfold Next at step'
  unfold InPiece Covers at *
  omega

theorem stays {p : Piece R} {x y : Box (full R)} (h : Linked x y) :
    InPiece p x ↔ InPiece p y := by
  induction h with
  | refl _ => exact Iff.rfl
  | edge e => exact ⟨fun a => nearby a (.inl e),fun a => nearby a (.inr e)⟩
  | sym _ ih => exact ih.symm
  | trans _ _ a b => exact a.trans b

def pushCell (p : Piece R) (x : Cell) : Cell := ⟨x.t + p.a,x.h + R.lo p.a⟩
def pullCell (p : Piece R) (x : Cell) : Cell := ⟨x.t - p.a,x.h - R.lo p.a⟩

def embed (p : Piece R) (x : Box p.band) : Box (full R) :=
  ⟨pushCell p x.val,by
    have h := x.property
    simp only [Inside,Piece.band] at h
    have sa := p.start
    have en := p.bound
    have eq : (x.val.t + (p.a : Int)).toNat = p.a + x.val.t.toNat := by omega
    simp only [Inside,full,pushCell,eq]
    omega⟩

theorem embed_in (p : Piece R) (x : Box p.band) : InPiece p (embed p x) := by
  have a := x.property
  simp only [Inside,Piece.band] at a
  simp only [InPiece,Covers,embed,pushCell]
  omega

def pull (p : Piece R) (x : Box (full R)) (h : InPiece p x) : Box p.band :=
  ⟨pullCell p x.val,by
    have a := on_grid x
    unfold InPiece Covers at h
    have sa := p.start
    have eq : p.a + (x.val.t - (p.a : Int)).toNat = x.val.t.toNat := by omega
    simp only [Inside,Piece.band,pullCell,eq]
    omega⟩

theorem embed_pull (p : Piece R) (x : Box (full R)) (h : InPiece p x) :
    embed p (pull p x h) = x := by
  apply Subtype.ext
  simp [embed,pull,pushCell,pullCell]

theorem pull_embed (p : Piece R) (x : Box p.band) (h : InPiece p (embed p x)) :
    pull p (embed p x) h = x := by
  apply Subtype.ext
  simp [embed,pull,pushCell,pullCell]

theorem embed_next (p : Piece R) {x y : Box p.band} :
    Next (embed p x).val (embed p y).val ↔ Next x.val y.val := by
  simp only [embed,pushCell,Next]
  omega

theorem embed_link (p : Piece R) {x y : Box p.band} (a : Linked x y) :
    Linked (embed p x) (embed p y) := by
  induction a with
  | refl _ => exact .refl _
  | edge e => exact .edge ((embed_next p).2 e)
  | sym _ ih => exact .sym ih
  | trans _ _ l r => exact .trans l r

theorem component_iff (v : Valid R) (p : Piece R) (x y : Box (full R)) (hx : InPiece p x) :
    Linked x y ↔ InPiece p y := by
  refine ⟨fun h => (stays h).1 hx,?_⟩
  intro hy
  have h := embed_link p (piece_connected v p (pull p x hx) (pull p y hy))
  rwa [embed_pull,embed_pull] at h

theorem le_link {x y : Box D} (h : LeBox x y) : Linked x y := by
  induction h with
  | refl _ => exact .refl _
  | edge e => exact .edge e
  | trans _ _ l r => exact .trans l r

theorem pull_le (p : Piece R) {x y : Box (full R)} (h : LeBox x y)
    (hx : InPiece p x) (hy : InPiece p y) : LeBox (pull p x hx) (pull p y hy) := by
  induction h with
  | refl _ => exact .refl _
  | edge e =>
    apply LeBox.edge
    simp only [Next,pull,pullCell] at *
    omega
  | trans a _ l r =>
    have mid := (stays (le_link a)).1 hx
    exact .trans (l hx mid) (r mid hy)

theorem embed_order (p : Piece R) (x y : Box p.band) :
    LeBox (embed p x) (embed p y) ↔ LeBox x y := by
  constructor
  · intro h
    have a := pull_le p h (embed_in p x) (embed_in p y)
    rwa [pull_embed,pull_embed] at a
  · intro h
    induction h with
    | refl _ => exact .refl _
    | edge e => exact .edge ((embed_next p).2 e)
    | trans _ _ l r => exact .trans l r

end Richardson
#print axioms Richardson.partition
#print axioms Richardson.component_iff
#print axioms Richardson.embed_order
