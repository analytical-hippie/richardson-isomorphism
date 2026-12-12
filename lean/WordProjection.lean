import Columns

namespace Richardson
variable {R Q : Corridor} {p : Piece R} {q : Piece Q} {e : GraphIso R Q}

abbrev Index (p : Piece R) := Fin p.band.n
def pos (p : Piece R) (i : Index p) := p.a + i.val
def word (p : Piece R) (x : Basis R) (i : Index p) := bit x (pos p i)
theorem col_pos (p : Piece R) (i : Index p) : Col p (pos p i) := by
  have h : i.val < p.len := i.isLt
  unfold Col pos
  omega

theorem index_of {a} (ha : Col p a) : ∃ i : Index p, pos p i = a := by
  unfold Col at ha
  exact ⟨⟨a-p.a,show a-p.a < p.len by omega⟩,show p.a+(a-p.a) = a by omega⟩

theorem distinguish (v : Valid R) (p : Piece R) {i j : Index p}
    (h : ∀ x, word p x i = word p x j) : i = j := by
  by_cases e : pos p i = pos p j
  · unfold pos at e
    exact Fin.ext (by omega)
  obtain ⟨x,_,s⟩ := swap_exists v (col_pos p i) (col_pos p j) e
  have eq := h x
  unfold word at eq
  rw [s.xa,s.xb] at eq
  omega

theorem restrict_word (p : Piece R) (x : Basis R) : Fits p.band (word p x) := by
  refine ⟨fun t => x.val (p.a+t) - R.lo p.a,?_,?_,?_⟩
  · simp [(endpoint p x).1]
  · intro t
    refine ⟨?_,x.property.1.bit _⟩
    simp only [step,word,bit,pos,← Nat.add_assoc]
    omega
  · intro t _
    have := x.property.2 (p.a+t)
    have := p.start
    simp only [Piece.band]
    omega

/-- Splice a local word into the lower boundary outside the piece. -/
theorem extend_word (v : Valid R) (p : Piece R) {u} (h : Fits p.band u) :
    ∃ x : Basis R, word p x = u := by
  obtain ⟨z,hz,hb,inside⟩ := h
  let x : Path := fun t => if p.a ≤ t ∧ t ≤ p.a+p.len
    then R.lo p.a + z (t-p.a) else R.lo t
  have bounds (t) : R.lo t ≤ x t ∧ x t ≤ R.hi t := by
    unfold x
    split
    · rename_i ht
      have a := inside (t-p.a) (show t-p.a ≤ p.len by omega)
      simp only [Piece.band, Nat.add_sub_of_le ht.1] at a
      have := p.start
      omega
    · exact ⟨by omega,v.le _⟩
  have outside (t) (ht : t ≤ p.a ∨ p.a+p.len ≤ t) : x t = R.lo t := by
    have m := bounds t
    by_cases e : t = p.a
    · subst t; have := p.start; omega
    by_cases f : t = p.a+p.len
    · subst t; have := p.stop; omega
    exact if_neg (by omega)
  have steps (t) (ht : Col p t) : step x t = u ⟨t-p.a,show t-p.a < p.len by
      have := ht.1; have := ht.2; omega⟩ := by
    unfold Col at ht
    have eq := (hb ⟨t-p.a,show t-p.a < p.len by omega⟩).1
    simp only [step,x,if_pos (show p.a ≤ t ∧ t ≤ p.a+p.len by omega),
      if_pos (show p.a ≤ t+1 ∧ t+1 ≤ p.a+p.len by omega)] at eq ⊢
    rw [show t+1-p.a = t-p.a+1 by omega]
    omega
  have walk : Walk R.n R.k x := by
    refine ⟨?_,?_,?_⟩
    · rw [outside _ (.inl (Nat.zero_le _)),v.lower.start]
    · intro t ht
      rw [outside _ (.inr (Nat.le_trans p.bound ht)),v.lower.finish _ ht]
    · intro t
      by_cases h : Col p t
      · rw [steps t h]
        exact (hb _).2
      unfold Col at h
      unfold step
      rw [outside (t+1) (by omega),outside t (by omega)]
      exact v.lower.bit t
  refine ⟨⟨x,walk,bounds⟩,?_⟩
  funext i
  change step x (pos p i) = u i
  rw [steps _ (col_pos p i)]
  exact congrArg u (Fin.ext (show p.a+i.val-p.a = i.val by omega))

theorem round_trip (v : Valid R) (h : Aligned e p q) {r : Piece R}
    (g : Aligned e.rev q r) : p = r := by
  have l := p.size
  have a : Col p p.a := ⟨by omega,by omega⟩
  have b : Col p (p.a+1) := ⟨by omega,by omega⟩
  obtain ⟨x,y,s⟩ := swap_exists v a b (by omega)
  obtain ⟨f,hf⟩ := h
  obtain ⟨d,hd⟩ := g
  obtain ⟨i,hi,ai⟩ := hf _ a
  obtain ⟨j,hj,ij⟩ := hd _ hi
  have eq (z : Basis R) : bit z p.a = flip f (flip d (bit z j)) := by
    rw [ai,ij]
    simp only [GraphIso.rev,Bij.rev,e.left]
  have ne : bit x j ≠ bit y j := by
    intro he
    have u := eq x
    rw [he,← eq,s.xa,s.ya] at u
    omega
  rcases s.changed hj.bound ne with t|t
  · subst j
    exact a.unique hj
  · subst j
    exact b.unique hj

theorem match_pieces (v : Valid R) (w : Valid Q) (e : GraphIso R Q) :
    ∃ b : Bij (Piece R) (Piece Q), ∀ p, Aligned e p (b.f p) ∧ Aligned e.rev (b.f p) p := by
  let f := fun p => Classical.choose (align v w e p)
  let g := fun q => Classical.choose (align w v e.rev q)
  have hf (p) : Aligned e p (f p) := Classical.choose_spec (align v w e p)
  have hg (q) : Aligned e.rev q (g q) := Classical.choose_spec (align w v e.rev q)
  have l (p) : g (f p) = p := (round_trip v (hf p) (hg _)).symm
  have r (q) : f (g q) = q := (round_trip w (hg q) (hf _)).symm
  refine ⟨⟨f,g,l,r⟩,fun p => ⟨hf p,?_⟩⟩
  have a := hg (f p)
  rw [l] at a
  exact a

theorem index_map (h : Aligned e p q) :
    ∃ (s : Bool) (f : Index p → Index q), ∀ x i, word p x i = flip s (word q (e.f x) (f i)) := by
  obtain ⟨s,hs⟩ := h
  have get (i : Index p) : ∃ j : Index q, ∀ x, word p x i = flip s (word q (e.f x) j) := by
    obtain ⟨a,ha,h⟩ := hs _ (col_pos p i)
    obtain ⟨j,hj⟩ := index_of ha
    exact ⟨j,fun x => by unfold word; rw [hj]; exact h x⟩
  exact ⟨s,fun i => Classical.choose (get i),fun x i => Classical.choose_spec (get i) x⟩

theorem double_map (v : Valid R) {f : Index p → Index q} {g : Index q → Index p}
    {s t : Bool} (a : ∀ x i, word p x i = flip s (word q (e.f x) (f i)))
    (b : ∀ y i, word q y i = flip t (word p (e.rev.f y) (g i))) (i : Index p) :
    g (f (g (f i))) = i := by
  have eq (x j) : word p x j = flip s (flip t (word p x (g (f j)))) := by
    rw [a,b]
    simp only [GraphIso.rev,Bij.rev,e.left]
  apply distinguish v
  intro x
  have one := eq x i
  have two := eq x (g (f i))
  cases s <;> cases t <;> simp [flip] at one two <;> omega

theorem match_indices (v : Valid R) (w : Valid Q) (h : Aligned e p q) (k : Aligned e.rev q p) :
    ∃ (s : Bool) (b : Bij (Index p) (Index q)), ∀ x i,
      word p x i = flip s (word q (e.f x) (b.f i)) := by
  obtain ⟨s,f,a⟩ := index_map h
  obtain ⟨t,g,b⟩ := index_map k
  exact ⟨s,⟨f,fun j => g (f (g j)),double_map v a b,double_map w b a⟩,a⟩

end Richardson
#print axioms Richardson.match_indices
#print axioms Richardson.extend_word
