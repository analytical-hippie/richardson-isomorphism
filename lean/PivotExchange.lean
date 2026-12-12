import RowSpace

namespace Richardson.Rows
open Field
attribute [local simp] Field.add_zero Field.one_mul Field.neg_add
variable {K : Type} [Field K] {R : Corridor} {i j : Basis R} {a b : Nat}

def replace (S : Mask) (a b : Nat) := fun t => (S t ∧ t ≠ a) ∨ t = b

/-- Gaussian elimination. A nonzero entry in the normalized pivot row
allows one column to be exchanged for a nonpivot column. -/
theorem pivot {U : Space K} {S} (lin : Linear U) (h : Frame U S)
    {w} (hw : U w) (norm : ∀ t, S t → w t = unit K a t)
    (ha : S a) (wb : w b ≠ 0) : Frame U (replace S a b) := by
  have wa : w a = 1 := by simpa [unit] using norm a ha
  have away (t) (ht : S t) (ne : t ≠ a) : w t = 0 := by rw [norm _ ht]; simp [unit,ne]
  constructor
  · intro u v hu hv eq
    let c := v a + -u a
    have e : (fun t => u t + c*w t) = v := by
      apply h.inj (lin.combine hu hw c) hv
      intro t ht
      by_cases f : t = a
      · subst t
        simp only [wa,mul_one,c]
        rw [plus,plus_assoc,neg_add,add_zero]
      simp [away t ht f,eq t (.inl ⟨ht,f⟩)]
    have eb := congrFun e b
    have z : c*w b = 0 := cancel_add (a := u b) (by rw [add_zero,eq b (.inr rfl)]; simpa [eq b (.inr rfl)] using eb)
    have cz := cancel_mul (b := c) (c := 0) wb (by rw [times,z,mul_zero])
    simpa [cz] using e
  · intro z
    obtain ⟨u,hu,eu⟩ := h.onto z
    let c := (w b)⁻¹ * (z b + -u b)
    refine ⟨_,lin.combine hu hw c,?_⟩
    intro t ht
    rcases ht with ⟨st,ne⟩|rfl
    · simp [away _ st ne,eu _ st]
    · simp only [c]
      rw [times _ (w t),redo wb,plus,plus_assoc,neg_add,add_zero]

theorem active_exchange {x : Plane R K} (hi : Active x i) (hj : Active x j) (ne : i ≠ j) :
    ∃ k, Active x k ∧ Adj i k := by
  obtain ⟨a,_,ia,ja⟩ := differs ne
  have pa : piv i a := ia
  have na : ¬ piv j a := by unfold piv bit; omega
  obtain ⟨u,hu,h⟩ := hi.onto (unit K a)
  have ex : ∃ b, piv j b ∧ u b ≠ 0 := by
    apply Classical.byContradiction
    intro no
    have eq := hj.inj hu x.linear.zero (fun t ht => Classical.byContradiction fun q => no ⟨t,ht,q⟩)
    have e := h a pa
    rw [eq] at e
    exact one_ne (by simpa [unit] using e.symm : (1 : K) = 0)
  obtain ⟨b,pb,ub⟩ := ex
  have ab : a ≠ b := by intro e; subst b; contradiction
  have new := pivot x.linear hi hu h pa ub
  obtain ⟨k,hk⟩ := x.interval _ new
  have act : Active x k := by unfold Active; rwa [← hk]
  refine ⟨k,act,?_,a,?_⟩
  · intro e
    subst k
    have q : replace (piv i) a b a := by rw [hk]; exact pa
    exact q.elim (fun w => w.2 rfl) ab
  · intro t _ it kt
    apply Classical.byContradiction
    intro e
    have p : piv k t := by rw [← hk]; exact .inl ⟨it,e⟩
    unfold piv bit at p
    omega

/-- The span of e_a + e_b together with the shared coordinate axes. -/
def bridge (i : Basis R) (a b : Nat) : Space K :=
  fun u => u b = u a ∧ ∀ t, ¬ piv i t → t ≠ b → u t = 0

theorem bridge_lin : Linear (bridge i a b : Space K) := by
  refine ⟨⟨rfl,fun _ _ _ => rfl⟩,?_⟩
  intro u v hu hv c
  exact ⟨by simp [hu.1,hv.1], fun t ht ne => by simp [hu.2 t ht ne,hv.2 t ht ne]⟩

theorem bridge_frame (ha : piv i a) (nb : ¬ piv i b) :
    Frame (bridge i a b : Space K) (piv i) := by
  classical
  constructor
  · intro u v hu hv e
    funext t
    by_cases eq : t = b
    · subst t; rw [hu.1,hv.1,e _ ha]
    by_cases h : piv i t
    · exact e _ h
    rw [hu.2 _ h eq,hv.2 _ h eq]
  · intro z
    have ne : a ≠ b := by intro e; subst a; contradiction
    refine ⟨fun t => if t = b then z a else if piv i t then z t else 0,⟨?_,?_⟩,?_⟩
    · simp [ne,ha]
    · intro t h e; simp [e,h]
    · intro t h
      have e : t ≠ b := by intro he; subst t; contradiction
      simp [e,h]

theorem swap_mask (s : Swap i j a b) : replace (piv i) a b = piv j := by
  funext t
  apply propext
  have ne : a ≠ b := by intro e; have := s.xa; rw [e,s.xb] at this; omega
  by_cases ea : t = a
  · subst t; simp [replace,piv,s.ya,ne]
  by_cases eb : t = b
  · subst t; simp [replace,piv,s.yb]
  by_cases ht : t < R.n
  · simp [replace,piv,s.same t ht ea eb,ea,eb]
  · have x : ¬ piv i t := fun e => ht (within e)
    have y : ¬ piv j t := fun e => ht (within e)
    simp [replace,x,y,eb]

theorem bridge_only (s : Swap i j a b) {S : Mask}
    (h : Frame (bridge i a b : Space K) S) : S = piv i ∨ S = piv j := by
  have ia : piv i a := s.xa
  have nb : ¬ piv i b := by simp [piv,s.xb]
  have ab : a ≠ b := by intro e; subst a; contradiction
  have bits (t) (ta : t ≠ a) (tb : t ≠ b) : S t ↔ piv i t := by
    constructor
    · intro st
      exact Classical.byContradiction fun nt => absent h (fun _ hw => hw.2 _ nt tb) st
    · intro it
      apply forced bridge_lin h
      refine ⟨by simp [unit,Ne.symm ta,Ne.symm tb],?_⟩
      intro r nr _
      exact if_neg (by intro e; subst r; contradiction)
  have one : S a ∨ S b := by
    by_cases sa : S a
    · exact .inl sa
    right
    apply Classical.byContradiction
    intro sb
    obtain ⟨u,hu,e⟩ := (bridge_frame (K := K) ia nb).onto (unit K a)
    have eq : u = fun _ => 0 := by
      apply h.inj hu bridge_lin.zero
      intro t ht
      have ta : t ≠ a := by intro q; subst t; contradiction
      have tb : t ≠ b := by intro q; subst t; contradiction
      rw [e _ ((bits _ ta tb).1 ht)]
      exact if_neg ta
    have c := e _ ia
    rw [eq] at c
    exact one_ne (by simpa [unit] using c.symm : (1 : K) = 0)
  have no (sa : S a) (sb : S b) : False := by
    obtain ⟨z,hz,e⟩ := h.onto (unit K a)
    have c := hz.1
    rw [e _ sb,e _ sa] at c
    exact one_ne (by simpa [unit,Ne.symm ab] using c.symm : (1 : K) = 0)
  rcases one with sa|sb
  · left
    funext t
    by_cases ta : t = a
    · subst t; simp [sa,ia]
    by_cases tb : t = b
    · subst t; simp [show ¬ S b from no sa,nb]
    exact propext (bits t ta tb)
  · right
    rw [← swap_mask s]
    funext t
    by_cases ta : t = a
    · subst t; simp [replace,ab,show ¬ S a from fun sa => no sa sb]
    by_cases tb : t = b
    · subst t; simp [replace,sb]
    simp [replace,ta,tb,bits t ta tb]

def link (K : Type) [Field K] (s : Swap i j a b) : Plane R K where
  row := bridge i a b
  linear := bridge_lin
  padded _ h t ht := h.2 _ (fun e => Nat.not_lt_of_le ht (within e))
    (by have := s.bn; omega)
  chart := ⟨i,bridge_frame s.xa (by simp [piv,s.xb])⟩
  interval _ h := (bridge_only s h).elim (fun e => ⟨i,e⟩) (fun e => ⟨j,e⟩)

def Pair (K : Type) [Field K] (i j : Basis R) :=
  i ≠ j ∧ ∃ x : Plane R K, ∀ k, Active x k ↔ k = i ∨ k = j

theorem pair_iff (K : Type) [Field K] (i j : Basis R) : Pair K i j ↔ Adj i j := by
  constructor
  · rintro ⟨ne,x,h⟩
    obtain ⟨k,hk,a⟩ := active_exchange ((h i).2 (.inl rfl)) ((h j).2 (.inr rfl)) ne
    rcases (h k).1 hk with e|e
    · exact False.elim (a.1 e.symm)
    · exact e ▸ a
  · intro h
    obtain ⟨a,b,s⟩ := adj_swap h
    have hi : Active (link K s) i := bridge_frame s.xa (by simp [piv,s.xb])
    have hj : Active (link K s) j := by
      obtain ⟨u,hu,e⟩ := hi.onto (unit K a)
      have e1 : u b = u a := hu.1
      have nz : u b ≠ 0 := by rw [e1,e _ s.xa]; simp [unit,one_ne]
      unfold Active
      rw [← swap_mask s]
      exact pivot (link K s).linear hi hu e s.xa nz
    refine ⟨h.1,link K s,fun k => ⟨?_,?_⟩⟩
    · intro hk
      rcases bridge_only s hk with e|e
      · exact .inl (piv_inj (fun _ a => e ▸ a))
      · exact .inr (piv_inj (fun _ a => e ▸ a))
    · rintro (rfl|rfl) <;> assumption

end Richardson.Rows
#print axioms Richardson.Rows.pair_iff
