import Commuting

/-!
Compare preservation of arbitrary plots with an explicit condition
on the ordinary affine Grassmannian charts. Both directions are proved.
-/
namespace Richardson.Rows
open Field
attribute [local simp] Field.add_zero Field.one_mul Field.neg_add
variable {K : Type} [Field K] {R Q : Corridor} {A B : Type}
  {S : Seeds A K} {T : Seeds B K} {a : A} {f g : A → K}

theorem Local.add (h : Local S a f) (k : Local S a g) : Local S a (fun t => f t + g t) := by
  obtain ⟨p,q,hp,hq,u,c⟩ := h
  obtain ⟨r,s,hr,hs,v,d⟩ := k
  refine ⟨_,_,.add (.mul hp hs) (.mul hr hq),.mul hq hs,nz u v,(c.meet d).mono ?_⟩
  intro b hb
  obtain ⟨x,y⟩ := hb
  dsimp only
  rw [← x,← y,times (f b + g b),distribute,times _ (f b),times _ (g b),assoc,assoc,
    times (s b) (q b)]

theorem Local.open_ne (h : Local S a f) (n : f a ≠ 0) : Near S a (fun t => f t ≠ 0) := by
  obtain ⟨p,q,hp,_,u,c⟩ := h
  have np : p a ≠ 0 := by rw [← c.here]; exact nz n u
  have ok : Near S a (fun t => p t ≠ 0) := ⟨p,hp,np,fun _ e => e⟩
  refine (ok.meet c).mono ?_
  intro b hb e
  exact hb.1 (by rw [← hb.2,e,zero_mul])

def PullAt (S : Seeds A K) (T : Seeds B K) (a : A) (u : A → B) :=
  ∀ p, T p → Local S a (fun t => p (u t))

variable {u : A → B}

theorem PullAt.poly (h : PullAt S T a u) {p} (hp : Polynomial T p) :
    Local S a (fun t => p (u t)) := by
  induction hp with
  | const _ => exact Local.const _
  | coord k => exact h _ k
  | add _ _ i j => exact i.add j
  | mul _ _ i j => exact i.mul j

theorem PullAt.near (h : PullAt S T a u) {V} (k : Near T (u a) V) :
    Near S a (fun t => V (u t)) := by
  obtain ⟨p,hp,n,g⟩ := k
  exact ((h.poly hp).open_ne n).mono (fun t => g (u t))

theorem PullAt.rat (h : PullAt S T a u) {p} (k : Local T (u a) p) :
    Local S a (fun t => p (u t)) := by
  obtain ⟨v,w,hv,hw,n,eq⟩ := k
  obtain ⟨v₁,v₂,a₁,a₂,hn,ev⟩ := h.poly hv
  obtain ⟨w₁,w₂,b₁,b₂,hm,ew⟩ := h.poly hw
  have nz' : w₁ a ≠ 0 := by rw [← ew.here]; exact nz n hm
  refine ⟨_,_,.mul a₁ b₂,.mul b₁ a₂,nz nz' hn,((h.near eq).meet (ev.meet ew)).mono ?_⟩
  intro t ht
  obtain ⟨c,d,e⟩ := ht
  dsimp only at c d e ⊢
  rw [← d,← e,← c,← assoc,← assoc,assoc (p (u t) * w (u t)),times (w₂ t) (v₂ t),assoc]
  simp only [assoc]

abbrev Chart (K : Type) [Field K] (i : Basis R) := {x : Plane R K // Active x i}

def chartSeeds (K : Type) [Field K] (i : Basis R) : Seeds (Chart K i) K :=
  fun f => ∃ a b, f = fun x => normalized x.val i a b

def ChartRegular (f : Plane R K → Plane Q K) :=
  ∀ i : Basis R, Plot (chartSeeds K i) (fun x => f x.val)

theorem regular_iff (f : Plane R K → Plane Q K) : Regular f ↔ ChartRegular f := by
  classical
  constructor
  · intro h i
    apply h (x := fun z : Chart K i => z.val)
    intro a
    refine ⟨i,Near.all (fun b => b.property),?_⟩
    exact fun j k => (Polynomial.coord ⟨j,k,rfl⟩).localAt _
  · intro h A S x hx a
    obtain ⟨i,hi,g⟩ := hx a
    let v : A → Chart K i := fun b => if h : Active (x b) i then ⟨x b,h⟩ else ⟨x a,hi.here⟩
    have eq (b) (hb : Active (x b) i) : (v b).val = x b := by simp [v,hb]
    have pull : PullAt S (chartSeeds K i) a v := by
      rintro p ⟨j,k,rfl⟩
      exact (g j k).congr (hi.mono fun b hb => by simp only [eq b hb])
    obtain ⟨j,hj,e⟩ := h i (v a)
    refine ⟨j,(hi.meet (pull.near hj)).mono ?_,?_⟩
    · intro b hb
      have h' := hb.2
      simpa only [eq _ hb.1] using h'
    · intro l m
      exact (pull.rat (e l m)).congr (hi.mono fun b hb => by simp only [eq b hb])

/-- A chart formulation of isomorphism using local polynomial quotients. -/
def ChartIsomorphic (K : Type) [Field K] (R Q : Corridor) :=
  ∃ f : Bij (Plane R K) (Plane Q K), ChartRegular f.f ∧ ChartRegular f.b

theorem iso_iff : ChartIsomorphic K R Q ↔ Nonempty (Iso R Q K) := by
  constructor
  · rintro ⟨f,h,k⟩
    exact ⟨⟨f,(regular_iff _).2 h,(regular_iff _).2 k⟩⟩
  · rintro ⟨e⟩
    exact ⟨e.toBij,(regular_iff _).1 e.reg,(regular_iff _).1 e.back⟩

end Richardson.Rows
#print axioms Richardson.Rows.regular_iff
