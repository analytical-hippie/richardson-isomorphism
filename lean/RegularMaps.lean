import Polynomials

/-!
A test domain is a set with named affine coordinates. Polynomial
functions are built using constants, coordinates, sums and products.
A plot is locally given in a pivot chart by ratios of such functions.
A regular map preserves plots, including the parametrizations by its
own affine charts. All definitions here are on classical points.
-/
namespace Richardson.Rows
open Field
attribute [local simp] Field.add_zero Field.one_mul Field.neg_add
variable {K : Type} [Field K] {R Q P : Corridor} {A : Type}

abbrev Seeds (A K : Type) := (A → K) → Prop

inductive Polynomial (S : Seeds A K) : (A → K) → Prop
  | const (c : K) : Polynomial S (fun _ => c)
  | coord {f} : S f → Polynomial S f
  | add {f g} : Polynomial S f → Polynomial S g → Polynomial S (fun a => f a + g a)
  | mul {f g} : Polynomial S f → Polynomial S g → Polynomial S (fun a => f a * g a)

def Near (S : Seeds A K) (a : A) (U : A → Prop) :=
  ∃ p, Polynomial S p ∧ p a ≠ 0 ∧ ∀ b, p b ≠ 0 → U b

variable {S : Seeds A K} {a : A} {U V : A → Prop} {f g : A → K}

theorem Near.here (h : Near S a U) : U a := by
  obtain ⟨_,_,k,l⟩ := h
  exact l a k

theorem Near.all (h : ∀ b, U b) : Near S a U := ⟨_,.const 1,one_ne,fun b _ => h b⟩

theorem Near.mono (h : Near S a U) (hg : ∀ b, U b → V b) : Near S a V := by
  obtain ⟨p,e,k,l⟩ := h
  exact ⟨p,e,k,fun b hb => hg b (l b hb)⟩

theorem Near.meet (h : Near S a U) (k : Near S a V) : Near S a (fun b => U b ∧ V b) := by
  obtain ⟨p,hp,u,r⟩ := h
  obtain ⟨q,hq,v,s⟩ := k
  exact ⟨_,.mul hp hq,nz u v,fun b z =>
    ⟨r b (fun e => z (by simp [e])),s b (fun e => z (by simp [e]))⟩⟩

def Local (S : Seeds A K) (a : A) (f : A → K) :=
  ∃ p q, Polynomial S p ∧ Polynomial S q ∧ q a ≠ 0 ∧
    Near S a (fun b => f b * q b = p b)

theorem Polynomial.localAt (h : Polynomial S f) (a : A) : Local S a f :=
  ⟨_,_,h,.const 1,one_ne,Near.all (fun _ => mul_one _)⟩

theorem Local.const (c : K) : Local S a (fun _ => c) := (Polynomial.const c).localAt _

theorem Local.congr (h : Local S a f) (e : Near S a (fun t => f t = g t)) : Local S a g := by
  obtain ⟨p,q,hp,hq,u,k⟩ := h
  refine ⟨p,q,hp,hq,u,(k.meet e).mono ?_⟩
  intro b hb
  exact (congrArg (fun z => z*q b) hb.2.symm).trans hb.1

theorem Local.mul (h : Local S a f) (k : Local S a g) : Local S a (fun t => f t*g t) := by
  obtain ⟨p,q,hp,hq,u,c⟩ := h
  obtain ⟨r,s,hr,hs,v,d⟩ := k
  refine ⟨_,_,.mul hp hr,.mul hq hs,nz u v,(c.meet d).mono ?_⟩
  intro b hb
  obtain ⟨x,y⟩ := hb
  dsimp only
  rw [← x,← y,assoc,interchange (g b) (q b),assoc]

theorem Local.inv (h : Local S a f) (hn : ∀ b, f b ≠ 0) :
    Local S a (fun t => (f t)⁻¹) := by
  obtain ⟨p,q,hp,hq,u,c⟩ := h
  have e := c.here
  refine ⟨q,p,hq,hp,e ▸ nz (hn _) u,c.mono ?_⟩
  intro b hb
  change (f b)⁻¹ * p b = q b
  rw [← hb,undo (hn _)]

def Plot (S : Seeds A K) (x : A → Plane R K) :=
  ∀ a, ∃ i, Near S a (fun b => Active (x b) i) ∧
    ∀ j k, Local S a (fun b => normalized (x b) i j k)

def Regular (f : Plane R K → Plane Q K) :=
  ∀ {A : Type} {S : Seeds A K} {x : A → Plane R K}, Plot S x → Plot S (fun t => f (x t))

structure Iso (R Q : Corridor) (K : Type) [Field K] extends Bij (Plane R K) (Plane Q K) where
  reg : Regular f
  back : Regular b

def Iso.rev (e : Iso R Q K) : Iso Q R K := ⟨e.toBij.rev,e.back,e.reg⟩
def Iso.thenIso (e : Iso R Q K) (d : Iso Q P K) : Iso R P K :=
  ⟨e.toBij.comp d.toBij,fun h => d.reg (e.reg h),fun h => e.back (d.back h)⟩

theorem plot_const (x : Plane R K) : Plot S (fun _ => x) := by
  obtain ⟨i,h⟩ := x.chart
  exact fun _ => ⟨i,Near.all (fun _ => h),fun _ _ => Local.const _⟩

theorem plot_act {x : A → Plane R K} {s : A → Scale K} (h : Plot S x)
    (k : ∀ t i, Local S t (fun u => (s u).val i)) :
    Plot S (fun t => act (s t) (x t)) := by
  intro t
  obtain ⟨i,a,b⟩ := h t
  refine ⟨i,a.mono (fun u h => (active_act _ _ _).2 h),?_⟩
  intro j l
  have hj := (k t j).inv (fun u => (s u).good _)
  exact (hj.mul ((k t l).mul (b j l))).congr
    (a.mono fun u hu => (norm_act _ hu _ _).symm)

theorem regular_act (s : Scale K) : Regular (R := R) (act s) := by
  intro A S x h
  exact plot_act h (s := fun _ => s) (fun _ _ => Local.const _)

def lineSeeds (z : A → K) : Seeds A K := fun f => f = z

theorem univariate {z : A → K} (h : Polynomial (lineSeeds z) f) :
    ∃ g, Uni g ∧ ∀ t, f t = g (z t) := by
  induction h with
  | const c => exact ⟨_,Uni.const c,fun _ => rfl⟩
  | coord h => exact ⟨_,Uni.var,fun t => congrFun h t⟩
  | add _ _ i j =>
    obtain ⟨u,hu,e⟩ := i
    obtain ⟨v,hv,g⟩ := j
    exact ⟨_,hu.add hv,fun t => by simp only [e,g]⟩
  | mul _ _ i j =>
    obtain ⟨u,hu,e⟩ := i
    obtain ⟨v,hv,g⟩ := j
    exact ⟨_,hu.mul hv,fun t => by simp only [e,g]⟩

theorem generic_near {z : A → K} (h : Near (lineSeeds z) a U) :
    Almost (fun t => ∀ b, z b = t → U b) := by
  obtain ⟨p,hp,ha,r⟩ := h
  obtain ⟨g,hg,e⟩ := univariate hp
  rw [e] at ha
  exact (hg.generic ha).mono fun t ht b eq => r b (by rwa [e,eq])

theorem axis_hit {z : A → K} {x : A → Plane R K} (h : Plot (lineSeeds z) x)
    {i} (e : x a = axis K i) : Almost (fun t => ∀ b, z b = t → Active (x b) i) := by
  obtain ⟨j,hj,_⟩ := h a
  have k := hj.here
  rw [e] at k
  have eq := (axis_chart _ _).1 k
  subst j
  exact generic_near hj

end Richardson.Rows
#print axioms Richardson.Rows.axis_hit
