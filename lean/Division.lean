import AffineLine

noncomputable section
namespace Richardson.Rows
attribute [local instance] ofMathlib
variable {K : Type} [_root_.Field K] [Infinite K]

def two (K : Type) : Seeds (K × K) K := fun f => f = Prod.fst ∨ f = Prod.snd
abbrev Fn (K : Type) := K × K → K
def Along (f : Fn K) := ∀ s, Local (two K) (0,s) f

theorem firstPoly : Polynomial (two K) Prod.fst := .coord (.inl rfl)
theorem secondPoly : Polynomial (two K) Prod.snd := .coord (.inr rfl)

theorem pullV (s t : K) : PullAt (UniSeeds K) (two K) t (fun u => (u,s)) := by
  rintro f (rfl|rfl)
  · exact (Polynomial.coord (S := UniSeeds K) rfl).localAt _
  · exact Local.const _

theorem pullH (s : K) : PullAt (UniSeeds K) (two K) s (fun u => (0,u)) := by
  rintro f (rfl|rfl)
  · exact Local.const _
  · exact (Polynomial.coord (S := UniSeeds K) rfl).localAt _

theorem specialise {p : Fn K} (h : Polynomial (two K) p) :
    Polynomial (two K) (fun a => p (0,a.2)) := by
  induction h with
  | const _ => exact .const _
  | coord e => rcases e with rfl | rfl; exact .const _; exact secondPoly
  | add _ _ a b => exact .add a b
  | mul _ _ a b => exact .mul a b

theorem remainder {p : Fn K} (h : Polynomial (two K) p) :
    ∃ r, Polynomial (two K) r ∧ ∀ a, p a = p (0,a.2) + a.1 * r a := by
  induction h with
  | const c => exact ⟨_,.const 0,by simp⟩
  | coord e =>
    rcases e with rfl|rfl
    · exact ⟨_,.const 1,by simp⟩
    · exact ⟨_,.const 0,by simp⟩
  | add _ _ a b =>
    obtain ⟨r,hr,er⟩ := a
    obtain ⟨q,hq,eq⟩ := b
    refine ⟨_,.add hr hq,?_⟩
    intro x
    dsimp only
    rw [er x,eq x,mul_add,shuffle]
  | mul hp hq a b =>
    obtain ⟨r,hr,er⟩ := a
    obtain ⟨q,hq',eq⟩ := b
    refine ⟨_,.add (.mul hr hq) (.mul (specialise hp) hq'),?_⟩
    intro x
    dsimp only
    rw [er x,add_mul,mul_add,mul_assoc,add_left_comm _ (x.1 * (r x * _))]
    rw [add_comm _ (x.1 * (r x * _)),mul_left_comm x.1 _ (q x),← mul_add,← eq x]

def Residue (g : K → K) (c : K) :=
  ∃ f : K → K, Local (UniSeeds K) 0 f ∧ f 0 = c ∧ Almost (fun t => g t = t*f t)

theorem residue_unique {g : K → K} {c d : K} (h : Residue g c) (k : Residue g d) : c = d := by
  obtain ⟨a,ha,rfl,e⟩ := h
  obtain ⟨b,hb,rfl,w⟩ := k
  exact local_unique ha hb (((nonzero_generic K).meet (e.meet w)).mono
    fun _ u => mul_left_cancel₀ u.1 (u.2.1.symm.trans u.2.2))

def divide (g : Fn K) : Fn K := by
  classical
  exact fun a => if a.1 = 0 then
    if h : ∃ c, Residue (fun t => g (t,a.2)) c then h.choose else 0
    else g a / a.1

theorem divide_unit (g : Fn K) (a : K × K) (e : a.1 ≠ 0) :
    divide g a = g a / a.1 := by simp [divide,e]

theorem divide_origin {g : Fn K} {s c : K} (e : Residue (fun t => g (t,s)) c) :
    divide g (0,s) = c := by
  classical
  have h : ∃ v, Residue (fun t => g (t,s)) v := ⟨c,e⟩
  simpa only [divide,if_pos rfl,dif_pos h] using residue_unique h.choose_spec e

theorem division_local {g : Fn K} (h : Along g) (z : ∀ s, g (0,s) = 0) : Along (divide g) := by
  intro s
  obtain ⟨p,q,hp,hq,n,m⟩ := h s
  obtain ⟨r,hr,e⟩ := remainder hp
  have special : Near (two K) (0,s) (fun a => g (0,a.2)*q (0,a.2) = p (0,a.2)) := by
    obtain ⟨v,hv,w,b⟩ := m
    exact ⟨_,specialise hv,w,fun a => b (0,a.2)⟩
  have near : Near (two K) (0,s) (fun a => q a ≠ 0) := ⟨q,hq,n,fun _ w => w⟩
  have eq : Near (two K) (0,s) (fun a => q a ≠ 0 ∧ g a*q a = a.1 * r a) := by
    refine (near.meet (m.meet special)).mono ?_
    intro a u
    refine ⟨u.1,?_⟩
    rw [u.2.1,e a,← u.2.2,z,zero_mul,zero_add]
  let f := fun a => r a / q a
  have aux (a) (b : q a ≠ 0) : Local (two K) a f :=
    ⟨r,q,hr,hq,b,(hq.localAt a |>.open_ne b).mono (fun _ k => div_mul_cancel₀ _ k)⟩
  have rel (a) (u : q a ≠ 0 ∧ g a*q a = a.1*r a) : g a = a.1*f a := by
    dsimp [f]
    rw [← mul_div_assoc,← u.2,mul_div_cancel_right₀ _ u.1]
  have around : Near (two K) (0,s) (fun a =>
      Near (two K) a (fun b => q b ≠ 0 ∧ g b*q b = b.1*r b)) := by
    obtain ⟨u,hu,b,k⟩ := eq
    exact ⟨u,hu,b,fun _ j => ⟨u,hu,j,k⟩⟩
  apply (aux _ n).congr
  refine around.mono ?_
  rintro ⟨t,y⟩ a
  by_cases ht : t = 0
  · subst t
    symm
    apply divide_origin
    exact ⟨fun u => f (u,y),(pullV y 0).rat (aux _ a.here.1),rfl,
      (almost_near ((pullV y 0).near a)).mono fun _ w => rel _ w⟩
  rw [divide_unit g _ ht,rel _ a.here,mul_div_cancel_left₀ _ ht]

end Richardson.Rows
#print axioms Richardson.Rows.division_local
