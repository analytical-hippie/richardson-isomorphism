import Scaling

/-! Univariate polynomial calculus and the finite exceptional set lemma. -/
namespace Richardson.Rows
open Field
attribute [local simp] Field.add_zero Field.one_mul Field.neg_add
variable {K : Type} [Field K]

def eval : List K → K → K
  | [], _ => 0
  | a::p, t => a + t * eval p t

def Uni (f : K → K) := ∃ p, ∀ t, f t = eval p t

theorem Uni.const (a : K) : Uni (fun _ => a) := ⟨[a],fun t => by simp [eval]⟩
theorem Uni.var : Uni (fun t : K => t) := ⟨[0,1],fun t => by simp [eval]⟩
theorem Uni.raise {f : K → K} (h : Uni f) : Uni (fun t => t * f t) := by
  obtain ⟨p,e⟩ := h
  exact ⟨0::p,fun t => by simp [eval,e]⟩

theorem shuffle (a b c d : K) : (a+b)+(c+d) = (a+c)+(b+d) := by
  rw [plus_assoc,← plus_assoc b c,plus b c,plus_assoc c b,plus_assoc]

theorem Uni.add {f g : K → K} (hf : Uni f) (hg : Uni g) : Uni (fun t => f t + g t) := by
  obtain ⟨p,e⟩ := hf
  obtain ⟨q,h⟩ := hg
  suffices ∀ p q : List K, ∃ u, ∀ t, eval p t + eval q t = eval u t by
    obtain ⟨u,k⟩ := this p q
    exact ⟨u,fun t => by simp only [e,h,k]⟩
  intro l
  induction l with
  | nil => exact fun v => ⟨v,fun t => by simp [eval]⟩
  | cons a l ih =>
    intro v
    cases v with
    | nil => exact ⟨a::l,fun t => by simp [eval]⟩
    | cons b v =>
      obtain ⟨u,k⟩ := ih v
      exact ⟨(a+b)::u,fun t => by simp only [eval]; rw [shuffle,← distribute,k]⟩

theorem Uni.smul (a : K) {f : K → K} (h : Uni f) : Uni (fun t => a * f t) := by
  obtain ⟨p,e⟩ := h
  refine ⟨p.map (fun x => a*x),?_⟩
  intro t
  dsimp only
  rw [e]
  clear e
  induction p with
  | nil => simp [eval]
  | cons b p ih =>
    simp only [List.map_cons,eval]
    rw [distribute,interchange a t,ih]

theorem Uni.mul {f g : K → K} (hf : Uni f) (hg : Uni g) : Uni (fun t => f t * g t) := by
  obtain ⟨p,h⟩ := hf
  rw [show f = eval p from funext h]
  clear h
  induction p with
  | nil => simpa [eval] using (Uni.const (0 : K))
  | cons a p ih =>
    have e : (fun t => eval (a::p) t * g t) =
        (fun t => a*g t + t*(eval p t*g t)) := by
      funext t
      rw [eval,times _ (g t),distribute,times (g t) a,times (g t),assoc]
    rw [e]
    exact (hg.smul a).add ih.raise

theorem minus_eq (a b : K) : a + -b = 0 ↔ a = b := by
  constructor
  · intro h; exact cancel_add (a := -b) (by rw [plus,h,neg_add])
  · rintro rfl; simp

theorem mul_neg (a b : K) : a * -b = -(a*b) := by
  apply cancel_add (a := a*b)
  rw [← distribute,add_neg,mul_zero,add_neg]

theorem quotient (b : K) (p : List K) (a : K) :
    ∃ q : List K, q.length = p.length ∧
    ∀ t, eval (b::p) t = eval (b::p) a + (t + -a) * eval q t := by
  induction p generalizing b with
  | nil => exact ⟨[],rfl,fun t => by simp [eval]⟩
  | cons c p ih =>
    obtain ⟨q,hq,e⟩ := ih c
    let s := c::p
    refine ⟨eval s a::q,by simp [hq],?_⟩
    intro t
    change eval (b::s) t = eval (b::s) a + (t + -a) * eval (eval s a :: q) t
    change b + t * eval s t = (b + a * eval s a) + (t + -a) * (eval s a + t * eval q t)
    have u : (t + -a)*eval s a = t*eval s a + -(a*eval s a) := by
      rw [times,distribute,mul_neg,times (eval s a) t,times (eval s a) a]
    rw [distribute (t + -a),u,interchange (t + -a) t,plus_assoc b,← plus_assoc (a * eval s a)]
    rw [plus (t*eval s a),← plus_assoc (a*eval s a),add_neg,zero_add,← distribute t]
    exact congrArg (fun v => b+t*v) (e t)

/-- Divide a vanishing polynomial by t-a with degree strictly smaller. -/
theorem factor_root {p : List K} {a z : K} (zero : eval p a = 0) (nonzero : eval p z ≠ 0) :
    ∃ q : List K, q.length < p.length ∧ ∀ t, eval p t = (t + -a) * eval q t := by
  cases p with
  | nil => exact False.elim (nonzero rfl)
  | cons b p =>
    obtain ⟨q,hq,e⟩ := quotient b p a
    exact ⟨q,by simp [hq],fun t => by rw [e t,zero,zero_add]⟩

def Almost (P : K → Prop) := ∃ l : List K, ∀ t, t ∉ l → P t

omit [Field K] in
theorem Almost.meet {P Q : K → Prop} (h : Almost P) (g : Almost Q) :
    Almost (fun t => P t ∧ Q t) := by
  obtain ⟨l,a⟩ := h
  obtain ⟨m,b⟩ := g
  refine ⟨l++m,?_⟩
  intro t ht
  simp only [List.mem_append] at ht
  exact ⟨a t (fun e => ht (.inl e)),b t (fun e => ht (.inr e))⟩

theorem Almost.exists {P : K → Prop} (h : Almost P) : ∃ t, P t := by
  obtain ⟨l,a⟩ := h
  obtain ⟨t,ht⟩ := infinite l
  exact ⟨t,a t ht⟩

omit [Field K] in
theorem Almost.mono {P Q : K → Prop} (h : Almost P) (f : ∀ t, P t → Q t) : Almost Q := by
  obtain ⟨l,a⟩ := h
  exact ⟨l,fun t ht => f t (a t ht)⟩

theorem nonzero_generic (K : Type) [Field K] : Almost (fun t : K => t ≠ 0) :=
  ⟨[0],by simp⟩

theorem eval_nonzero (p : List K) {z : K} (h : eval p z ≠ 0) :
    Almost (fun t => eval p t ≠ 0) := by
  by_cases root : ∃ a, eval p a = 0
  · obtain ⟨a,ha⟩ := root
    obtain ⟨q,hq,e⟩ := factor_root ha h
    have hz : eval q z ≠ 0 := by intro g; exact h (by rw [e,g,mul_zero])
    obtain ⟨l,hl⟩ := eval_nonzero q hz
    refine ⟨a::l,?_⟩
    intro t ht
    simp only [List.mem_cons] at ht
    rw [e]
    exact nz (fun g => ht (.inl ((minus_eq _ _).1 g))) (hl t (fun g => ht (.inr g)))
  exact ⟨[],fun t _ g => root ⟨t,g⟩⟩
termination_by p.length

theorem Uni.generic {f : K → K} (h : Uni f) {z} (hz : f z ≠ 0) :
    Almost (fun t => f t ≠ 0) := by
  obtain ⟨p,e⟩ := h
  rw [show f = eval p from funext e] at hz ⊢
  exact eval_nonzero p hz

end Richardson.Rows
#print axioms Richardson.Rows.Uni.generic
