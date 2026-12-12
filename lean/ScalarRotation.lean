import AxisMatching
import Mathlib.Data.Complex.Basic

/-! Use ordinary mathlib fields in the row-space construction. -/
noncomputable section
namespace Richardson.Rows
variable {K : Type} {R : Corridor}

def ofMathlib (K : Type) [_root_.Field K] [Infinite K] : Field K where
  one := 1
  toAdd := inferInstance
  toMul := inferInstance
  toNeg := inferInstance
  inv := Inv.inv
  one_ne := one_ne_zero
  add_zero := _root_.add_zero
  plus := add_comm
  plus_assoc := add_assoc
  neg_add := neg_add_cancel
  one_mul := _root_.one_mul
  times := mul_comm
  assoc := mul_assoc
  distribute := mul_add
  inv_mul := fun _ h => inv_mul_cancel₀ h
  infinite := by
    classical
    intro l
    obtain ⟨a,ha⟩ := Infinite.exists_not_mem_finset l.toFinset
    exact ⟨a,by simpa using ha⟩

section
variable [Field K]
open Field

def scalingIso (s : Scale K) (R : Corridor) : Iso R R K where
  f := act s
  b := act s.rev
  left := act_inv s
  right := by
    intro x
    have a : s.both s.rev = s.rev.both s := ext_scale fun _ => times _ _
    rw [act_comp,a,← act_comp,act_inv]
  reg := regular_act _
  back := regular_act _

theorem simple_spectrum (s : Scale K)
    (inj : ∀ a b, a < R.n → b < R.n → s.val a = s.val b → a = b)
    (x : Plane R K) : act s x = x ↔ AxisPoint x := by
  constructor
  · intro e
    obtain ⟨i,h⟩ := x.chart
    refine ⟨i,eq_axis h ?_⟩
    intro u hu b nb
    by_contra q
    obtain ⟨a,ia,_,w,hw,wa,wb⟩ := detect x.linear x.padded h hu q
    have bn : b < R.n := Nat.lt_of_not_le (fun g => wb (x.padded _ hw b g))
    have m : (act s x).row (mult s w) := ⟨w,hw,rfl⟩
    rw [e] at m
    have eq : mult s w = fun t => s.val a * w t := by
      apply h.inj m (x.linear.scale hw _)
      intro t ht
      by_cases ta : t = a
      · subst t; rfl
      simp [mult,wa t ht,unit,ta]
    have ab := inj a b (within ia) bn (cancel_mul wb (by
      rw [times,times _ (s.val b)]
      exact (congrFun eq b).symm))
    exact nb (ab ▸ ia)
  · rintro ⟨i,rfl⟩
    exact act_axis _ _
end

end Richardson.Rows
