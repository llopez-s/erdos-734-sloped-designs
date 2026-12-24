import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Finite part of the bounded-characteristic comparison in Section 6.
The density argument and the analytic approximation are on paper.
-/

open Finset
open scoped BigOperators
noncomputable section
namespace Mixed734

variable {K I : Type*} [Field K] [Fintype I]

def profile (ρ : ℝ) (Δ : I → K) (H : I → K → ℝ) (x t : K) : ℝ :=
  ρ - ∑ i, H i (t - Δ i * x)

/-- A finite subgroup whose elements contain the inverse slopes. -/
theorem sum_profile (V : AddSubgroup K) [Fintype V] (ρ : ℝ)
    (Δ : I → K) (H : I → K → ℝ) (hΔ : ∀ i, Δ i ≠ 0)
    (hV : ∀ i, (Δ i)⁻¹ ∈ V) (x t h : K) :
    (∑ v : V, profile ρ Δ H (x + (v : K)*h) (t+h)) =
     ∑ v : V, profile ρ Δ H (x + (v : K)*h) t := by
  unfold profile
  rw [sum_sub_distrib, sum_sub_distrib]
  congr 1
  rw [sum_comm, sum_comm (s := (univ : Finset V))]
  refine sum_congr rfl ?_
  intro i _
  let a : V := ⟨(Δ i)⁻¹, hV i⟩
  let e : V ≃ V := ⟨fun v => v - a, fun v => v + a,
    fun v => sub_add_cancel v a, fun v => add_sub_cancel_right v a⟩
  refine Fintype.sum_equiv e _ _ ?_
  intro v
  apply congrArg (H i)
  change t + h - Δ i * (x + (v : K) * h) =
    t - Δ i * (x + ((v : K) - (Δ i)⁻¹) * h)
  have hn := hΔ i
  field_simp
  ring

/-- Two columns that meet the pointwise tolerance have close sizes. -/
theorem close_columns (V : AddSubgroup K) [Fintype V] (ρ : ℝ)
    (Δ : I → K) (H : I → K → ℝ) (hΔ : ∀ i, Δ i ≠ 0)
    (hV : ∀ i, (Δ i)⁻¹ ∈ V) (x t h : K) (a b η : ℝ)
    (ha : ∀ v : V, |profile ρ Δ H (x + (v : K)*h) t - a| ≤ η)
    (hb : ∀ v : V, |profile ρ Δ H (x + (v : K)*h) (t+h) - b| ≤ η) :
    |a - b| ≤ 2*η := by
  have cmp := sum_profile V ρ Δ H hΔ hV x t h
  have hc : 0 < (Fintype.card V : ℝ) := by positivity
  have bound (s y : K) (r : ℝ)
      (hy : ∀ v : V, |profile ρ Δ H (x + (v : K)*s) y - r| ≤ η) :
      (Fintype.card V : ℝ)*(r-η) ≤ ∑ v : V, profile ρ Δ H (x + (v : K)*s) y ∧
      (∑ v : V, profile ρ Δ H (x + (v : K)*s) y) ≤ (Fintype.card V : ℝ)*(r+η) := by
    constructor
    · have h' := sum_le_sum (s := (univ : Finset V)) (f := fun _ => r-η)
        (g := fun v : V => profile ρ Δ H (x + (v : K)*s) y)
        (fun v _ => by linarith [(abs_le.mp (hy v)).1])
      simpa only [sum_const, card_univ, nsmul_eq_mul] using h'
    · have h' := sum_le_sum (s := (univ : Finset V)) (g := fun _ => r+η)
        (f := fun v : V => profile ρ Δ H (x + (v : K)*s) y)
        (fun v _ => by linarith [(abs_le.mp (hy v)).2])
      simpa only [sum_const, card_univ, nsmul_eq_mul] using h'
  obtain ⟨h1,h2⟩ := bound h t a ha
  obtain ⟨h3,h4⟩ := bound h (t+h) b hb
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ hc
    linarith
  · apply le_of_mul_le_mul_left _ hc
    linarith

#print axioms sum_profile
#print axioms close_columns

end Mixed734
