import Shock.Extrema
import Shock.Entropy

/-! Uniform end budgets and continuous moment products. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open OAI.BoltzmannNonuniqueness
open scoped RealInnerProductSpace ENNReal
namespace Shock

structure Budget (m B : ℝ) : Prop where
  one : 1 ≤ B
  energy : 2^60 * pressure m ^ 2 ≤ B
  entropy : entropyFlux (left m) - entropyFlux (right m) ≤ B

theorem budget_exists (M : ℝ) : ∃ B : ℝ, 1 ≤ B ∧ ∀ m ∈ Icc 1 M, Budget m B := by
  let f (m : ℝ) := max (2^60 * pressure m ^ 2) (entropyFlux (left m) - entropyFlux (right m))
  have hc : Continuous f := (show Continuous (fun m => 2^60 * pressure m ^ 2) by
    unfold pressure; fun_prop).max ((continuous_entropyFlux.comp continuous_left).sub
    (continuous_entropyFlux.comp continuous_right))
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (1:ℝ)) (b := M)).bddAbove_image hc.continuousOn
  exact ⟨max 1 B,le_max_left _ _,fun m hm =>
    ⟨le_max_left _ _,(le_max_left _ _).trans ((hB (mem_image_of_mem _ hm)).trans (le_max_right _ _)),
      (le_max_right _ _).trans ((hB (mem_image_of_mem _ hm)).trans (le_max_right _ _))⟩⟩

def activity (k : ℕ) (g : Y) := density g * moment k g
variable {F : Path} {m B a b : ℝ} {g : Y}

theorem activity_nonneg (hn : ∀ v, 0 ≤ phys g v) (k : ℕ) : 0 ≤ activity k g :=
  mul_nonneg (integral_nonneg hn) (integral_nonneg fun _ => mul_nonneg (by positivity) (hn _))

theorem activity_cont (F : Path) {k : ℕ} (hk : k ≤ 4) :
    Continuous fun x => activity k (F x) :=
  (continuous_density.comp F.continuous).mul ((continuous_moment k hk).comp F.continuous)

end Shock
