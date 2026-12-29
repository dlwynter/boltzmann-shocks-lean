import Shock.Free

/-! Identify a distribution with the same physical function at source weight. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open OAI.BoltzmannNonuniqueness
open scoped RealInnerProductSpace ENNReal
namespace Shock


def lowerWeight (g : Y) : Shock.Z :=
  ⟨⟨fun v => g.val v / bracket v,(map_continuous _).div continuous_bracket
    (fun v => (bracket_pos v).ne')⟩,by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun v => ?_)
        (tendsto_zero_iff_norm_tendsto_zero.mp (zero_at_infty g.val))
      rw [norm_div,Real.norm_of_nonneg (bracket_pos v).le]
      exact div_le_self (norm_nonneg _) (one_le_bracket _)⟩

theorem lowerWeight_eq (g : Y) (v) : source (lowerWeight g) v = phys g v := by
  change g.val v / bracket v * bracket v / W v = _
  rw [div_mul_cancel₀ _ (bracket_pos _).ne']; rfl

end Shock
