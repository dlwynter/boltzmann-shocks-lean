import Shock.PathLimits
import Shock.Positive

/-! A maximum over position at one velocity can occur at an end. Both ends
are retained when applying the stationary collision identity. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
namespace Shock

variable {m M : ℝ} {F : Path}

def slices (m : ℝ) (F : Path) := insert (left m) (insert (right m) (range F))

theorem Signed.extend_le (hf : Signed m F) {g : Y} (hg : g ∈ slices m F)
    {φ : Y → ℝ} {C : ℝ} (hc : Continuous φ) (h : ∀ x, φ (F x) ≤ C) : φ g ≤ C := by
  rcases hg with rfl | rfl | ⟨x,rfl⟩
  · exact le_of_tendsto ((hc.tendsto _).comp hf.upstream) (Eventually.of_forall h)
  · exact le_of_tendsto ((hc.tendsto _).comp hf.downstream) (Eventually.of_forall h)
  exact h x

theorem Signed.exists_max (hf : Signed m F) (v : V) :
    ∃ g ∈ slices m F, velocityQ (phys g) v = 0 ∧ ∀ y, phys (F y) v ≤ phys g v := by
  obtain ⟨g,hg,hmax⟩ := hf.compact.exists_isMaxOn ⟨left m,mem_insert _ _⟩
    (phys_continuous_left v).continuousOn
  have hle (y) : phys (F y) v ≤ phys g v := hmax (by simp)
  refine ⟨g,hg,?_,hle⟩
  rcases hg with rfl | rfl | ⟨x,rfl⟩
  · exact maxwell_Q zero_le_one _ _ one_pos v
  · exact maxwell_Q (compression_pos _).le _ _ _ v
  by_cases ha : axial v = 0
  · exact hf.grazing x v ha
  have he : IsLocalMax (fun t => phys (F t) v) x := Eventually.of_forall hle
  exact (div_eq_zero_iff.mp (he.hasDerivAt_eq_zero (hf.toEquation.deriv x v ha))).resolve_right ha

theorem continuous_moment (k : ℕ) (hk : k ≤ 4) : Continuous (moment k) := by
  have h (v : V) : |‖v‖ ^ k| ≤ 1 * E v ^ 2 := by
    rw [abs_of_nonneg (by positivity),one_mul]
    calc
      _ ≤ bracket v ^ k := pow_le_pow_left₀ (norm_nonneg _) (norm_le_bracket _) _
      _ ≤ bracket v ^ 4 := pow_le_pow_right₀ (one_le_bracket v) hk
      _ = E v ^ 2 := by rw [show 4 = 2*2 from rfl,pow_mul,bracket_sq]
  exact (testCLM _ (by fun_prop) h).continuous

end Shock
