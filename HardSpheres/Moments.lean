import HardSpheres.Geometry
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! Finite moments of the polynomial velocity weight. -/
noncomputable section
open MeasureTheory

namespace HardSpheres

theorem measurable_E : Measurable E := by unfold E; fun_prop

theorem measurable_W : Measurable W := measurable_E.pow_const _

theorem integrable_inv_E_pow (k : ℕ) (hk : 2 ≤ k) :
    Integrable (fun v : V => (E v ^ k)⁻¹) := by
  have hdim : (Module.finrank ℝ V : ℝ) < 2 * (k : ℝ) := by
    simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat]
    exact_mod_cast (by omega : 3 < 2 * k)
  have hi := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure V)) hdim
  have hpow : -(2 * (k : ℝ)) / 2 = -(k : ℝ) := by ring
  simpa only [hpow, Real.rpow_neg_natCast, zpow_neg, zpow_natCast, E] using hi

theorem norm_le_E (v : V) : ‖v‖ ≤ E v := by
  unfold E
  nlinarith [sq_nonneg (‖v‖ - 1)]

def velocityMass := ∫ v : V, (E v ^ 2)⁻¹

theorem velocityMass_nonneg : 0 ≤ velocityMass := integral_nonneg (fun _ => by positivity)

end HardSpheres
