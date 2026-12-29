import HardSpheres.WeakBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Weak collision identities and normalization for velocity-only functions. -/

noncomputable section
open MeasureTheory Set
open OAI.BoltzmannNonuniqueness
open OAI.BoltzmannNonuniqueness.CollisionCompactness
namespace HardSpheres

theorem jump_swap (ψ : Slice) (z : CollisionSpace) :
    collisionJump ψ (particleSwap z) = collisionJump ψ z := by
  rcases z with ⟨⟨x,v,w⟩,n⟩
  change collisionJump ψ ((x,w,v),n) = _
  simp only [collisionJump,scatterLeft_swap v w,scatterRight_swap v w]
  ring

def fullQ (f : Slice) (z : Z) := gain f z - loss f z

theorem full_test {M : ℝ} (hM : 0 ≤ M) {f : Slice} (hm : Measurable f)
    (hf : ∀ z, 0 ≤ f z ∧ W z.2 * f z ≤ M) {ψ : Slice} (hψm : Measurable ψ)
    (hψ : ∀ z, |ψ z| ≤ 1 * E z.2) :
    Integrable (fun z => ψ z * gain f z) phaseVol ∧
    Integrable (fun z => ψ z * loss f z) phaseVol ∧
    (∫ z, ψ z * fullQ f z ∂phaseVol) =
      (∫ z, collisionJump ψ z * preRate f z ∂collisionVol) / (4 * Real.pi) := by
  obtain ⟨hi,hj⟩ := integrable_testRates hM hm hf hψm zero_le_one hψ
  have hp := collision_test_marginal (μ := (volume : Measure X)) (postRate f) ψ hj
  have hl := collision_test_marginal (μ := (volume : Measure X)) (preRate f) ψ hi
  have hx : Integrable (fun z => ψ z * gainDensity f z) phaseVol := hp.1
  have hy : Integrable (fun z => ψ z * lossDensity f z) phaseVol := hl.1
  constructor
  · simp_rw [gain_eq_upstream,← mul_div_assoc]
    exact hx.div_const _
  constructor
  · simp_rw [loss_eq_upstream,← mul_div_assoc]
    exact hy.div_const _
  simp_rw [fullQ,gain_eq_upstream,loss_eq_upstream,← sub_div,← mul_div_assoc,mul_sub]
  rw [integral_div,integral_sub hx hy,phaseVol]
  unfold gainDensity lossDensity collisionVol
  rw [hp.2,hl.2,full_weak_identity (μ := (volume : Measure X)) f ψ hi hj]
  ring

theorem full_test_integrable {M : ℝ} (hM : 0 ≤ M) {f : Slice} (hm : Measurable f)
    (hf : ∀ z, 0 ≤ f z ∧ W z.2 * f z ≤ M) {ψ : Slice} (hψm : Measurable ψ)
    (hψ : ∀ z, |ψ z| ≤ 1 * E z.2) :
    Integrable (fun z => ψ z * fullQ f z) phaseVol := by
  obtain ⟨hg,hl,_⟩ := full_test hM hm hf hψm hψ
  simp_rw [fullQ,mul_sub]
  exact hg.sub hl

theorem space_const8 (c : ℝ) : (∫ _x : X, c) = c := by
  have h := AddCircle.intervalIntegral_preimage 1 0 (fun _ : X => c)
  simpa using h.symm

end HardSpheres
