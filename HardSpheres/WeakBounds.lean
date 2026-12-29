import HardSpheres.CollisionL1
import OAI.MathematicalPhysics.Boltzmann.Collision.CollisionDissipation

/-! Integrability for general tests of at most quadratic velocity growth, before
and after the collision change of variables. -/
noncomputable section
open MeasureTheory Set
open OAI.BoltzmannNonuniqueness
open OAI.BoltzmannNonuniqueness.CollisionCompactness
namespace HardSpheres

abbrev CollisionSpace := (X × (V × V)) × S
def collisionVol : Measure CollisionSpace :=
  ((volume : Measure X).prod (volume : Measure (V × V))).prod sphereArea

def energyPair (z : CollisionSpace) := E z.1.2.1 + E z.1.2.2

theorem preRate_energy_bound {M : ℝ} (hM : 0 ≤ M) {f : Slice}
    (hf : ∀ z, 0 ≤ f z ∧ W z.2 * f z ≤ M) (z : CollisionSpace) :
    energyPair z * preRate f z ≤
      4 * M ^ 2 * ((E z.1.2.1 ^ 2)⁻¹ * (E z.1.2.2 ^ 2)⁻¹) := by
  rcases z with ⟨⟨x,v,w⟩,n⟩
  change (E v + E w) * (collisionKernel v w n * f (x,v) * f (x,w)) ≤
    4 * M ^ 2 * ((E v ^ 2)⁻¹ * (E w ^ 2)⁻¹)
  have hv := E_pos v
  have hw := E_pos w
  have he : E v + E w ≤ 2 * E v * E w := by
    nlinarith [one_le_E v, one_le_E w]
  have hk : collisionKernel v w n ≤ 2 * E v * E w :=
    (collisionKernel_le_norm _ _ _).trans ((norm_sub_le _ _).trans
      ((add_le_add (norm_le_E v) (norm_le_E w)).trans he))
  have hv' : E v ^ 2 * f (x,v) ≤ M * (E v ^ 2)⁻¹ := by
    rw [le_mul_inv_iff₀ (by positivity)]
    convert (hf (x,v)).2 using 1
    unfold W
    ring
  have hw' : E w ^ 2 * f (x,w) ≤ M * (E w ^ 2)⁻¹ := by
    rw [le_mul_inv_iff₀ (by positivity)]
    convert (hf (x,w)).2 using 1
    unfold W
    ring
  have h := mul_le_mul hv' hw' (mul_nonneg (sq_nonneg _) (hf _).1) (by positivity)
  calc
    _ ≤ 2 * E v * E w * (2 * E v * E w * f (x,v) * f (x,w)) :=
      mul_le_mul he (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hk (hf _).1) (hf _).1)
        (mul_nonneg (mul_nonneg (collisionKernel_nonneg _ _ _) (hf _).1) (hf _).1) (by positivity)
    _ ≤ _ := by nlinarith only [h]

theorem integrable_energyPair_preRate {M : ℝ} (hM : 0 ≤ M) {f : Slice} (hm : Measurable f)
    (hf : ∀ z, 0 ≤ f z ∧ W z.2 * f z ≤ M) :
    Integrable (fun z => energyPair z * preRate f z) collisionVol := by
  have hi := integrable_inv_E_pow 2 le_rfl
  have hb := ((((hi.mul_prod hi).const_mul (4 * M ^ 2)).comp_snd
    (volume : Measure X)).comp_fst sphereArea)
  have he : Measurable energyPair := by unfold energyPair E; fun_prop
  rw [collisionVol, Measure.volume_eq_prod]
  apply hb.mono' (he.mul (preRate_measurable hm)).aestronglyMeasurable
  filter_upwards [] with z
  change ‖(E z.1.2.1 + E z.1.2.2) * preRate f z‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg (add_nonneg (E_pos _).le (E_pos _).le)
    (preRate_nonneg (fun z => (hf z).1) z))]
  exact preRate_energy_bound hM hf z

theorem integrable_energyPair_postRate {M : ℝ} (hM : 0 ≤ M) {f : Slice} (hm : Measurable f)
    (hf : ∀ z, 0 ≤ f z ∧ W z.2 * f z ≤ M) :
    Integrable (fun z => energyPair z * postRate f z) collisionVol := by
  have h := (scatterTriple_measurePreserving (volume : Measure X)).integrable_comp_of_integrable
    (integrable_energyPair_preRate hM hm hf)
  apply h.congr
  filter_upwards [] with z
  change (E (scatterLeft z.1.2.1 z.1.2.2 z.2) + E (scatterRight z.1.2.1 z.1.2.2 z.2)) *
    postRate f z = _
  rw [scatter_E]
  rfl

def testRate (ψ : Slice) (r : CollisionSpace → ℝ) (z : CollisionSpace) :=
  ψ (z.1.1,z.1.2.1) * r z

theorem integrable_testRate {r : CollisionSpace → ℝ} (hrm : Measurable r) (hr : ∀ z, 0 ≤ r z)
    (hi : Integrable (fun z => energyPair z * r z) collisionVol)
    {ψ : Slice} (hm : Measurable ψ) {C : ℝ} (hC : 0 ≤ C) (hψ : ∀ z, |ψ z| ≤ C * E z.2) :
    Integrable (testRate ψ r) collisionVol := by
  have hj : Measurable (fun z : CollisionSpace => (z.1.1,z.1.2.1)) := by fun_prop
  apply (hi.const_mul C).mono' ((hm.comp hj).mul hrm).aestronglyMeasurable
  filter_upwards [] with z
  change ‖testRate ψ r z‖ ≤ C * (energyPair z * r z)
  rw [testRate, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hr z), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((hψ _).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (E_pos _).le) hC)) (hr z)

theorem integrable_testRates {M : ℝ} (hM : 0 ≤ M) {f : Slice} (hm : Measurable f)
    (hf : ∀ z, 0 ≤ f z ∧ W z.2 * f z ≤ M) {ψ : Slice} (hψm : Measurable ψ)
    {C : ℝ} (hC : 0 ≤ C) (hψ : ∀ z, |ψ z| ≤ C * E z.2) :
    Integrable (testRate ψ (preRate f)) collisionVol ∧
    Integrable (testRate ψ (postRate f)) collisionVol := by
  have hp := preRate_nonneg (fun z => (hf z).1)
  exact ⟨integrable_testRate (preRate_measurable hm) hp
      (integrable_energyPair_preRate hM hm hf) hψm hC hψ,
    integrable_testRate ((preRate_measurable hm).comp scatterTriple_measurable)
      (fun z => hp (scatterTriple z)) (integrable_energyPair_postRate hM hm hf) hψm hC hψ⟩

end HardSpheres
