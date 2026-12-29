import HardSpheres.Expansion
import Shock.Passage
import Shock.Observables
import HardSpheres.WeakForm

/-! Weak form for signed slices and measurable tests of cubic growth.
The dummy period-one variable lets us use the exact upstream scattering
involution and both marginals without a new Jacobian argument. -/
noncomputable section
open MeasureTheory Filter Topology Set HardSpheres
open OAI.BoltzmannNonuniqueness OAI.BoltzmannNonuniqueness.CollisionCompactness
namespace Shock

def extendV (f : V → ℝ) : Slice := fun z => f z.2
def pairWeight (z : CollisionSpace) : ℝ := energyPair z * Real.sqrt (energyPair z)

private theorem pair_cost (v w : V) (n : S) :
    (E v + E w) * Real.sqrt (E v + E w) * collisionKernel v w n ≤
      8 * E v ^ 2 * E w ^ 2 := by
  have hv := E_pos v
  have hw := E_pos w
  have h₁ := (norm_le_bracket v).trans (Real.sqrt_le_sqrt
    (le_add_of_nonneg_right hw.le : E v ≤ E v + E w))
  have h₂ := (norm_le_bracket w).trans (Real.sqrt_le_sqrt
    (le_add_of_nonneg_left hv.le : E w ≤ E v + E w))
  have hk := (collisionKernel_le_norm v w n).trans ((norm_sub_le v w).trans (add_le_add h₁ h₂))
  have he : E v + E w ≤ 2 * E v * E w := by nlinarith [one_le_E v,one_le_E w]
  refine (mul_le_mul_of_nonneg_left hk (show 0 ≤ (E v + E w) * Real.sqrt (E v + E w)
    by positivity)).trans ?_
  have hs := Real.sq_sqrt (add_nonneg hv.le hw.le)
  linarith only [congrArg ((E v+E w) * ·) hs, pow_le_pow_left₀ (by positivity) he 2]

theorem pairWeight_pre (g : Y) :
    Integrable (fun z => pairWeight z * preRate (extendV (phys g)) z) collisionVol := by
  have hi := integrable_inv_E_pow 2 le_rfl
  have hb := ((((hi.mul_prod hi).const_mul (8 * ‖g‖ ^ 2)).comp_snd
    (volume : Measure X)).comp_fst sphereArea)
  have hm : Measurable (extendV (phys g)) := (phys_continuous g).measurable.comp measurable_snd
  have he : Measurable pairWeight := by unfold pairWeight energyPair E; fun_prop
  rw [collisionVol, Measure.volume_eq_prod]
  apply hb.mono' (he.mul (preRate_measurable hm)).aestronglyMeasurable
  filter_upwards [] with z
  rcases z with ⟨⟨x,v,w⟩,n⟩
  have hv := E_pos v
  have hw := E_pos w
  have hl (p : V) : E p ^ 2 * |phys g p| ≤ ‖g‖ * (E p ^ 2)⁻¹ := by
    rw [le_mul_inv_iff₀ (pow_pos (E_pos _) _)]
    have h := phys_bound g p
    unfold W at h
    linarith
  have hp := mul_le_mul (hl v) (hl w) (by positivity) (by positivity)
  change ‖((E v + E w) * Real.sqrt (E v + E w)) *
      (collisionKernel v w n * phys g v * phys g w)‖ ≤
      8 * ‖g‖^2 * ((E v ^ 2)⁻¹ * (E w ^ 2)⁻¹)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity),abs_mul,abs_mul,
    abs_of_nonneg (collisionKernel_nonneg _ _ _)]
  linarith only [hp,mul_le_mul_of_nonneg_right (pair_cost v w n)
    (show 0 ≤ |phys g v| * |phys g w| by positivity)]

theorem pairWeight_post (g : Y) :
    Integrable (fun z => pairWeight z * postRate (extendV (phys g)) z) collisionVol := by
  apply ((scatterTriple_measurePreserving (volume : Measure X)).integrable_comp_of_integrable
    (pairWeight_pre g)).congr
  filter_upwards [] with z
  have hh : energyPair (scatterTriple z) = energyPair z := scatter_E _ _ _
  simp only [Function.comp_apply,pairWeight,hh,preRate_scatter_full]

variable {φ : V → ℝ} {C : ℝ}

theorem Cubic.test_rate (h : Cubic φ C) {r : CollisionSpace → ℝ} (hm : Measurable r)
    (hi : Integrable (fun z => pairWeight z * r z) collisionVol) :
    Integrable (testRate (extendV φ) r) collisionVol := by
  have he : Measurable (testRate (extendV φ) r) :=
    (h.meas.comp (show Measurable (fun z : CollisionSpace => z.1.2.1) by fun_prop)).mul hm
  apply (hi.norm.const_mul C).mono' he.aestronglyMeasurable
  filter_upwards [] with z
  have hl : E z.1.2.1 ≤ energyPair z := le_add_of_nonneg_right (E_pos _).le
  have hp := (E_pos _).le.trans hl
  have hw : E z.1.2.1 * bracket z.1.2.1 ≤ pairWeight z :=
    mul_le_mul hl (Real.sqrt_le_sqrt hl) (Real.sqrt_nonneg _) hp
  change ‖φ z.1.2.1 * r z‖ ≤ C * ‖pairWeight z * r z‖
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((h.bound _).trans
    (mul_le_mul_of_nonneg_left (hw.trans (le_abs_self _)) h.nn)) (abs_nonneg _)

theorem loss_integrable (g : Y) (v : V) : Integrable (lossTerm (phys g) v) pairVol := by
  have ht := integrable_lossTerm (phys_continuous g).measurable.abs
    (fun w => ⟨abs_nonneg _,phys_bound g w⟩) v
  have hm : Continuous (lossTerm (phys g) v) := by
    unfold lossTerm rate collisionKernel normalComponent
    fun_prop
  apply ht.mono' hm.aestronglyMeasurable
  filter_upwards [] with p
  simp only [Real.norm_eq_abs,lossTerm,abs_mul,abs_of_nonneg (rate_nonneg _ _),le_refl]

theorem Cubic.weak (h : Cubic φ C) (g : Y) :
    (∫ v, φ v * velocityQ (phys g) v) =
      (∫ z, collisionJump (extendV φ) z * preRate (extendV (phys g)) z ∂collisionVol) /
        (4 * Real.pi) := by
  let f := extendV (phys g)
  let ψ := extendV φ
  have hm : Measurable f := (phys_continuous g).measurable.comp measurable_snd
  have hi := h.test_rate (preRate_measurable hm) (pairWeight_pre g)
  have hj := h.test_rate ((preRate_measurable hm).comp scatterTriple_measurable) (pairWeight_post g)
  have hp := collision_test_marginal (μ := (volume : Measure X)) (postRate f) ψ hj
  have hl := collision_test_marginal (μ := (volume : Measure X)) (preRate f) ψ hi
  have hx : Integrable (fun z => ψ z * gainDensity f z) phaseVol := hp.1
  have hy : Integrable (fun z => ψ z * lossDensity f z) phaseVol := hl.1
  have he : (∫ z, ψ z * fullQ f z ∂phaseVol) = ∫ v, φ v * velocityQ (phys g) v := by
    have hv (z : HardSpheres.Z) : fullQ f z = velocityQ (phys g) z.2 :=
      fullQ_fiber z (loss_integrable g z.2)
    simp_rw [hv]
    unfold phaseVol ψ extendV
    rw [integral_fun_snd (fun v => φ v * velocityQ (phys g) v)]
    simp [Measure.real]
  rw [← he]
  simp_rw [fullQ,gain_eq_upstream,loss_eq_upstream,← sub_div,← mul_div_assoc,mul_sub]
  rw [integral_div,integral_sub hx hy,phaseVol]
  unfold gainDensity lossDensity collisionVol
  rw [hp.2,hl.2,full_weak_identity (μ := (volume : Measure X)) f ψ hi hj]
  unfold ψ f
  ring

end Shock
