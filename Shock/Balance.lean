import Shock.Weak

/-! Exact balance on finite spatial intervals. -/
noncomputable section
open MeasureTheory Filter Topology Set HardSpheres
open OAI.BoltzmannNonuniqueness OAI.BoltzmannNonuniqueness.CollisionCompactness
namespace Shock

variable {φ : V → ℝ} {C : ℝ} {F : Path} {m : ℝ}

theorem Cubic.jump_integrable (h : Cubic φ C) (g : Y) :
    Integrable (fun z => collisionJump (extendV φ) z * preRate (extendV (phys g)) z)
      collisionVol := by
  let f := extendV (phys g)
  let ψ := extendV φ
  have hm : Measurable f := (phys_continuous g).measurable.comp measurable_snd
  have hi : Integrable (testRate ψ (preRate f)) collisionVol :=
    h.test_rate (preRate_measurable hm) (pairWeight_pre g)
  have hj : Integrable (testRate ψ (postRate f)) collisionVol :=
    h.test_rate ((preRate_measurable hm).comp scatterTriple_measurable) (pairWeight_post g)
  have hs := particleSwap_measurePreserving (volume : Measure X)
  have he := scatterTriple_measurePreserving (volume : Measure X)
  have hr := hs.integrable_comp_of_integrable hi
  have hl := he.integrable_comp_of_integrable hj
  have ht := he.integrable_comp_of_integrable (hs.integrable_comp_of_integrable hj)
  apply (((hl.add ht).sub hi).sub hr).congr
  filter_upwards [] with z
  simp only [Pi.add_apply,Pi.sub_apply,Function.comp_apply,testRate,
    postRate_particleSwap,preRate_particleSwap,postRate_scatter_full]
  change ψ (z.1.1,scatterLeft z.1.2.1 z.1.2.2 z.2) * preRate f z +
    ψ (z.1.1,scatterRight z.1.2.1 z.1.2.2 z.2) * preRate f z -
    ψ (z.1.1,z.1.2.1) * preRate f z - ψ (z.1.1,z.1.2.2) * preRate f z =
    collisionJump ψ z * preRate f z
  unfold collisionJump
  ring

theorem Cubic.Q_majorant (h : Cubic φ C) (F : Path) (x : ℝ) (v : V) :
    ‖φ v * velocityQ (phys (F x)) v‖ ≤ (2*C*qBound ‖F‖) * (E v ^ 2)⁻¹ := by
  have hQ := Q_bound ‖F‖ (F x) (fun w =>
    (phys_bound _ w).trans (F.norm_coe_le_norm x)) v
  have hv := E_pos v
  have hb : 0 < bracket v := zero_lt_one.trans_le (one_le_bracket v)
  have hq : 0 ≤ qBound ‖F‖ := by
    have := gainFluxConstant_pos
    have := velocityMass_nonneg
    unfold qBound
    positivity
  have hc := h.nn
  have hr : 1 + ‖v‖ ≤ 2 * bracket v := by linarith [one_le_bracket v,norm_le_bracket v]
  have hw := hQ.trans (mul_le_mul_of_nonneg_left hr hq)
  rw [Real.norm_eq_abs,abs_mul,le_mul_inv_iff₀ (pow_pos hv _)]
  apply le_of_mul_le_mul_left _ (pow_pos hv 2)
  have hu := mul_le_mul (h.bound v) hw (mul_nonneg (W_pos _).le (abs_nonneg _)) (by positivity)
  unfold W at hu
  linarith only [hu,congrArg (fun t => 2 * C * qBound ‖F‖ * E v * t) (bracket_sq v)]

theorem Cubic.Q_on (h : Cubic φ C) (F : Path) (a b : ℝ) :
    Integrable (fun p : ℝ × V => φ p.2 * velocityQ (phys (F p.1)) p.2)
      ((volume.restrict (Ioc a b)).prod volume) := by
  apply (((integrable_inv_E_pow 2 le_rfl).const_mul (2*C*qBound ‖F‖)).comp_snd
    (volume.restrict (Ioc a b))).mono'
    ((h.meas.comp measurable_snd).mul (measurable_path_Q F)).aestronglyMeasurable
  exact Eventually.of_forall fun p => h.Q_majorant F p.1 p.2

theorem Equation.flux_balance (hf : Equation F) (h : Cubic φ C) {a b : ℝ} (hab : a < b) :
    flux φ (F b) - flux φ (F a) =
      ∫ x in Ioc a b, ∫ v, φ v * velocityQ (phys (F x)) v := by
  rw [flux,flux,← integral_sub (h.flux_integrable _) (h.flux_integrable _),
    integral_integral_swap (h.Q_on F a b)]
  apply integral_congr_ae
  filter_upwards [] with v
  rw [integral_const_mul,← intervalIntegral.integral_of_le hab.le,← hf.balance a b hab]
  ring

structure Invariant (φ : V → ℝ) : Prop extends Cubic φ 1 where
  conserved : ∀ v w : V, ∀ n : S,
    φ (scatterLeft v w n) + φ (scatterRight v w n) = φ v + φ w

theorem Invariant.cancel (h : Invariant φ) (g : Y) : (∫ v, φ v * velocityQ (phys g) v) = 0 := by
  have hz (z : CollisionSpace) : collisionJump (extendV φ) z = 0 := by
    unfold collisionJump extendV
    rw [h.conserved _ _ z.2]
    ring
  rw [h.toCubic.weak]
  simp [hz]

theorem Equation.flux_eq (hf : Equation F) (h : Invariant φ) (x y : ℝ) :
    flux φ (F x) = flux φ (F y) := by
  have hh (a b : ℝ) (hab : a < b) : flux φ (F b) = flux φ (F a) := by
    apply sub_eq_zero.mp
    rw [hf.flux_balance h.toCubic hab]
    simp [h.cancel]
  rcases lt_trichotomy x y with hxy|rfl|hyx
  · exact (hh _ _ hxy).symm
  · rfl
  exact hh _ _ hyx

theorem Signed.flux_eq (hf : Signed m F) (h : Invariant φ) (x : ℝ) :
    flux φ (F x) = flux φ (left m) :=
  tendsto_nhds_unique
    (show Tendsto (flux φ ∘ F) atBot (𝓝 (flux φ (F x))) from
      tendsto_const_nhds.congr' (Eventually.of_forall fun y => hf.toEquation.flux_eq h x y))
    ((h.toCubic.flux_continuous.tendsto _).comp hf.upstream)

theorem invariant_of_bound (hm : Measurable φ) (h : ∀ v, |φ v| ≤ E v)
    (hc : ∀ v w : V, ∀ n : S, φ (scatterLeft v w n) + φ (scatterRight v w n) = φ v + φ w) :
    Invariant φ :=
  ⟨⟨hm,zero_le_one,fun v => by
    rw [one_mul]
    exact (h v).trans (le_mul_of_one_le_right (E_pos v).le (one_le_bracket v))⟩,hc⟩

theorem invariant_mass : Invariant (fun _ => 1) :=
  invariant_of_bound measurable_const (fun v => by simpa using one_le_E v) (by intros; rfl)

theorem invariant_coord (i : Fin 3) : Invariant (fun v => v i) :=
  invariant_of_bound (by fun_prop)
    (fun v => by simpa using (PiLp.norm_apply_le v i).trans (norm_le_E v))
    (fun v w n => congrArg (fun u : V => u i) (scatter_momentum v w n))

theorem invariant_energy : Invariant (fun v => ‖v‖^2) :=
  invariant_of_bound (by fun_prop)
    (fun v => by rw [abs_of_nonneg (sq_nonneg _)]; unfold E; linarith)
    (fun v w n => scatter_energy v w n (mem_sphere_zero_iff_norm.mp n.property))

end Shock
