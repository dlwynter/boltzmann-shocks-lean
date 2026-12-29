import Shock.Fredholm.Frequency
import Shock.Fredholm.Linearized

/-! Uniform high output contraction, before taking a transport inverse.
The kernel is exactly the inherited sum of the two impact-normal mixed
terms minus the partner frequency term. -/
noncomputable section
open HardSpheres MeasureTheory Filter Topology Set
open scoped ZeroAtInfty
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

theorem uniform_velocity_tail {K : Set Velocity} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R > 0, ∀ v, R ≤ E v → ∀ f ∈ K, ‖f.val v‖ ≤ δ := by
  have ht := uniform_tail (hK.image Weighted.continuous_val) hδ
  obtain ⟨S,hs,hout⟩ := mem_cocompact.mp ht
  obtain ⟨r,hr⟩ := hs.exists_bound_of_continuousOn (f := E)
    (show Continuous E by unfold E; fun_prop).continuousOn
  refine ⟨max 1 (r+1), zero_lt_one.trans_le (le_max_left _ _),fun v hv f hf => ?_⟩
  have hn : v ∉ S := fun h => by
    have hb := hr v h
    linarith [(le_max_right 1 (r+1)).trans hv, le_abs_self (E v), Real.norm_eq_abs (E v)]
  exact (hout hn _ ⟨f,hf,rfl⟩).le

lemma eighth_upper (v : V) :
    frequency8 eighthProfile v ≤ (2 * velocityMass) * speed v := by
  have h := frequency_sixth (integrable_frequency8 eighthProfile_measurable eighthProfile_bound)
    (fun w => (eighthProfile_bound w).1) (sixth_le_eighth eighthProfile_bound) v
  have hl : 1 + ‖v‖ ≤ 2 * speed v := by linarith [one_le_speed v,norm_le_speed v]
  linarith only [h,mul_le_mul_of_nonneg_right hl velocityMass_nonneg]

theorem uniform_high_envelope {K : Set Velocity} (hK : IsCompact K) (ha : ∀ f ∈ K, Active f) :
    ∃ R > 0, ∀ v, R ≤ E v → ∀ f ∈ K,
      W v * positiveLinear (physical f) eighthProfile v ≤
        31/32 * frequency8 (physical f) v := by
  obtain ⟨c,hc,hfloor⟩ := frequency_floor hK ha
  obtain ⟨δ,hδ,hd⟩ := exists_pos_mul_lt (show (0:ℝ) < c/32 by positivity)
    ((3+2*gainFluxConstant)*(2*velocityMass))
  obtain ⟨R,hR,ht⟩ := uniform_velocity_tail hK hδ
  refine ⟨256^2*R,by positivity,fun v hv f hf => ?_⟩
  have hl := positiveLinear_local (physical_cont f).measurable (positive_bound (ha f hf).1)
    v hδ.le (fun w hw => by
      have he := ht w (by linarith) f hf
      rwa [← physical_eq, abs_of_nonneg ((ha f hf).1 w)] at he)
  have := gainFluxConstant_pos
  linarith only [hl,hfloor f hf v,mul_le_mul_of_nonneg_right hd.le (speed_pos v).le,
    mul_le_mul_of_nonneg_left (eighth_upper v)
      (by positivity : 0 ≤ (3+2*gainFluxConstant)*δ)]

lemma linearPart_envelope (f : Velocity) (hf : Nonnegative f) {h : V → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hh : ∀ w, W w * |h w| ≤ B) (v : V) :
    |linearPart (physical f) h v| ≤ B * positiveLinear (physical f) eighthProfile v := by
  let k := fun w => B * eighthProfile w
  have hk (w : V) : 0 ≤ k w ∧ W w * k w ≤ B := by
    refine ⟨mul_nonneg hB (eighthProfile_bound w).1, ?_⟩
    unfold k
    rw [mul_left_comm]
    exact mul_le_of_le_one_right hB (eighthProfile_bound w).2
  have hm := (physical_cont f).measurable
  have h₁ := abs_velocity_bound eighthProfile_bound
  have h₂ := positiveLinear_add hm eighthProfile_measurable eighthProfile_measurable
    (physical_bound f) h₁ h₁ B 0 v
  refine (linearPart_le_positive hm (measurable_const.mul eighthProfile_measurable)
    (positive_bound hf) hk (bound_by_eighthProfile hh) v).trans_eq ?_
  simpa [k,Pi.mul_def] using h₂

theorem uniform_high_contraction {K : Set Velocity} (hK : IsCompact K)
    (ha : ∀ f ∈ K, Active f) :
    ∃ R > 0, ∀ v, R ≤ E v → ∀ f ∈ K, ∀ h : Velocity,
      W v * |linearPart (physical f) (physical h) v| ≤
        31/32 * frequency8 (physical f) v * ‖h‖ := by
  obtain ⟨R,hr,he⟩ := uniform_high_envelope hK ha
  refine ⟨R,hr,fun v hv f hf h => ?_⟩
  have hl := linearPart_envelope f (ha f hf).1 (norm_nonneg h) (physical_bound h) v
  linarith only [mul_le_mul_of_nonneg_left hl (W_pos v).le,
    mul_le_mul_of_nonneg_right (he v hv f hf) (norm_nonneg h)]

/-- A compact set of correction outputs on the unit ball covers finite
sums of velocity corrections with compact coefficient ranges. -/
theorem corrected_contraction {K H : Set Velocity} (hK : IsCompact K)
    (ha : ∀ f ∈ K, Active f) (hH : IsCompact H) :
    ∃ R > 0, ∀ v, R ≤ E v → ∀ f ∈ K, ∀ h : Velocity, ‖h‖ ≤ 1 → ∀ g ∈ H,
      W v * |linearPart (physical f) (physical h) v + source g v| ≤
        63/64 * frequency8 (physical f) v := by
  obtain ⟨c,hc,hfloor⟩ := frequency_floor hK ha
  obtain ⟨R,hr,he⟩ := uniform_high_contraction hK ha
  obtain ⟨S,_,hs⟩ := uniform_velocity_tail hH (by positivity : 0 < c/64)
  refine ⟨max R S,hr.trans_le (le_max_left _ _),fun v hv f hf h hh g hg => ?_⟩
  have hν := hfloor f hf v
  have hp := (mul_pos hc (speed_pos v)).le.trans hν
  have h₁ := he v ((le_max_left _ _).trans hv) f hf h
  have h₂ : W v * |source g v| ≤ c/64 * speed v := by
    have hx := hs v ((le_max_right _ _).trans hv) g hg
    rw [← source_eq, load, div_mul_eq_mul_div,div_le_iff₀ (speed_pos v)] at hx
    exact hx
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (W_pos v).le).trans ?_
  linarith only [h₁,h₂,hν,mul_le_of_le_one_right hp hh]

end Shock.Fredholm
