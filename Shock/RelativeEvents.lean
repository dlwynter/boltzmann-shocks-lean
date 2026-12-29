import Shock.Probe

/-! At least half the outgoing directions give both children a normal
component of magnitude at least one twelfth of their relative speed. -/
noncomputable section
open MeasureTheory Set HardSpheres
open OAI.BoltzmannNonuniqueness.ReferenceGeometry (child sphereProbability)
namespace Shock

def normalEvent := {p : V × V |
  ‖p.1-p.2‖ ≤ 12*|axial p.1| ∧ ‖p.1-p.2‖ ≤ 12*|axial p.2|}

lemma normalEvent_meas : MeasurableSet normalEvent := by
  change MeasurableSet ({p : V × V | ‖p.1-p.2‖ ≤ 12*|axial p.1|} ∩
    {p : V × V | ‖p.1-p.2‖ ≤ 12*|axial p.2|})
  exact MeasurableSet.inter (measurableSet_le (by fun_prop) (by unfold axial; fun_prop))
    (measurableSet_le (by fun_prop) (by unfold axial; fun_prop))

def normalProbe (k : ℕ) : Probe where
  test := normalEvent.indicator (fun p => min (‖p.1-p.2‖^k) 1)
  measurable := (show Measurable (fun p : V × V => min (‖p.1-p.2‖^k) 1) by fun_prop).indicator
    normalEvent_meas
  bound p := by
    by_cases h : p ∈ normalEvent
    · rw [indicator_of_mem h]
      exact ⟨by positivity,min_le_right _ _⟩
    rw [indicator_of_notMem h]
    exact ⟨le_rfl,zero_le_one⟩

lemma child_relative (v w : V) (n : S) :
    ‖child v w n - child v w (-(n:V))‖ = ‖v-w‖ := by
  have h : child v w n - child v w (-(n:V)) = ‖v-w‖ • (n:V) := by
    unfold child
    module
  rw [h,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    mem_sphere_zero_iff_norm.mp n.property,mul_one]

lemma normalEvent_children (v w : V) (n : S) (hr : 0 < ‖v-w‖)
    (ha : n ∉ heightSet (-(axial v+axial w)/‖v-w‖) (1/6))
    (hb : n ∉ heightSet ((axial v+axial w)/‖v-w‖) (1/6)) :
    (child v w n,child v w (-(n:V))) ∈ normalEvent := by
  change ¬ |axial n - -(axial v+axial w)/‖v-w‖| ≤ 1/6 at ha
  change ¬ |axial n - (axial v+axial w)/‖v-w‖| ≤ 1/6 at hb
  change ‖child v w n-child v w (-(n:V))‖ ≤ 12*|axial (child v w n)| ∧
    ‖child v w n-child v w (-(n:V))‖ ≤ 12*|axial (child v w (-(n:V)))|
  rw [child_relative]
  constructor
  · change ‖v-w‖ ≤ 12*|1/2*(axial v+axial w)+‖v-w‖/2*axial n|
    by_contra! hx
    apply ha
    rw [abs_le]
    rcases abs_le.mp (show |1/2*(axial v+axial w)+‖v-w‖/2*axial n| ≤ ‖v-w‖/12 by
      linarith) with ⟨h₁,h₂⟩
    constructor <;> field_simp <;> linarith
  · change ‖v-w‖ ≤ 12*|1/2*(axial v+axial w)+‖v-w‖/2*(-axial n)|
    by_contra! hx
    apply hb
    rw [abs_le]
    rcases abs_le.mp (show |1/2*(axial v+axial w)+‖v-w‖/2*(-axial n)| ≤ ‖v-w‖/12 by
      linarith) with ⟨h₁,h₂⟩
    constructor <;> field_simp <;> linarith

lemma normalProbe_gain (k : ℕ) (v w : V) :
    ‖v-w‖ * min (‖v-w‖^k) 1 / 2 ≤ (normalProbe k).gain v w := by
  rw [Probe.gain_eq]
  rcases (norm_nonneg (v-w)).eq_or_lt with h|hr
  · rw [← h,zero_mul,zero_mul,zero_div]
  let μ := sphereProbability
  let a := -(axial v+axial w)/‖v-w‖
  let b := (axial v+axial w)/‖v-w‖
  let A := min (‖v-w‖^k) 1
  let f := (normalProbe k).children v w
  let bad (z : ℝ) := (heightSet z (1/6)).indicator (fun _ => A)
  have hA : 0 ≤ A := by unfold A; positivity
  have hi (z) : Integrable (bad z) μ := (integrable_const _).indicator (heightMeas _ _)
  have hb (z) : (∫ n, bad z n ∂μ) ≤ A/4 := by
    rw [show bad z = _ from rfl,integral_indicator (heightMeas z (1/6)),setIntegral_const,smul_eq_mul]
    have ht : μ.real (heightSet z (1/6)) ≤ 1/4 :=
      (height_probability z (by norm_num : (0:ℝ) ≤ 1/6)).trans (by norm_num)
    linarith only [mul_le_mul_of_nonneg_right ht hA]
  have hn (z n) : 0 ≤ bad z n := indicator_nonneg (fun _ _ => hA) _
  have hf : Integrable f μ := (normalProbe k).children_int _ _ _
  have hx : (∫ _ : S, A ∂μ) ≤ ∫ n, f n + (bad a n + bad b n) ∂μ := by
    apply integral_mono (integrable_const _) (hf.add ((hi a).add (hi b)))
    intro n
    simp only [Pi.add_apply]
    have hp : 0 ≤ f n := ((normalProbe k).bound _).1
    by_cases h₁ : n ∈ heightSet a (1/6)
    · have hh : bad a n = A := indicator_of_mem h₁ _
      linarith only [hh,hp,hn b n]
    by_cases h₂ : n ∈ heightSet b (1/6)
    · have hh : bad b n = A := indicator_of_mem h₂ _
      linarith only [hh,hp,hn a n]
    have he : f n = A := by
      unfold f Probe.children normalProbe
      simp only [indicator_of_mem (normalEvent_children v w n hr h₁ h₂),child_relative]
      rfl
    linarith only [he,hn a n,hn b n]
  have hj : Integrable (fun n => bad a n + bad b n) μ := (hi a).add (hi b)
  rw [integral_const,probReal_univ,one_smul,integral_add hf hj,integral_add (hi a) (hi b)] at hx
  have ht : A/2 ≤ ∫ n, f n ∂μ := by linarith only [hx,hb a,hb b]
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ht hr.le

lemma normalProbe_zero_loss (v w : V) :
    (normalProbe 0).loss v w ≤ 12 * |axial v| := by
  by_cases h : (v,w) ∈ normalEvent
  · simp only [Probe.loss,normalProbe,indicator_of_mem h,pow_zero,min_self,mul_one]
    exact h.1
  simp only [Probe.loss,normalProbe,indicator_of_notMem h,mul_zero]
  positivity

lemma normalProbe_three_loss (v w : V) :
    (normalProbe 3).loss v w ≤ 12^4 * (axial v ^ 2 * axial w ^ 2) := by
  by_cases h : (v,w) ∈ normalEvent
  · have h₁ : ‖v-w‖ ≤ 12*|axial v| := h.1
    have h₂ : ‖v-w‖ ≤ 12*|axial w| := h.2
    have hu := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h₁ 2)
      (pow_le_pow_left₀ (norm_nonneg _) h₂ 2) (sq_nonneg _) (sq_nonneg _)
    rw [mul_pow,mul_pow,sq_abs,sq_abs] at hu
    simp only [Probe.loss,normalProbe,indicator_of_mem h]
    linarith only [hu,mul_le_mul_of_nonneg_left (min_le_left (‖v-w‖^3) 1) (norm_nonneg (v-w))]
  simp only [Probe.loss,normalProbe,indicator_of_notMem h,mul_zero]
  positivity
end Shock
