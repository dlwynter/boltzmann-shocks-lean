import HardSpheres.Expansion

/-! One set of constants for the polynomial and Gaussian comparisons. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace HardSpheres

def warm8 (b : ℝ) (u : V) := maxwell8 1 (3*b/4) u

structure Comparison8 (A b : ℝ) (u : V) (R m D : ℝ) : Prop where
  radius : 0 < R
  lower : 0 < m
  constant : 0 < D
  freq : ∀ v, m ≤ frequency8 (maxwell8 A b u) v
  poly : ∀ v, R ≤ E v → W v * positiveLinear (maxwell8 A b u) eighthProfile v ≤
    31/32 * frequency8 (maxwell8 A b u) v
  gauss : ∀ v, R ≤ E v → positiveLinear (maxwell8 A b u) (warm8 b u) v ≤
    31/32 * frequency8 (maxwell8 A b u) v * warm8 b u v
  quad : ∀ {h : V → ℝ} {d : ℝ}, Measurable h → 0 ≤ d → (∀ w, W w * |h w| ≤ 1) →
    (∀ w, E w^3 * |h w| ≤ d) → ∀ v, W v * |velocityQ h v| ≤
      D * d * frequency8 (maxwell8 A b u) v

theorem comparison8_exists {A b : ℝ} (hA : 0 < A) (hb : 0 < b) (u : V) :
    ∃ R m D : ℝ, Comparison8 A b u R m D := by
  obtain ⟨R,hR,hp⟩ := high_velocity_gap hA hb u
  obtain ⟨R',_,hg⟩ := gaussian_linear_gap hA hb u (by norm_num : (0:ℝ) < 31/32)
  obtain ⟨m,hm,hν⟩ := maxwell8_frequency_lower hA hb u
  obtain ⟨D,hD,hq⟩ := quadratic_bound hA hb u
  refine ⟨max R R',m,D,hR.trans_le (le_max_left _ _),hm,hD,fun v => ?_,
    fun v hv => hp v ((le_max_left _ _).trans hv),
    fun v hv => hg v ((le_max_right _ _).trans hv),?_⟩
  · exact (le_mul_of_one_le_right hm.le (le_add_of_nonneg_right (norm_nonneg v))).trans (hν v)
  intro h d hn hd hh hw v
  simpa only [mul_one] using hq hn zero_le_one hd hh hw v

def gaussPoly (b : ℝ) (u : V) (C γ : ℝ) (v : V) :=
  C * warm8 b u v + γ * eighthProfile v

theorem gaussPoly_nonneg {C γ : ℝ} (hC : 0 ≤ C) (hγ : 0 ≤ γ) (b : ℝ) (u v : V) :
    0 ≤ gaussPoly b u C γ v :=
  add_nonneg (mul_nonneg hC (maxwell8_pos zero_lt_one _ _ _).le)
    (mul_nonneg hγ (eighthProfile_bound v).1)

theorem gaussPoly_bound {C γ b : ℝ} (hb : 0 < b) (hC : 0 ≤ C) (hγ : 0 ≤ γ) (u : V) :
    ∃ M : ℝ, ∀ w, 0 ≤ gaussPoly b u C γ w ∧ W w * gaussPoly b u C γ w ≤ M := by
  obtain ⟨B,_,h⟩ := maxwell8_bound zero_le_one (by positivity : 0 < 3*b/4) u
  refine ⟨C*B+γ,fun w => ⟨gaussPoly_nonneg hC hγ b u w,?_⟩⟩
  unfold gaussPoly warm8
  linarith only [mul_le_mul_of_nonneg_left (h w).2 hC,
    mul_le_mul_of_nonneg_left (eighthProfile_bound w).2 hγ]

theorem Comparison8.majorant {A b R m D C γ : ℝ} {u : V} (h : Comparison8 A b u R m D)
    (hA : 0 < A) (hb : 0 < b) (hC : 0 ≤ C) (hγ : 0 ≤ γ) {k : V → ℝ}
    (hk : ∀ w, |k w| ≤ gaussPoly b u C γ w) {v : V} (hv : R ≤ E v) :
    W v * |linearPart (maxwell8 A b u) k v| ≤
      31/32 * frequency8 (maxwell8 A b u) v * (C * W v * warm8 b u v + γ) := by
  obtain ⟨_,_,hg⟩ := maxwell8_bound hA.le hb u
  obtain ⟨_,_,hw⟩ := maxwell8_bound zero_le_one (by positivity : 0 < 3*b/4) u
  obtain ⟨_,ht⟩ := gaussPoly_bound hb hC hγ u
  have hn : Measurable (gaussPoly b u C γ) :=
    (measurable_const.mul (maxwell8_continuous _ _ _).measurable).add
      (measurable_const.mul eighthProfile_measurable)
  have hm := (maxwell8_continuous A b u).measurable
  refine (mul_le_mul_of_nonneg_left (linearPart_le_positive hm hn hg ht hk v) (W_pos v).le).trans ?_
  have he := positiveLinear_add hm (maxwell8_continuous 1 (3*b/4) u).measurable
    eighthProfile_measurable (abs_velocity_bound hg) (abs_velocity_bound hw)
    (abs_velocity_bound eighthProfile_bound) C γ v
  unfold gaussPoly warm8
  rw [he]
  have hh := h.gauss v hv
  unfold warm8 at hh
  linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg hC (W_pos v).le),
    mul_le_mul_of_nonneg_left (h.poly v hv) hγ]

theorem compact_gaussian_cover {b : ℝ} (hb : 0 < b) (u : V) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v, E v ≤ R → eighthProfile v ≤ C * warm8 b u v := by
  let C := Real.exp (3*b/4 * (R + ‖u‖)^2)
  refine ⟨C,Real.exp_pos _,?_⟩
  intro v hv
  have hn : ‖v-u‖ ≤ R + ‖u‖ :=
    (norm_sub_le _ _).trans (add_le_add_left ((norm_le_E _).trans hv) _)
  have hp : eighthProfile v ≤ 1 := inv_le_one_of_one_le₀ (one_le_W _)
  refine hp.trans ?_
  rw [warm8,maxwell8,one_mul]
  unfold C
  rw [← Real.exp_add,Real.one_le_exp_iff]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2)
    (by positivity : 0 ≤ 3*b/4)]

end HardSpheres
