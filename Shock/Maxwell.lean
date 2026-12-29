import Shock.Tails
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! End states in the full weighted velocity topology. The formulas are extended
constantly below Mach one, so the maps are defined on the whole parameter line. -/
noncomputable section
open Filter Topology Set MeasureTheory HardSpheres
open scoped ZeroAtInfty RealInnerProductSpace
namespace Shock

def axis (u : ℝ) : V := EuclideanSpace.single (Fin.last 2) u

@[simp] theorem norm_axis (u : ℝ) : ‖axis u‖ = |u| := by
  simp [axis]

@[simp] theorem axial_axis (u : ℝ) : axial (axis u) = u := by
  simp [axial,axis]

@[fun_prop] theorem continuous_axis : Continuous axis := by
  have he (u : ℝ) : axis u = u • axis 1 := by
    ext i
    by_cases h : i = Fin.last 2 <;> simp [axis, h]
  rw [show axis = (fun u => u • axis 1) from funext he]
  exact continuous_id.smul continuous_const

theorem shifted_sq (u : ℝ) (v : V) :
    ‖v - axis u‖ ^ 2 = ‖v‖ ^ 2 - 2 * (u * axial v) + u ^ 2 := by
  rw [norm_sub_sq_real,norm_axis,sq_abs]
  simp [axis, axial, EuclideanSpace.inner_single_right]

def kernel (u b : ℝ) (v : V) := W v * Real.exp (-b * ‖v - axis u‖ ^ 2)

theorem tendsto_E : Tendsto E (cocompact V) atTop :=
  tendsto_atTop_mono norm_le_E tendsto_norm_cocompact_atTop

theorem kernel_decay {ι : Type*} {l : Filter ι} {u b : ι → ℝ} {u₀ b₀ : ℝ}
    (hu : Tendsto u l (𝓝 u₀)) (hb : Tendsto b l (𝓝 b₀)) (hp : 0 < b₀)
    {v : ι → V} (hv : Tendsto v l (cocompact V)) :
    Tendsto (fun i => kernel (u i) (b i) (v i)) l (𝓝 0) := by
  have hE := tendsto_E.comp hv
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 (b₀/8)
    (by positivity)).comp hE
  simp only [Function.comp_def,Real.rpow_ofNat] at ht
  refine squeeze_zero' (Eventually.of_forall fun i =>
    mul_nonneg (W_pos _).le (Real.exp_pos _).le) ?_ ht
  filter_upwards [hb.eventually (lt_mem_nhds (show b₀/2 < b₀ by linarith)),
    (hu.pow 2).eventually (gt_mem_nhds (show u₀^2 < u₀^2+1 by linarith)),
    hE.eventually (eventually_ge_atTop (4 * u₀^2 + 6))] with i hi hj hk
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (W_pos _).le
  have h := norm_add_le (v i - axis (u i)) (axis (u i))
  rw [sub_add_cancel, norm_axis] at h
  change b₀/2 < b i at hi
  change u i ^ 2 < _ at hj
  change _ ≤ E (v i) at hk
  have hn : E (v i) ≤ 4 * ‖v i - axis (u i)‖^2 := by
    unfold E at *
    nlinarith only [hj,hk,pow_le_pow_left₀ (norm_nonneg _) h 2,
      sq_abs (u i), sq_nonneg (‖v i - axis (u i)‖ - |u i|)]
  linarith only [mul_le_mul_of_nonneg_left hn hp.le,
    mul_le_mul_of_nonneg_right hi.le (sq_nonneg ‖v i - axis (u i)‖)]

def gaussian (A u b : ℝ) (hb : 0 < b) : Y :=
   { toFun := fun v => A * kernel u b v
     continuous_toFun := by unfold kernel W E; fun_prop
     zero_at_infty' := by
       simpa using (kernel_decay (u := fun _ : V => u) (b := fun _ => b)
         tendsto_const_nhds tendsto_const_nhds hb (tendsto_id (x := cocompact V))).const_mul A }

theorem phys_gaussian (A u b : ℝ) (hb : 0 < b) (v : V) :
    phys (gaussian A u b hb) v = A * Real.exp (-b * ‖v - axis u‖^2) := by
  apply mul_left_cancel₀ (W_pos v).ne'
  rw [weighted_phys]
  change A * (W v * _) = _
  ring

def amplitude (ρ T : ℝ) := ρ / (2 * Real.pi * T) ^ ((3:ℝ) / 2)
def maxwell (ρ u T : ℝ) (hT : 0 < T) : Y :=
  gaussian (amplitude ρ T) u (1/(2*T)) (by positivity)

def density (g : Y) := ∫ v, phys g v
def moment (k : ℕ) (g : Y) := ∫ v, ‖v‖ ^ k * phys g v

theorem continuous_density : Continuous density := by
  have h (v : V) : |(1:ℝ)| ≤ 1 * E v ^ 2 := by
    simpa using one_le_pow₀ (one_le_E v) (n := 2)
  have he : density = ⇑(testCLM (fun _ => 1) measurable_const h) := by
    funext g
    change _ = ∫ v, (1:ℝ) * phys g v
    simp [density]
  rw [he]
  exact ContinuousLinearMap.continuous _

theorem density_maxwell (ρ u T : ℝ) (hT : 0 < T) :
    density (maxwell ρ u T hT) = ρ := by
  unfold density maxwell
  simp_rw [phys_gaussian]
  rw [integral_const_mul,integral_sub_right_eq_self
    (fun v : V => Real.exp (-(1/(2*T)) * ‖v‖^2)) (axis u),
    GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity)]
  simp only [finrank_euclideanSpace,Fintype.card_fin,Nat.cast_ofNat,amplitude]
  rw [show Real.pi / (1/(2*T)) = 2*Real.pi*T by field_simp]
  exact div_mul_cancel₀ _ (by positivity)

theorem maxwell_pos {ρ : ℝ} (hρ : 0 < ρ) (u T : ℝ) (hT : 0 < T) (v : V) :
    0 < phys (maxwell ρ u T hT) v := by
  rw [maxwell,phys_gaussian]
  unfold amplitude
  positivity

def speed (m : ℝ) := Real.sqrt (5/3) * max 1 m
def compression (m : ℝ) := 4 * (max 1 m)^2 / ((max 1 m)^2 + 3)
def temperature (m : ℝ) :=
  (5 * (max 1 m)^2 - 1) * ((max 1 m)^2 + 3) / (16 * (max 1 m)^2)

theorem compression_pos (m : ℝ) : 0 < compression m := by
  have h : 0 < max 1 m := lt_max_of_lt_left zero_lt_one
  unfold compression
  positivity

theorem temperature_pos (m : ℝ) : 0 < temperature m := by
  have h : 0 < max 1 m := lt_max_of_lt_left zero_lt_one
  have h' : 0 < 5 * (max 1 m)^2 - 1 := by nlinarith [le_max_left (1:ℝ) m]
  unfold temperature
  positivity

theorem compression_strict {m : ℝ} (hm : 1 < m) : 1 < compression m := by
  rw [compression,max_eq_right hm.le,lt_div_iff₀ (by positivity)]
  nlinarith

def left (m : ℝ) := maxwell 1 (speed m) 1 one_pos
def right (m : ℝ) := maxwell (compression m) (speed m / compression m) (temperature m)
  (temperature_pos m)

@[simp] theorem density_left (m : ℝ) : density (left m) = 1 := density_maxwell ..
@[simp] theorem density_right (m : ℝ) : density (right m) = compression m := density_maxwell ..
@[simp] theorem compression_one : compression 1 = 1 := by norm_num [compression]
@[simp] theorem temperature_one : temperature 1 = 1 := by norm_num [temperature]
@[simp] theorem right_one : right 1 = left 1 := by
  simp [right,left,compression_one,temperature_one]

theorem left_pos (m : ℝ) (v : V) : 0 < phys (left m) v :=
  maxwell_pos zero_lt_one _ _ _ v
theorem right_pos (m : ℝ) (v : V) : 0 < phys (right m) v :=
  maxwell_pos (compression_pos m) _ _ _ v

end Shock
