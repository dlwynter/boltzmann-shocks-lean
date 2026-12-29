import Shock.Fredholm.Source
import Shock.Fredholm.Criterion

/-! Operators realizing the low/high velocity decomposition. -/
noncomputable section
open Filter Topology Set
open HardSpheres (V E W frequency8 linearPart velocityMass velocityMass_nonneg)
open scoped ZeroAtInfty BoundedContinuousFunction
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

structure Multiplier where
  φ : V → ℝ
  cont : Continuous φ
  C : ℝ
  nn : 0 ≤ C
  bound : ∀ v, |φ v| ≤ C

namespace Multiplier
variable (d : Multiplier)

def act (f : Velocity) : Velocity :=
  ⟨⟨fun v => d.φ v * f.val v,d.cont.mul f.val.continuous⟩,by
    apply squeeze_zero_norm (a := fun v => d.C * ‖f.val v‖) _
      (by simpa using (zero_at_infty f.val).norm.const_mul d.C)
    intro v
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (d.bound v) (norm_nonneg _))⟩

lemma source_act (f : Velocity) (v : V) : source (d.act f) v = d.φ v * source f v :=
  mul_div_assoc _ _ _

def lm : Velocity →ₗ[ℝ] Velocity where
  toFun := d.act
  map_add' f g := source_ext fun v => by simp only [source_add,source_act,mul_add]
  map_smul' c f := source_ext fun v => by
    change source (d.act (c • f)) v = source (c • d.act f) v
    rw [source_act,source_smul,source_smul,source_act,mul_left_comm]

lemma lm_bound (f : Velocity) : ‖d.lm f‖ ≤ d.C * ‖f‖ := by
  refine coord_norm_le (mul_nonneg d.nn (norm_nonneg f)) fun v => ?_
  change ‖d.φ v * f.val v‖ ≤ _
  exact (norm_mul_le _ _).trans (mul_le_mul (d.bound v) (point_le f.val v)
    (norm_nonneg _) d.nn)

def op : VelocityOp := LinearMap.mkContinuous (E := Velocity) (F := Velocity)
  (σ := RingHom.id ℝ) d.lm d.C d.lm_bound

lemma source_op (f : Velocity) (v : V) : source (d.op f) v = d.φ v * source f v :=
  d.source_act f v

end Multiplier

def freqMultiplier (f : Velocity) : Multiplier where
  φ v := frequency8 (physical f) v / speed v
  cont := (continuous_frequency f).div speed_cont (fun v => (speed_pos v).ne')
  C := 2*velocityMass*‖f‖
  nn := mul_nonneg (mul_nonneg (by norm_num) velocityMass_nonneg) (norm_nonneg f)
  bound v := by
    rw [abs_div,abs_of_pos (speed_pos v),div_le_iff₀ (speed_pos v),
      mul_comm (2*velocityMass) ‖f‖]
    exact normalized_frequency f v

lemma freq_source (f g : Velocity) (v : V) : source ((freqMultiplier f).op g) v =
    frequency8 (physical f) v * physical g v := by
  rw [Multiplier.source_op,source_speed g]
  change frequency8 (physical f) v / speed v * _ = _
  have := speed_pos v
  field_simp

abbrev OperatorFamily (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  X →L[ℝ] Endomorphism X

def freqLM : Velocity →ₗ[ℝ] VelocityOp where
  toFun f := (freqMultiplier f).op
  map_add' f g := by
    apply ContinuousLinearMap.ext
    intro h
    apply source_ext
    intro v
    change source ((freqMultiplier (f+g)).op h) v =
      source ((freqMultiplier f).op h + (freqMultiplier g).op h) v
    rw [source_add,freq_source,freq_source,freq_source,freq_add,add_mul]
  map_smul' c f := by
    apply ContinuousLinearMap.ext
    intro h
    apply source_ext
    intro v
    change source ((freqMultiplier (c • f)).op h) v = source (c • (freqMultiplier f).op h) v
    rw [source_smul,freq_source,freq_source,freq_smul,mul_assoc]

lemma freqLM_bound (f : Velocity) : ‖freqLM f‖ ≤ 2 * velocityMass * ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound (freqLM f) (freqMultiplier f).nn (freqMultiplier f).lm_bound

def lossField : OperatorFamily Velocity :=
  LinearMap.mkContinuous (E := Velocity) (F := VelocityOp) (σ := RingHom.id ℝ)
    freqLM (2*velocityMass) freqLM_bound

lemma lossField_apply (f g : Velocity) (v : V) :
    source (lossField f g) v = frequency8 (physical f) v * physical g v :=
  freq_source f g v

def highCut (R : ℝ) : Multiplier where
  φ v := min 1 (max 0 (E v - R))
  cont := by unfold HardSpheres.E; fun_prop
  C := 1
  nn := zero_le_one
  bound v := by
    rw [abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]
    exact min_le_left _ _

lemma highCut_zero (R : ℝ) (v : V) (h : E v < R) : (highCut R).φ v = 0 := by
  simp [highCut,max_eq_left (sub_nonpos.mpr h.le)]

lemma highCut_one (R : ℝ) (v : V) (h : R+1 ≤ E v) : (highCut R).φ v = 1 :=
  min_eq_left ((show 1 ≤ E v - R by linarith).trans (le_max_right _ _))

end Shock.Fredholm
