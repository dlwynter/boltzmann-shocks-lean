import Shock.Weighted
import Shock.Fredholm.Graph
import HardSpheres.Direct

noncomputable section
open Filter Topology MeasureTheory HardSpheres
open scoped ZeroAtInfty BoundedContinuousFunction
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false


abbrev Velocity := Shock.Weighted

def speed (v : V) := Real.sqrt (E v)
def load (v : V) := W v / speed v
def physical (f : Velocity) (v : V) := f.val v / W v
def source (g : Velocity) (v : V) := g.val v / load v

lemma speed_pos (v : V) : 0 < speed v := Real.sqrt_pos.2 (E_pos v)
lemma load_pos (v : V) : 0 < load v := div_pos (W_pos v) (speed_pos v)
lemma speed_sq (v : V) : speed v ^ 2 = E v := Real.sq_sqrt (E_pos v).le
lemma one_le_speed (v : V) : 1 ≤ speed v := Real.one_le_sqrt.2 (one_le_E v)
lemma norm_le_speed (v : V) : ‖v‖ ≤ speed v :=
  Real.le_sqrt_of_sq_le (by unfold E; linarith)
lemma speed_le_E (v : V) : speed v ≤ E v := by
  nlinarith [one_le_speed v,speed_sq v]
lemma speed_le (v : V) : speed v ≤ 1+‖v‖ := by
  apply Real.sqrt_le_iff.mpr
  unfold E
  constructor <;> nlinarith [norm_nonneg v]

@[fun_prop] lemma speed_cont : Continuous speed := by unfold speed E; fun_prop
@[fun_prop] lemma load_cont : Continuous load := by
  exact (show Continuous W by unfold W E; fun_prop).div speed_cont (fun v => (speed_pos v).ne')
@[fun_prop] lemma physical_cont (f : Velocity) : Continuous (physical f) :=
  f.val.continuous.div (by unfold W E; fun_prop) (fun v => (W_pos v).ne')
@[fun_prop] lemma source_cont (f : Velocity) : Continuous (source f) :=
  f.val.continuous.div load_cont (fun v => (load_pos v).ne')

lemma physical_eq (f : Velocity) (v : V) : W v * |physical f v| = ‖f.val v‖ := by
  rw [physical,abs_div,abs_of_pos (W_pos _),mul_div_cancel₀ _ (W_pos _).ne',Real.norm_eq_abs]

lemma physical_bound (f : Velocity) (v : V) : W v * |physical f v| ≤ ‖f‖ :=
  (physical_eq f v).trans_le (point_le f.val v)

lemma source_eq (f : Velocity) (v : V) : load v * |source f v| = ‖f.val v‖ := by
  rw [source,abs_div,abs_of_pos (load_pos _),mul_div_cancel₀ _ (load_pos _).ne',Real.norm_eq_abs]

lemma source_bound (f : Velocity) (v : V) : E v ^ 3 * |source f v| ≤ ‖f‖ := by
  have hl : E v ^ 3 ≤ load v := by
    rw [load,le_div_iff₀ (speed_pos _), W, pow_succ (E v) 3]
    exact mul_le_mul_of_nonneg_left (speed_le_E _) (pow_nonneg (E_pos _).le _)
  exact (mul_le_mul_of_nonneg_right hl (abs_nonneg _)).trans
    ((source_eq f v).trans_le (point_le f.val v))

def drift (v : V) := axial v / speed v
lemma drift_bound (v : V) : ‖drift v‖ ≤ 1 := by
  rw [drift, Real.norm_eq_abs, abs_div, abs_of_pos (speed_pos _), div_le_iff₀ (speed_pos _),one_mul]
  exact (abs_axial_le_norm _).trans (norm_le_speed _)

@[fun_prop] lemma drift_cont : Continuous drift :=
  (show Continuous axial by unfold axial; fun_prop).div speed_cont (fun v => (speed_pos v).ne')

def transportLM : Velocity →ₗ[ℝ] Velocity :=
    ({ toFun := fun (f : Velocity) => ⟨⟨fun v => drift v * f.val v,drift_cont.mul f.val.continuous⟩, by
        apply squeeze_zero_norm _ (by simpa using (zero_at_infty f.val).norm :
          Tendsto (fun v => ‖f.val v‖) (cocompact V) (𝓝 0))
        intro v
        exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (drift_bound _))⟩
       map_add' := fun f g => (ZeroAtInftyContinuousMap.ext fun v =>
        mul_add (drift v) (f.val v) (g.val v))
       map_smul' := fun c f => (ZeroAtInftyContinuousMap.ext fun v =>
        mul_left_comm (drift v) c (f.val v)) } : Velocity →ₗ[ℝ] Velocity)

theorem transportLM_bound (f : Velocity) : ‖transportLM f‖ ≤ 1 * ‖f‖ := by
  rw [one_mul]
  apply sup_le (f := (transportLM f).val) (norm_nonneg f)
  intro v
  change ‖drift v * f.val v‖ ≤ ‖f‖
  exact ((norm_mul_le (drift v) (f.val v)).trans (mul_le_of_le_one_left (norm_nonneg _)
    (drift_bound v))).trans (point_le f.val v)

def transport : Velocity →L[ℝ] Velocity :=
  LinearMap.mkContinuous (E := Velocity) (F := Velocity) (σ := RingHom.id ℝ) transportLM 1 transportLM_bound

theorem transport_physical (f : Velocity) (v : V) :
    source (transport f) v = axial v * physical f v := by
  change (axial v / speed v * f.val v) / (W v / speed v) = axial v * (f.val v / W v)
  have := speed_pos v
  have := W_pos v
  field_simp

abbrev KineticDomain := Domain (Y := Velocity) (Z := Velocity) transport
abbrev Decay (Y : Type*) [NormedAddCommGroup Y] := C₀(ℝ,Y)
abbrev KineticPath := Decay Velocity
abbrev Endomorphism (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] := Y →L[ℝ] Y
abbrev VelocityOp := Endomorphism Velocity

end Shock.Fredholm
