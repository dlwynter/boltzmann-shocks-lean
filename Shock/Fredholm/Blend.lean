import Shock.Fredholm.Crossing
import Shock.Fredholm.Logistic
import Shock.Fredholm.PhysicalCriterion

/-! Physical connecting paths at arbitrary positive width. -/
noncomputable section
open Filter Topology Set
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

def transition (k : ℝ) : BPath ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup _ (step_cont k) 1 fun x =>
    (Real.norm_of_nonneg (step_pos k x).le).le.trans (step_lt k x).le

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def constantL : X →L[ℝ] BPath X :=
  LinearMap.mkContinuous
    { toFun := BoundedContinuousFunction.const ℝ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 fun f => by
        rw [one_mul]
        exact BoundedContinuousFunction.norm_const_le _

def blend (k : ℝ) (u v : X) : BPath X :=
  (1 - transition k) • (constantL u) + transition k • (constantL v)

theorem blend_apply (k : ℝ) (u v : X) (x : ℝ) :
    blend k u v x = (1-step k x) • u + step k x • v := rfl

lemma blend_cont {ι : Type*} [TopologicalSpace ι] (k : ℝ) {u v : ι → X}
    (hu : Continuous u) (hv : Continuous v) : Continuous fun i => blend k (u i) (v i) := by
  unfold blend
  have hu' := constantL.continuous.comp hu
  have hv' := constantL.continuous.comp hv
  exact ((continuous_const (y := 1-transition k)).smul hu').add
    ((continuous_const (y := transition k)).smul hv')

lemma blend_ends {k : ℝ} (hk : 0 < k) (u v : X) :
    Tendsto (blend k u v) atBot (𝓝 u) ∧ Tendsto (blend k u v) atTop (𝓝 v) := by
  have ht {l : Filter ℝ} {a : ℝ} (h : Tendsto (step k) l (𝓝 a)) :
      Tendsto (blend k u v) l (𝓝 ((1-a) • u + a • v)) :=
    ((h.const_sub 1).smul tendsto_const_nhds).add (h.smul tendsto_const_nhds)
  exact ⟨by simpa using ht (step_left hk),by simpa using ht (step_right hk)⟩

lemma blend_diff (k : ℝ) (u v z : X) (x : ℝ) :
    blend k u v x - z = (1-step k x) • (u-z) + step k x • (v-z) := by
  rw [blend_apply]
  module

lemma blend_affine (k : ℝ) (u v : X) (x : ℝ) :
    blend k u v x = u + step k x • (v-u) := by
  rw [blend_apply]
  module
end

def reference (k m : ℝ) := blend k (upstream m).M (rightGas m).M

lemma reference_cont (k : ℝ) : Continuous (reference k) :=
  blend_cont (X := Velocity) k left_cont right_cont

lemma positive_mix {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) {u v : Velocity}
    (hu : Nonnegative u ∧ 0 < density u) (hv : Nonnegative v ∧ 0 < density v) :
    Nonnegative ((1-a) • u + a • v) ∧ 0 < density ((1-a) • u + a • v) := by
  constructor
  · intro t
    rw [physical_add,physical_smul,physical_smul]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ha.2) (hu.1 t)) (mul_nonneg ha.1 (hv.1 t))
  · rw [map_add density,map_smul density,map_smul density,smul_eq_mul,smul_eq_mul]
    rcases ha.1.eq_or_lt with h|h
    · rw [← h,sub_zero,one_mul,zero_mul,add_zero]
      exact hu.2
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ha.2) hu.2.le) (mul_pos h hv.2)

lemma gas_admissible (m : Gas) : Nonnegative m.M ∧ 0 < density m.M :=
  ⟨m.active.1,m.physical_density.symm ▸ m.mass_pos⟩

theorem reference_admissible {k : ℝ} (hk : 0 < k) (m : ℝ) :
    Admissible (reference k m) (upstream m).M (rightGas m).M :=
  ⟨(blend_ends (X := Velocity) hk _ _).1,(blend_ends (X := Velocity) hk _ _).2,
    fun x => positive_mix ⟨(step_pos k x).le,(step_lt k x).le⟩
      (gas_admissible (upstream m)) (gas_admissible (rightGas m))⟩

lemma reference_apply (k m x : ℝ) :
    reference k m x = (upstream m).M + step k x • chord m :=
  blend_affine (X := Velocity) _ _ _ _

theorem reference_flux (k : ℝ) {m : ℝ} (hm : 1 < m) (x : ℝ) :
    flux (reference k m x) = flux (upstream m).M := by
  rw [reference_apply,map_add flux,map_smul flux,chord_flux hm,smul_zero,add_zero]

theorem reference_phase (k m : ℝ) :
    density (reference k m 0) = (density (upstream m).M + density (rightGas m).M)/2 := by
  rw [reference,blend_apply,step_zero,map_add density,map_smul density,map_smul density,
    smul_eq_mul,smul_eq_mul]
  ring

end Shock.Fredholm
