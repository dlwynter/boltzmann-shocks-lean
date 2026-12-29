import Shock.Fredholm.Invariants
import Shock.Fredholm.Incoming

/-! Grazing positivity and relative openness among signed zeros. -/
noncomputable section
open HardSpheres MeasureTheory Set
open OAI.BoltzmannNonuniqueness (scatterLeft scatterRight normalComponent collisionKernel sphereArea)
open scoped RealInnerProductSpace
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

lemma grazing_pair (v : V) (hv : axial v = 0) :
    ∃ p : V × S, 0 < rate v p ∧ axial (scatterLeft v p.1 p.2) ≠ 0 ∧
      axial (scatterRight v p.1 p.2) ≠ 0 := by
  have h₀ : axial (axis8 0) = 0 := by simp [axial,axis8,Fin.last]
  have h₁ : axial (-normal) = -1 := by rw [← inner_normal,inner_neg_right,inner_normal,axial_normal]
  have ne : -normal ≠ axis8 0 := by
    intro h
    rw [h,h₀] at h₁
    norm_num at h₁
  obtain ⟨n,hn,hl,hr⟩ := redistribute (v+normal) (-normal) (axis8 0)
    (by rw [norm_neg,norm_normal,axis8_norm]) ne
  rw [add_neg_cancel_right] at hn hl hr
  refine ⟨(v+normal- -normal,n),?_,?_,?_⟩
  · exact div_pos (abs_pos.mpr hn) (by positivity)
  · dsimp only
    rw [hl,← inner_normal,inner_add_right,inner_add_right,inner_normal,inner_normal,inner_normal,
      hv,axial_normal,h₀]
    norm_num
  dsimp only
  rw [hr,← inner_normal,inner_sub_right,inner_add_right,inner_normal,inner_normal,inner_normal,
    hv,axial_normal,h₀]
  norm_num

local instance : sphereArea.IsOpenPosMeasure := by unfold sphereArea; infer_instance
local instance : pairVol.IsOpenPosMeasure := by unfold pairVol; exact Measure.prod.instIsOpenPosMeasure

lemma grazing_gain {f : Velocity} (hf : Nonnegative f)
    (hp : ∀ w, axial w ≠ 0 → 0 < physical f w) {v : V} (hv : axial v = 0) :
    0 < GainV (physical f) v := by
  obtain ⟨p,hr,hl,hs⟩ := grazing_pair v hv
  have h : 0 < gainTerm (physical f) v p := mul_pos (mul_pos hr (hp _ hl)) (hp _ hs)
  have hc : Continuous (gainTerm (physical f) v) := by
    unfold gainTerm rate collisionKernel scatterLeft scatterRight normalComponent
    fun_prop
  exact integral_pos_of_integrable_nonneg_nonzero hc
    (integrable_gainTerm (norm_nonneg f) (physical_cont f).measurable (positive_bound hf) v)
    (gainTerm_nonneg hf v) h.ne'

theorem shock.positive {m : ℝ} {F : BVelocity} (h : shock m F) (x : ℝ) :
    StrictlyPositive (F x) := by
  intro v
  by_cases hv : axial v = 0
  · have hd := clm_derivative (Y := Velocity) (Z := ℝ) (coord v) (h.1.2.2.1 x)
    change HasDerivAt (fun t => drift v * coord v (F t)) (coord v (collision (F x))) x at hd
    simp only [drift,hv,zero_div,zero_mul] at hd
    have hz := hd.unique (hasDerivAt_const x (0:ℝ))
    rw [coord_source,source_collision,velocityQ] at hz
    have hg := grazing_gain (h.2 x) (fun w hw => h.incoming x hw) hv
    refine lt_of_le_of_ne (h.2 x v) ?_
    intro he
    rw [← he,zero_mul,sub_zero] at hz
    exact (mul_pos (load_pos v) hg).ne hz.symm
  exact h.incoming x hv

theorem shock.isolated {m : ℝ} {F : BVelocity} (h : shock m F) :
    ∃ δ > 0, ∀ {n : ℝ} {G : BVelocity}, signedShock n G → ‖G-F‖ ≤ δ → shock n G := by
  obtain ⟨K,hk,hp,hf⟩ := ends_envelope (X := Velocity) F StrictlyPositive h.1.1 h.1.2.1
    (upstream m).strictlyPositive (rightGas m).strictlyPositive h.positive
  obtain ⟨δ,hd,hh⟩ := positivity_radius hk ⟨_,hf 0⟩ hp
  exact ⟨δ,hd,fun {_} {G} hs he => ⟨hs,hh hs (fun x =>
    ⟨F x,hf x,((G-F).norm_coe_le_norm x).trans he⟩)⟩⟩

end Shock.Fredholm
