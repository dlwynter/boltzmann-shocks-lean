import Shock.ShellTrace
import HardSpheres.Reflection

/-! Identify the zero slice with the actual hard-sphere gain. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open OAI.BoltzmannNonuniqueness
open OAI.BoltzmannNonuniqueness.ReferenceGeometry (child)
open scoped ENNReal
namespace Shock

theorem inputs_zero (v w : V) (n : S) :
    inputs v ((w,n),0) = (child v (v+w) n,v+(v+w)-child v (v+w) n) ∧
      jac ((w,n),0) = ‖v-(v+w)‖/4 := by
  have h : radius w 0 = ‖w‖/2 := by
    rw [radius,zero_add,Real.sqrt_sq (norm_nonneg _),half,norm_smul,Real.norm_of_nonneg (by norm_num)]
    ring
  simp only [jac,inputs,shellPair,pair,h,child,half,show v-(v+w) = -w by abel,norm_neg]
  exact ⟨Prod.ext (by dsimp; module) (by dsimp; module),by ring⟩

theorem angular_gain (g : Y) (hn : ∀ v, 0 ≤ phys g v) (v w : V) :
    Real.pi * (∫ n : S, gainTerm (phys g) v (v+w,n) ∂sphereArea) =
      ∫ n : S, amplitudePair g v ((w,n),0) ∂sphereArea := by
  let P (p : V × V) := phys g p.1 * phys g p.2
  let L (n : S) := P (child v (v+w) n,v+(v+w)-child v (v+w) n)
  have hp : Continuous P := by unfold P; fun_prop
  have hL : Continuous L := by unfold L child; fun_prop
  have hi : Integrable L sphereArea :=
    hL.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hu (x) : |phys g x| ≤ ‖g‖ :=
    (le_mul_of_one_le_left (abs_nonneg _) (one_le_W _)).trans (phys_bound _ _)
  have hb (p : V × V) : |P p| ≤ ‖g‖*‖g‖ := by
    unfold P
    rw [abs_mul]
    exact mul_le_mul (hu _) (hu _) (abs_nonneg _) (norm_nonneg _)
  have hnn (p : V × V) : 0 ≤ P p := mul_nonneg (hn _) (hn _)
  have hh := angular_id8 hp.measurable hb hnn (v,v+w)
  change ENNReal.ofReal (angularCost8 P (v,v+w)) =
    ENNReal.ofReal ‖v-(v+w)‖ * (2:ℝ≥0∞)⁻¹ * ∫⁻ n, ENNReal.ofReal (L n) ∂sphereArea at hh
  have hl (n) : 0 ≤ L n := hnn _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hl)] at hh
  have hc := congrArg ENNReal.toReal hh
  have ha : 0 ≤ angularCost8 P (v,v+w) := integral_nonneg fun n =>
    mul_nonneg (collisionKernel_nonneg _ _ _) (hnn _)
  rw [ENNReal.toReal_ofReal ha, ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (norm_nonneg _),ENNReal.toReal_inv,ENNReal.toReal_ofReal (integral_nonneg hl)] at hc
  norm_num at hc
  have hr (n : S) : amplitudePair g v ((w,n),0) = ‖v-(v+w)‖/4 * L n := by
    rw [amplitudePair,(inputs_zero v w n).1,(inputs_zero v w n).2,mul_assoc]
  have he (n : S) : gainTerm (phys g) v (v+w,n) =
      (collisionKernel v (v+w) n * P (scatterPair n (v,v+w))) / (2*Real.pi) := by
    unfold gainTerm rate P scatterPair
    dsimp
    ring
  simp_rw [he,hr]
  rw [integral_div,integral_const_mul]
  change Real.pi * (angularCost8 P (v,v+w) / (2*Real.pi)) = _
  rw [hc,show v-(v+w) = -w by abel,norm_neg]
  field_simp
  ring

theorem trace_gain (g : Y) (hn : ∀ v, 0 ≤ phys g v) (v : V) :
    tracePair (tensor (centered g v) (centered g v)) 0 = (↑(Real.pi * GainV (phys g) v) : ℂ) := by
  have hi := amplitudePair_int g v 0
  have hj := gain_integrable g v
  unfold tracePair GainV
  simp_rw [pull_center]
  rw [integral_complex_ofReal,directions,integral_prod _ hi,pairVol,integral_prod _ hj,
    ← integral_add_left_eq_self (fun w => ∫ n : S, gainTerm (phys g) v (w,n) ∂sphereArea) v,
    ← integral_const_mul]
  exact congrArg Complex.ofReal (integral_congr_ae (Eventually.of_forall fun w =>
    (angular_gain g hn v w).symm))

end Shock
