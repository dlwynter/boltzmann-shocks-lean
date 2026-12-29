import Shock.Coefficients

/-! Realization of N and the normalized damping on the full path space. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open OAI.BoltzmannNonuniqueness
open scoped RealInnerProductSpace ENNReal
namespace Shock


def sliceSource (A : Path) (R : Correction) (x : ℝ) : Y →L[ℝ] Shock.Z :=
  linearSource (A x) + (R x).comp advect

def Represents (A : Path) (R : Correction) (N : Op) :=
  ∀ f x, N f x = normalize (sliceSource A R x (f x))

variable {A : Path} {R : Correction} {N : Op}

theorem Represents.coord (h : Represents A R N) (f x v) :
    evalW (N f) x v = gainCoord (A x) (f x) v - lossCoord (A x) (f x) v +
      (R x (advect (f x))).val v := by
  rw [evalW,h]; rfl

theorem Represents.physical (h : Represents A R N) (f x v) :
    phys (N f x) v = (linearPart (phys (A x)) (phys (f x)) v +
      source (R x (advect (f x))) v) / bracket v := by
  rw [h,normalize_eq]
  change (((linearSource (A x) (f x)).val v + (R x (advect (f x))).val v) *
    bracket v / W v) / bracket v = _
  rw [linearSource_eq,source]
  have := bracket_pos v; have := W_pos v; field_simp

theorem Collective.realize (hr : Collective R) (A : Path) :
    ∃ N : Op, Represents A R N ∧ LocalOperator N := by
  obtain ⟨C,hC,hc⟩ := hr.bound
  let B := ‖linearSource‖*‖A‖ + C*‖advect‖
  have hB : 0 ≤ B := by unfold B; positivity
  have h₁ (x) : ‖sliceSource A R x‖ ≤ B := by
    exact (norm_add_le _ _).trans (add_le_add
      ((linearSource.le_opNorm _).trans (mul_le_mul_of_nonneg_left (A.norm_coe_le_norm x) (norm_nonneg _)))
      (((R x).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_right (hc x) (norm_nonneg _))))
  have h₂ : Continuous (sliceSource A R) :=
    (linearSource.continuous.comp A.continuous).add (hr.cont.clm_comp continuous_const)
  let a (f : Path) (x : ℝ) := normalize (sliceSource A R x (f x))
  have hu (f : Path) (x : ℝ) : ‖a f x‖ ≤ B * ‖f x‖ := by
    rw [show a f x = _ from rfl,normalize.norm_map]
    exact ((sliceSource A R x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (h₁ _) (norm_nonneg _))
  have hb (f x) : ‖a f x‖ ≤ B*‖f‖ :=
    (hu f x).trans (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm x) hB)
  let L : Path →ₗ[ℝ] Path := {
    toFun := fun f => BoundedContinuousFunction.mkOfBound
      ⟨a f,normalize.continuous.comp (h₂.clm_apply f.continuous)⟩ (B*‖f‖+B*‖f‖)
      (fun x y => by rw [dist_eq_norm]; exact (norm_sub_le _ _).trans (add_le_add (hb f x) (hb f y)))
    map_add' := fun f g => by
      ext x
      change a (f+g) x = a f x + a g x
      simp only [a,BoundedContinuousFunction.add_apply,map_add]
    map_smul' := fun t f => by
      ext x
      change a (t • f) x = t • a f x
      simp only [a,BoundedContinuousFunction.smul_apply,map_smul] }
  let N := L.mkContinuous B (fun f => (BoundedContinuousFunction.norm_le (by positivity)).mpr (hb f))
  exact ⟨N,fun _ _ => rfl,local_of_pointwise N hB hu⟩

def rateCoeff (A : Path) (x : ℝ) (v : V) := frequency8 (phys (A x)) v / bracket v

theorem rate_cont (A : Path) : Continuous (Function.uncurry (rateCoeff A)) := by
  have ht : Continuous (fun p : ℝ × V => frequency8 (phys (A p.1)) p.2) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have ha := (A.continuous.comp continuous_fst).tendsto p
    have hu : Tendsto (fun q : ℝ × V => size (A q.1 - A p.1)) (𝓝 p) (𝓝 0) := by
      refine squeeze_zero (fun _ => size_nn _) (fun q => size_bound _) ?_
      simpa using ((ha.sub_const (A p.1)).norm.mul_const (Real.sqrt velocityMass))
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_zero_iff_norm_tendsto_zero.mp
      (freq_tends (continuous_snd.tendsto p) (fun q => A.norm_coe_le_norm q.1) hu))
  exact ht.div (continuous_bracket.comp continuous_snd) (fun p => (bracket_pos _).ne')

theorem damping_exists {c : ℝ} (hc : 0 < c)
    (hf : ∀ x v, c*bracket v ≤ frequency8 (phys (A x)) v) :
    ∃ L, Damping (rateCoeff A) c L := by
  refine ⟨2*velocityMass*‖A‖,rate_cont A,hc,fun x v => ?_⟩
  refine ⟨(le_div_iff₀ (bracket_pos v)).mpr (hf _ _),(div_le_iff₀ (bracket_pos v)).mpr ?_⟩
  have := velocityMass_nonneg; have := bracket_pos v
  exact (le_abs_self _).trans ((freq_abs _ _).trans
    ((mul_le_mul_of_nonneg_left (A.norm_coe_le_norm x) (by positivity)).trans_eq (by ring)))
end Shock

