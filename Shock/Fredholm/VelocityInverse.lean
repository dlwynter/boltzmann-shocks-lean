import Shock.Fredholm.LocalKinetic

/-! Velocity-level invertibility of the high-output comparison and the localized remainder. -/
noncomputable section
open HardSpheres Filter Topology Set
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

lemma velocity_neumann {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (A : X →L[ℝ] X) {M q : ℝ} (hq : 0 ≤ q) (hm : q < M)
    (h : ∀ f, ‖M • f - A f‖ ≤ q * ‖f‖) : A.IsInvertible := by
  rcases subsingleton_or_nontrivial X with hx|hx
  · exact clm_invertible A (fun _ _ _ => Subsingleton.elim _ _) (fun _ => ⟨0,Subsingleton.elim _ _⟩)
  have hl : ‖M • (1 : X →L[ℝ] X) - A‖ ≤ q := ContinuousLinearMap.opNorm_le_bound _ hq h
  have he := spectrum.mem_resolventSet_of_norm_lt (k := M)
    (hl.trans_lt (by rwa [Real.norm_eq_abs,abs_of_pos (hq.trans_lt hm)]))
  rw [spectrum.mem_resolventSet_iff,Algebra.algebraMap_eq_smul_one,sub_sub_cancel,
    ContinuousLinearMap.isUnit_iff_bijective] at he
  exact clm_invertible _ he.1 he.2

def truncatedLoss (R : ℝ) (f : Velocity) : VelocityOp := highField R 0 (fixed f) 0

lemma truncatedLoss_error (f h : Velocity) (R : ℝ) (v : V) :
    frequency8 (physical f) v / speed v * coord v h - coord v (truncatedLoss R f h) =
      (highCut R).φ v * (load v * linearPart (physical f) (physical h) v) := by
  have he : coord v (truncatedLoss R f h) =
      frequency8 (physical f) v / speed v * coord v h +
        (highCut R).φ v * coord v (lowPart 0 f h) := rfl
  rw [he,low_formula]
  have hz : (restoreFlux 0 h).val v = 0 := rfl
  rw [hz]
  ring

theorem truncatedLoss_inverse {f : Velocity} (hf : Active f) :
    ∃ R > 0, (truncatedLoss R f).IsInvertible := by
  have hk : IsCompact ({f} : Set Velocity) := isCompact_singleton
  have ha : ∀ g ∈ ({f} : Set Velocity), Active g := by simpa using hf
  obtain ⟨R,hr,hR⟩ := uniform_high_contraction hk ha
  obtain ⟨c,hc,h₁⟩ := frequency_floor hk ha
  obtain ⟨M,h₂⟩ := compact_frequency_cap hk
  let ν := fun v => frequency8 (physical f) v / speed v
  have hl (v : V) : c ≤ ν v := (le_div_iff₀ (speed_pos v)).mpr (h₁ f (mem_singleton f) v)
  have hu (v : V) : ν v ≤ M := (div_le_iff₀ (speed_pos v)).mpr (h₂ f (mem_singleton f) v)
  have hq : 0 ≤ M-c/64 := by linarith [(hl 0).trans (hu 0)]
  refine ⟨R,hr,velocity_neumann (X := Velocity) _ hq (by linarith) (M := M) ?_⟩
  intro g
  apply coord_norm_le (mul_nonneg hq (norm_nonneg g))
  intro v
  change |M * coord v g - coord v (truncatedLoss R f g)| ≤ _
  apply damping_estimate hc (hl v) (hu v) (coord_le g v)
  unfold ν
  rw [truncatedLoss_error,abs_mul]
  by_cases ht : R ≤ E v
  · apply (mul_le_of_le_one_left (abs_nonneg _) ((highCut R).bound v)).trans
    rw [abs_mul,abs_of_pos (load_pos _),load,div_mul_eq_mul_div,← mul_div_assoc,div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ((hR v ht f (mem_singleton f) g).trans ?_) (speed_pos v).le
    have hn := (hc.trans_le (hl v))
    have hv := (div_pos_iff_of_pos_right (speed_pos v)).mp hn
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hv.le) (norm_nonneg g)
  have hz := highCut_zero R v (lt_of_not_ge ht)
  have hn := hc.trans_le (hl v)
  rw [hz,abs_zero,zero_mul]
  exact mul_nonneg (mul_nonneg (by norm_num) hn.le) (norm_nonneg g)

end Shock.Fredholm
