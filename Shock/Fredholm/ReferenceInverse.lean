import Shock.Fredholm.ReferenceError

/-! A physical starting point with an invertible density border. -/
noncomputable section
open Filter Topology
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

variable (b : Lifting) (hb : ∀ q, moments (b q) = q)

lemma errorSize_limit {k ρ η : ℝ → ℝ}
    (hr : Tendsto ρ weakMach (𝓝 0)) (he : Tendsto η weakMach (𝓝 0))
    (hq : Tendsto (fun t => η t / k t) weakMach (𝓝 0)) :
    Tendsto (fun t => errorSize b (k t) (ρ t) (η t)) weakMach (𝓝 0) := by
  have ht := ((hr.const_mul ‖pathPerp b‖).add
    ((he.mul_const ‖amp b‖).const_mul ‖sourcePath‖)).add (hq.mul_const ‖amp b‖)
  simpa only [mul_zero,zero_mul,zero_add] using! ht

include hb

lemma relative_error :
    Tendsto (fun m => ((m-1)*totalError b m) / slowRate b m) weakMach (𝓝 0) := by
  have h := (totalError_limit b hb).div (rateFactor_limit b hb)
    (mul_pos sonicSpeed_pos sigmaStar_pos).ne'
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with m hm
  have hp : 1 < m := hm
  exact (mul_div_mul_left _ _ (sub_pos.mpr hp).ne').symm

lemma reference_error_limit (H : ℝ) :
    Tendsto (fun m => triConstant b H * errorSize b (slowRate b m) (H * slowRate b m)
      ((m-1)*totalError b m)) weakMach (𝓝 0) := by
  have ht := slowRate_limit b hb
  have hr := ht.const_mul H
  have he := weak_parameter.mul (totalError_limit b hb)
  rw [mul_zero] at hr he
  simpa only [mul_zero] using! (errorSize_limit b (k := slowRate b) hr he (relative_error b hb)).const_mul
    (triConstant b H)

abbrev referenceLine (b : Lifting) (m : ℝ) : GraphMap := kinetic (shockField b (weakReference b m))

theorem reference_inverse :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m in weakMach, 0 < slowRate b m ∧
      ((referenceLine b m).prod phaseOnGraph).IsInvertible ∧
      ∀ h, ‖position h‖ ≤ C * dataSize b (slowRate b m) (referenceLine b m h) (phaseOnGraph h) := by
  obtain ⟨H,hh,hR⟩ := reference_ratio b hb
  refine ⟨2*triConstant b H,mul_pos (by norm_num) (triConstant_pos b hh.le),?_⟩
  filter_upwards [self_mem_nhdsWithin,hR,crossing_positive b hb,(reference_error_limit b hb H).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with m hm hr hk he
  have h₁ := bordered_estimate b hb hk.2 hh.le _ hr le_rfl (discrepancy_reference b hm) he.le
  have h₂ : referenceLine b m = adjusted b (variation (weakReference b m)) := kinetic_variation b _
  rw [h₂]
  exact ⟨hk.2,h₁⟩

private def removePhase := index_one_of_border (X := KineticDomain) (Z := KineticPath)

theorem reference_index :
    ∀ᶠ m in weakMach, 0 < slowRate b m ∧ (referenceLine b m).index = 1 ∧
      ((boundedOperator (shockField b (weakReference b m))).prod phase).IsInvertible := by
  obtain ⟨_,_,hi⟩ := reference_inverse b hb
  filter_upwards [hi] with m hm
  exact ⟨hm.1,(removePhase (referenceLine b m) phaseOnGraph hm.2.1.bijective).2,
    graph_to_bounded_inverse _ hm.2.1⟩

end Shock.Fredholm
