import Shock.Maximum
import Shock.Split

noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
namespace Shock

variable {M m : ℝ} {F : Path}

theorem UniformMoments.floor (h : UniformMoments M) :
    ∃ c : ℝ, 0 < c ∧ ∀ m ∈ Icc 1 M, ∀ F, Profile m F →
      ∀ g ∈ slices m F, ∀ v, c * bracket v ≤ frequency8 (phys g) v := by
  obtain ⟨B,hB,hb⟩ := h
  refine ⟨min (1/4) (1 / (2 * (8*B+4)^2 * (1+(8*B+4)))),by positivity,?_⟩
  intro m hm F hf g hg v
  apply neg_le_neg_iff.mp
  refine hf.toSigned.extend_le hg (continuous_frequency v).neg (fun x => neg_le_neg ?_)
  exact (hf.toSigned.fluxes x).frequency_lower (hf.nonneg x) hB
    (hb m hm F hf x).1 (hb m hm F hf x).2 v

theorem Profile.norm_le (hf : Profile m F) {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ x v, W v * phys (F x) v ≤ D) : ‖F‖ ≤ D := by
  refine (BoundedContinuousFunction.norm_le hd).mpr fun x => ?_
  change ‖(F x).val.toBCF‖ ≤ D
  apply (BoundedContinuousFunction.norm_le hd).mpr
  intro v
  change ‖(F x).val v‖ ≤ D
  rw [Real.norm_eq_abs,← weighted_abs,abs_of_nonneg (hf.nonneg x v)]
  exact h x v

theorem Profile.bound (hf : Profile m F) (x v) : W v * phys (F x) v ≤ ‖F‖ := by
  have h := (phys_bound (F x) v).trans (F.norm_coe_le_norm x)
  rwa [abs_of_nonneg (hf.nonneg x v)] at h

/-- Only the two upper moments enter the high-output step. In particular
no common density bound or velocity norm is needed in its radius. -/
theorem UniformMoments.high_step (h : UniformMoments M) :
    ∃ R : ℝ, 0 < R ∧ ∀ m ∈ Icc 1 M, ∀ F, Profile m F →
      ∀ T D : ℝ, 0 ≤ D → (∀ x w, T ≤ E w → W w * phys (F x) w ≤ D) →
      ∀ x v, R ≤ E v → 65536*T ≤ E v → W v * phys (F x) v ≤ 31/32 * D := by
  obtain ⟨c,hc,hc'⟩ := h.floor
  obtain ⟨B,hB,hb⟩ := h
  let L := 1+gainFluxConstant
  have hl : 0 < L := by unfold L; linarith [gainFluxConstant_pos]
  let r := 1 + 64*L*B/c
  have hr : 1 ≤ r := le_add_of_nonneg_right (by positivity)
  have hr' := zero_lt_one.trans_le hr
  have hcost : L * (2 / r) * B ≤ c/32 := by
    field_simp
    unfold r
    field_simp
    linarith
  refine ⟨65536*(1+r^2),by positivity,?_⟩
  intro m hm F hf T D hd ht x v hv hT
  obtain ⟨g,hg,hq,hmax⟩ := hf.toSigned.exists_max v
  have hn (w) := (hf.positive_ends _ hg w).le
  have hw (w) : 0 ≤ phys g w ∧ W w * phys g w ≤ ‖g‖ :=
    ⟨hn w,by simpa only [abs_of_nonneg (hn w)] using phys_bound g w⟩
  have htail (w) (hw : w ∉ lowSet v) : W w * phys g w ≤ D := by
    change ¬ E w ≤ (1/256:ℝ)^2 * E v at hw
    exact hf.toSigned.extend_le hg (continuous_const.mul (phys_continuous_left w))
      (fun y => ht y w (by linarith))
  have hs := split_gain (phys_continuous g).measurable hw v hd htail
  have hν := hc' m hm F hf g hg v
  have hp := zero_lt_one.trans_le (one_le_bracket v)
  have h₄ : moment 4 g ≤ B := hf.toSigned.extend_le hg (continuous_moment 4 le_rfl)
    (fun y => (hb m hm F hf y).2)
  have hh : L * frequency8 (farInput v (phys g)) v ≤ frequency8 (phys g) v / 32 := by
    have hhi := (high_frequency_fourth hr hn v hv).trans
      (mul_le_mul_of_nonneg_left h₄ (by positivity))
    linarith only [mul_le_mul_of_nonneg_left hhi hl.le,hν,mul_le_mul_of_nonneg_right hcost hp.le]
  refine (mul_le_mul_of_nonneg_left (hmax x) (W_pos v).le).trans ?_
  apply le_of_mul_le_mul_right _ ((mul_pos hc hp).trans_le hν)
  rw [mul_assoc,← sub_eq_zero.mp hq]
  unfold L at hh
  linarith only [hs,mul_le_mul_of_nonneg_left hh hd]

end Shock
