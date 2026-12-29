import HardSpheres.LinearGain

/-! Comparison with the equilibrium collision frequency, uniformly in v. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace HardSpheres

def maxwell8 (A b : ℝ) (u : V) (v : V) := A * Real.exp (-b * ‖v-u‖^2)

theorem maxwell8_bound {A b : ℝ} (hA : 0 ≤ A) (hb : 0 < b) (u : V) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w, 0 ≤ maxwell8 A b u w ∧ W w * maxwell8 A b u w ≤ B := by
  obtain ⟨B,hB,hg⟩ := equilibrium8_polynomial hA hb u 4
  exact ⟨B,hB,fun w => hg (0,w)⟩

theorem maxwell8_continuous (A b : ℝ) (u : V) : Continuous (maxwell8 A b u) := by
  unfold maxwell8
  fun_prop

theorem maxwell8_pos {A : ℝ} (hA : 0 < A) (b : ℝ) (u w : V) : 0 < maxwell8 A b u w :=
  mul_pos hA (Real.exp_pos _)

theorem norm_pair_avg (v w : V) : ‖v‖ + ‖w‖ ≤ ‖v-w‖ + ‖v- -w‖ := by
  have h₁ := norm_add_le (v-w) (v+w)
  have h₂ := norm_sub_le (v+w) (v-w)
  rw [show v-w+(v+w) = (2:ℝ) • v by module,norm_smul,Real.norm_eq_abs] at h₁
  rw [show v+w-(v-w) = (2:ℝ) • w by module,norm_smul,Real.norm_eq_abs] at h₂
  rw [sub_neg_eq_add]
  norm_num at h₁ h₂
  linarith

theorem positive_frequency_lower {B : ℝ} {g : V → ℝ} (hm : Continuous g)
    (hg : ∀ w, 0 < g w ∧ W w * g w ≤ B) :
    ∃ c : ℝ, 0 < c ∧ ∀ v, c * (1+‖v‖) ≤ frequency8 g v := by
  let h := fun w : V => min 1 ‖w‖ * min (g w) (g (-w))
  have hc : Continuous h := by unfold h; fun_prop
  have hn (w : V) : 0 ≤ h w :=
    mul_nonneg (le_min zero_le_one (norm_nonneg _)) (le_min (hg _).1.le (hg _).1.le)
  have hp (w : V) := And.intro (hg w).1.le (hg w).2
  have hi : Integrable h := by
    apply (integrable_velocity_envelope hm.measurable hp).mono' hc.aestronglyMeasurable
    filter_upwards [] with w
    rw [Real.norm_of_nonneg (hn _)]
    exact (mul_le_of_le_one_left (le_min (hg _).1.le (hg _).1.le)
      (min_le_left _ _)).trans (min_le_left _ _)
  obtain ⟨w,hw⟩ := exists_ne (0 : V)
  have hz : 0 < h w :=
    mul_pos (lt_min zero_lt_one (norm_pos_iff.mpr hw)) (lt_min (hg _).1 (hg _).1)
  have ha := integral_pos_of_integrable_nonneg_nonzero hc hi hn hz.ne'
  refine ⟨(∫ w, h w)/2,half_pos ha,?_⟩
  intro v
  have hj := integrable_frequency8 hm.measurable hp v
  have hs (p : V) : (1+‖v‖) * h p ≤ ‖v-p‖ * g p + ‖v- -p‖ * g (-p) := by
    unfold h
    rw [← mul_assoc]
    have hl : (1+‖v‖) * min 1 ‖p‖ ≤ ‖v-p‖ + ‖v- -p‖ := by
      linarith only [norm_pair_avg v p,min_le_right (1:ℝ) ‖p‖,
        mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) ‖p‖) (norm_nonneg v)]
    refine (mul_le_mul_of_nonneg_right hl (le_min (hp _).1 (hp _).1)).trans ?_
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (norm_nonneg _))
  have ht := integral_mono (hi.const_mul (1+‖v‖)) (hj.add hj.comp_neg) hs
  rw [integral_const_mul,integral_add' hj hj.comp_neg,
    integral_neg_eq_self (fun w => ‖v-w‖ * g w) volume] at ht
  unfold frequency8
  linarith

theorem maxwell8_frequency_lower {A b : ℝ} (hA : 0 < A) (hb : 0 < b) (u : V) :
    ∃ c : ℝ, 0 < c ∧ ∀ v, c * (1+‖v‖) ≤ frequency8 (maxwell8 A b u) v := by
  obtain ⟨_,_,hg⟩ := maxwell8_bound hA.le hb u
  exact positive_frequency_lower (maxwell8_continuous _ _ _) (fun w =>
    ⟨maxwell8_pos hA b u w,(hg w).2⟩)

theorem frequency_comparison {A b : ℝ} (hA : 0 < A) (hb : 0 < b) (u : V) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g : V → ℝ} {M D : ℝ},
      Measurable g → (∀ w, 0 ≤ g w ∧ W w * g w ≤ M) →
      0 ≤ D → (∀ w, E w^3 * g w ≤ D) → ∀ v,
      frequency8 g v ≤ C * D * frequency8 (maxwell8 A b u) v := by
  obtain ⟨c,hc,hl⟩ := maxwell8_frequency_lower hA hb u
  have hv := velocityMass_nonneg
  let C := (velocityMass + 1) / c
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro g M D hm hg hD hd v
  refine (frequency_sixth (integrable_frequency8 hm hg) (fun w => (hg w).1) hd v).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hl v) (mul_nonneg hC.le hD))
  have he : C*c = velocityMass+1 := div_mul_cancel₀ _ hc.ne'
  have h₁ := congrArg (fun y => y * (1+‖v‖) * D) he
  linarith only [h₁,mul_nonneg (by positivity : 0 ≤ 1+‖v‖) hD]

theorem maxwell8_tail {A b η : ℝ} (hA : 0 ≤ A) (hb : 0 < b) (u : V) (hη : 0 < η) :
    ∃ R : ℝ, 0 < R ∧ ∀ w, R ≤ E w → W w * maxwell8 A b u w ≤ η := by
  obtain ⟨M,hM,hm⟩ := equilibrium8_polynomial hA hb u 5
  refine ⟨(M+1)/η,by positivity,?_⟩
  intro w hw
  have hx : E w^5 * maxwell8 A b u w ≤ M := (hm (0,w)).2
  rw [div_le_iff₀ hη] at hw
  apply le_of_mul_le_mul_left _ (E_pos w)
  unfold W
  linarith only [hx,hw]

end HardSpheres
