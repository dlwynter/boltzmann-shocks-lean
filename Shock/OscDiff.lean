import Shock.Size

/-! Bilinear differences and translations of the phase. -/
noncomputable section
open MeasureTheory Filter Set Topology HardSpheres
open scoped RealInnerProductSpace FourierTransform
namespace Shock

theorem osc_swap {f g : V → ℂ} (hf : Integrable f) (hg : Integrable g) (t) :
    osc f g t = osc g f t := by
  have h (f g : V → ℂ) (hf : Integrable f) (hg : Integrable g) :
      osc f g t = ∫ p : V × V, phasedPair (tensor f g) t p := by
    rw [← tracePair_osc hf hg,tracePair_fourier (show Integrable (tensor f g) volume from hf.mul_prod hg)]
  rw [h f g hf hg,h g f hg hf,Measure.volume_eq_prod, integral_prod _
    (show Integrable (phasedPair (tensor f g) t) (volume.prod volume) from
      phased_int (H := tensor f g) (hf.mul_prod hg) t),integral_prod_symm _
        (show Integrable (phasedPair (tensor g f) t) (volume.prod volume) from
          phased_int (H := tensor g f) (hg.mul_prod hf) t)]
  apply integral_congr_ae
  filter_upwards [] with p
  apply integral_congr_ae
  filter_upwards [] with q
  simp only [phasedPair,tensor,wave,real_inner_comm p q,mul_comm (f p)]

theorem osc_sub_left {f g h : V → ℂ} (hf : Integrable f) (hg : Integrable g) (hh : Integrable h) (t) :
    osc f h t - osc g h t = osc (f-g) h t := by
  unfold osc
  rw [← integral_sub (osc_integrable hf hh t) (osc_integrable hg hh t)]
  simp only [Pi.sub_apply,sub_mul]

theorem centered_size {g : Y} (v : V) :
    MemLp (centered g v) 2 volume ∧ twoNorm (centered g v) ≤ size g ∧
    oneNorm (centered g v) ≤ Real.sqrt velocityMass * size g := by
  have hx (p) : ‖centered g v p‖ ≤ sizeFn g (v+p) := by
    rw [centered,Complex.norm_real,Real.norm_eq_abs]
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (one_le_E _))
  have hh (p) := pow_le_pow_left₀ (norm_nonneg _) (hx p) 2
  have hi := (size_int g).comp_add_left v
  have hj : Integrable (fun p => ‖centered g v p‖^2) := by
    apply hi.mono' (by apply Continuous.aestronglyMeasurable; unfold centered; fun_prop)
    exact Eventually.of_forall fun p => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hh p)
  refine ⟨(memLp_two_iff_integrable_sq_norm (centered_int g v).aestronglyMeasurable).mpr hj,
    Real.sqrt_le_sqrt ((integral_mono hj hi hh).trans_eq
      (integral_add_left_eq_self (fun w => sizeFn g w ^ 2) v)),?_⟩
  have hi' := test_integrable (φ := E) (C := 1) (by unfold E; fun_prop) (fun p => by
    rw [abs_of_pos (E_pos _),one_mul,sq]
    exact le_mul_of_one_le_right (E_pos _).le (one_le_E _)) g
  have h : Integrable (fun p => E p * |phys g p|) := by
    simpa only [abs_mul,abs_of_pos (E_pos _)] using hi'.abs
  refine le_trans (b := ∫ p, E (v+p) * |phys g (v+p)|) ?_
    ((integral_add_left_eq_self (fun w => E w * |phys g w|) v).trans_le (energy_L1 g))
  apply integral_mono (centered_int _ _).norm (h.comp_add_left v)
  intro p
  simp only [centered,Complex.norm_real,Real.norm_eq_abs]
  exact le_mul_of_one_le_left (abs_nonneg _) (one_le_E _)

def mixed (g h : Y) (v w : V) (t : ℝ) := osc (centered g v) (centered h w) t

theorem mixed_swap (g h v w t) : mixed g h v w t = mixed h g w v t :=
  osc_swap (centered_int _ _) (centered_int _ _) _

theorem mixed_sub (g u h v w t) : mixed g h v w t - mixed u h v w t = mixed (g-u) h v w t := by
  unfold mixed
  rw [osc_sub_left (centered_int _ _) (centered_int _ _) (centered_int _ _)]
  have h : centered (g-u) v = centered g v - centered u v := by ext; simp [centered]
  rw [h]

theorem mixed_cut (g h v w) :
    Integrable (mixed g h v w) ∧ (∫ t, ‖mixed g h v w t‖) ≤
      (2*velocityMass+4) * size g * size h := by
  obtain ⟨hf,hf₂,hf₁⟩ := centered_size (g := g) v
  obtain ⟨hg,hg₂,hg₁⟩ := centered_size (g := h) w
  obtain ⟨hi,he⟩ := osc_cut (centered_int _ _) (centered_int _ _) hf hg one_pos
  refine ⟨hi,he.trans ?_⟩
  have h₁ := mul_le_mul hf₁ hg₁ (integral_nonneg (fun _ => norm_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (size_nn _))
  have h₂ := mul_le_mul hf₂ hg₂ (Real.sqrt_nonneg _) (size_nn _)
  rw [Real.sqrt_one]
  linarith only [h₁,h₂,congrArg (fun u => u * size g * size h) (Real.sq_sqrt velocityMass_nonneg)]

theorem mixed_high (g h v w) {t : ℝ} (ht : t ≠ 0) :
    ‖mixed g h v w t‖ ≤ |t| ^ (-(3/2:ℝ)) * (size g * size h) := by
  have hg := centered_size (g := g) v
  have hh := centered_size (g := h) w
  exact (osc_two hg.1 (centered_int _ _) hh.1 ht).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul hg.2.1 hh.2.1 (Real.sqrt_nonneg _) (size_nn _)) (by positivity))

end Shock
