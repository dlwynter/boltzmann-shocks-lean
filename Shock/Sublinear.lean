import Shock.Normal
import Shock.Uniform

/-! The physical gain is a one-dimensional Fourier integral with an
integrable high frequency bound. Only density enters the small coefficient. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
namespace Shock

variable {g : Y} {M : ℝ}

theorem centered_int (g : Y) (v) : Integrable (centered g v) :=
  ((mass_integrable g).comp_add_left v).ofReal

theorem centered_one (hn : ∀ w, 0 ≤ phys g w) (v) :
    oneNorm (centered g v) = density g := by
  simp only [oneNorm,centered,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn _)]
  exact integral_add_left_eq_self _ _

theorem centered_two (hn : ∀ w, 0 ≤ phys g w) (v) :
    MemLp (centered g v) 2 volume ∧ twoNorm (centered g v)^2 ≤ ‖g‖ * density g := by
  have hi := ((centered_int g v).norm).const_mul ‖g‖
  have hb (x) : ‖centered g v x‖^2 ≤ ‖g‖ * ‖centered g v x‖ := by
    rw [sq]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [centered,Complex.norm_real,Real.norm_eq_abs]
    exact (le_mul_of_one_le_left (abs_nonneg _) (one_le_W _)).trans (phys_bound _ _)
  have hj : Integrable (fun x => ‖centered g v x‖^2) := by
    apply hi.mono' (((centered_int g v).aestronglyMeasurable.norm).pow 2)
    filter_upwards [] with x
    rw [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _)]
    exact hb _
  refine ⟨(memLp_two_iff_integrable_sq_norm (centered_int g v).aestronglyMeasurable).mpr hj,?_⟩
  rw [twoNorm,Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)),← centered_one hn v,
    oneNorm,← integral_const_mul]
  exact integral_mono hj hi hb

theorem fourier_gain (hn : ∀ w, 0 ≤ phys g w) (v : V) :
    Integrable (osc (centered g v) (centered g v)) ∧
    (∫ t, osc (centered g v) (centered g v) t) = (↑(Real.pi * GainV (phys g) v) : ℂ) := by
  have hi := centered_int g v
  have hj := (centered_two hn v).1
  exact ⟨(osc_cut hi hi hj hj one_pos).1,(tracePair_inversion hi hi hj hj
    (continuous_trace g v).continuousAt).trans (trace_gain g hn v)⟩

theorem gain_cut (hn : ∀ w, 0 ≤ phys g w) (v : V) {r : ℝ} (hr : 0 < r) :
    Real.pi * GainV (phys g) v ≤
      2*r*density g^2 + 4 / Real.sqrt r * (‖g‖ * density g) := by
  have hi := centered_int g v
  obtain ⟨hj,hB⟩ := centered_two hn v
  have hc := (osc_cut hi hi hj hj hr).2
  rw [centered_one hn v,← sq,← sq] at hc
  have hh := (norm_integral_le_integral_norm _).trans hc
  rw [(fourier_gain hn v).2,Complex.norm_real,Real.norm_eq_abs] at hh
  exact (le_abs_self _).trans (hh.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hB (by positivity))))

theorem NoColdConcentration.small_gain (h : NoColdConcentration M) : SmallGain M := by
  obtain ⟨_,B,_,hb,hh⟩ := h
  intro R ε hr he
  let L := 4 * R^4 * B / ε
  have hl : 0 < L := by unfold L; positivity
  refine ⟨R^4 * (2 * L^2 * B^2),by positivity,?_⟩
  intro m hm F hf x v hv
  have hn := hf.nonneg x
  have hρ := (hh m hm F hf x).2
  have hp : 0 ≤ density (F x) := integral_nonneg hn
  have hG : 0 ≤ GainV (phys (F x)) v := integral_nonneg (gainTerm_nonneg hn v)
  have ha := gain_cut hn v (pow_pos hl 2)
  rw [Real.sqrt_sq hl.le] at ha
  have hs : GainV (phys (F x)) v ≤ 2*L^2*B^2 + 4/L * (‖F‖*B) :=
    ((le_mul_of_one_le_left hG (by linarith [Real.pi_gt_three] : 1 ≤ Real.pi)).trans ha).trans
      (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hρ 2) (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul (F.norm_coe_le_norm x) hρ hp (norm_nonneg _))
          (by positivity)))
  refine (mul_le_mul (pow_le_pow_left₀ (E_pos v).le hv 4) hs hG (by positivity)).trans_eq ?_
  rw [mul_add]
  congr 1
  unfold L
  field_simp

theorem UniformMoments.weight (h : UniformMoments M) (hd : NoColdConcentration M) :
    UniformWeight8 M :=
  h.weight_of_gain hd.small_gain

end Shock
