import Shock.Fatou

/-! Gaussian regularization in the velocity space. No positive lower
bound on the original distribution is used. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
namespace Shock

def seed : Y := gaussian 1 0 1 one_pos
def reg (e : ℝ) (g : Y) := g + e • seed
def lifted (e : ℝ) (F : Path) := F + BoundedContinuousFunction.const ℝ (e • seed)

theorem phys_seed (v) : phys seed v = Real.exp (-‖v‖^2) := by
  have ha : axis 0 = 0 := by simp [axis]
  rw [seed,phys_gaussian,ha]
  simp

theorem phys_reg (e g v) : phys (reg e g) v = phys g v + e * phys seed v := by
  change (g.val v + e * seed.val v) / W v = _
  unfold phys
  ring

theorem lifted_apply (e F x) : lifted e F x = reg e (F x) := rfl

theorem reg_tends (g) : Tendsto (fun e => reg e g) (𝓝 0) (𝓝 g) := by
  simpa [reg] using (show Continuous (fun e : ℝ => g + e • seed) by fun_prop).tendsto 0

theorem Q_reg (e g v) :
    velocityQ (phys (reg e g)) v = velocityQ (phys g) v +
      e * (velocityQ (phys (reg 1 g)) v - velocityQ (phys g) v) := by
  have he (t) := velocityQ_expansion (norm_nonneg g) (norm_nonneg seed) (phys_continuous g).measurable
    (phys_continuous seed).measurable (phys_bound g) (phys_bound seed) t v
  have hu (t) : phys (reg t g) = fun w => phys g w + t * phys seed w := funext (phys_reg _ _)
  have hz : velocityQ (phys seed) v = 0 := by
    have hw : phys seed = maxwell8 1 1 (axis 0) := funext (phys_gaussian 1 0 1 one_pos)
    rw [hw,maxwell8_velocityQ zero_le_one one_pos]
  rw [hu,hu,he,he,hz]
  ring

def logBound (F : Path) (e : ℝ) := ‖F‖ + e * ‖seed‖ + |Real.log e| + 1
def logReg (e : ℝ) (F : Path) (x : ℝ) (v : V) := Real.log (phys (reg e (F x)) v)

variable {e : ℝ} {F : Path}

theorem logBound_nn (F : Path) (he : 0 < e) : 0 ≤ logBound F e := by
  unfold logBound; positivity

theorem reg_floor (_he : 0 < e) (hf : Nonnegative F) (x v) :
    e * Real.exp (-‖v‖^2) ≤ phys (reg e (F x)) v := by
  rw [phys_reg,phys_seed]
  exact le_add_of_nonneg_left (hf x v)

theorem reg_pos (he : 0 < e) (hf : Nonnegative F) (x) : Positive (reg e (F x)) :=
  fun v => (mul_pos he (Real.exp_pos _)).trans_le (reg_floor he hf x v)

theorem logReg_cubic (he : 0 < e) (hf : Nonnegative F) (x) :
    Cubic (logReg e F x) (logBound F e) := by
  have hp := reg_pos he hf x
  refine ⟨(phys_continuous _).measurable.log,logBound_nn F he,?_⟩
  intro v
  have hu : phys (reg e (F x)) v ≤ ‖F‖ + e * ‖seed‖ := by
    have hr := norm_add_le (F x) (e • seed)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos he] at hr
    exact (le_mul_of_one_le_left (hp v).le (one_le_W v)).trans
      ((weighted_phys _ _).trans_le ((le_abs_self _).trans ((coord_le _ _).trans
        (hr.trans (add_le_add_left (F.norm_coe_le_norm x) _)))))
  have hl := Real.log_le_log (mul_pos he (Real.exp_pos _)) (reg_floor he hf x v)
  rw [Real.log_mul he.ne' (Real.exp_pos _).ne',Real.log_exp] at hl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (E_pos v).le (one_le_bracket v)) (logBound_nn F he))
  have hb := le_mul_of_one_le_right (logBound_nn F he) (one_le_E v)
  have hh := mul_le_mul_of_nonneg_right
    (show 1 + |Real.log e| ≤ logBound F e by unfold logBound; nlinarith [norm_nonneg F,norm_nonneg seed])
    (E_pos v).le
  unfold logReg
  apply abs_le.mpr
  constructor
  · have ht := le_mul_of_one_le_right (abs_nonneg (Real.log e)) (one_le_E v)
    unfold E at *
    linarith only [hh,hl,ht,neg_le_abs (Real.log e)]
  unfold logBound at *
  linarith only [Real.log_le_sub_one_of_pos (hp v),hu,hb,abs_nonneg (Real.log e)]

theorem continuous_logReg (he : 0 < e) (hf : Nonnegative F) :
    Continuous (fun p : ℝ × V => logReg e F p.1 p.2) :=
  (fields (lifted e F)).continuous.log fun _ => (reg_pos he hf _ _).ne'

def logTest (e : ℝ) (F G : Path) (p : ℝ × V) :=
  logReg e F p.1 p.2 * velocityQ (phys (G p.1)) p.2

theorem logTest_on (he : 0 < e) (hf : Nonnegative F) (G : Path) (a b : ℝ) :
    Integrable (logTest e F G) ((volume.restrict (Icc a b)).prod volume) := by
  apply (((integrable_inv_E_pow 2 le_rfl).const_mul (2*logBound F e*qBound ‖G‖)).comp_snd
    (volume.restrict (Icc a b))).mono'
    ((continuous_logReg he hf).measurable.mul (measurable_path_Q G)).aestronglyMeasurable
  exact Eventually.of_forall fun p => (logReg_cubic he hf p.1).Q_majorant G p.1 p.2

end Shock
