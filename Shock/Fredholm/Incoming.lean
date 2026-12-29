import Shock.Fredholm.Positivity

/-! Strict positivity along non-grazing characteristics. -/
noncomputable section
open HardSpheres (V W W_pos E axial velocityMass velocityMass_nonneg
  frequency8 velocityQ gainTerm_nonneg)
open Filter Topology Real MeasureTheory
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

lemma incoming_positive {u q : ℝ → ℝ} {d M : ℝ} (hd : d ≠ 0)
    (he : ∀ t, HasDerivAt (fun y => d * u y) (q t) t)
    (hq : ∀ t, 0 ≤ M * u t + q t)
    (hl : ∀ᶠ t in atBot, 0 < u t) (hr : ∀ᶠ t in atTop, 0 < u t) (x : ℝ) :
    0 < u x := by
  let r := fun t => x + d*t
  have hu (t : ℝ) : HasDerivAt (fun y => u (r y)) (q (r t)) t := by
    have h := ((he (r t)).comp t (((hasDerivAt_id' t).const_mul d).const_add x)).div_const d
    simp only [Function.comp_def,mul_div_cancel_left₀ _ hd,mul_one,mul_div_cancel_right₀ _ hd] at h
    exact h
  have hm : Monotone (fun t => exp (M*t) * u (r t)) := by
    apply monotone_of_hasDerivAt_nonneg
      (f' := fun t => exp (M*t) * (M * u (r t) + q (r t)))
    · intro t
      convert (((hasDerivAt_id' t).const_mul M).exp).mul (hu t) using 1
      ring
    exact fun t => mul_nonneg (exp_pos _).le (hq _)
  have hp : ∀ᶠ t in atBot, 0 < u (r t) := by
    rcases hd.lt_or_gt with h|h
    · exact (tendsto_atTop_add_const_left atBot x (tendsto_id.const_mul_atBot_of_neg h)).eventually hr
    exact (tendsto_atBot_add_const_left atBot x (tendsto_id.const_mul_atBot h)).eventually hl
  obtain ⟨t,ht,hp'⟩ := ((eventually_le_atBot 0).and hp).exists
  simpa [r] using (mul_pos (exp_pos (M*t)) hp').trans_le (hm ht)

lemma coord_collision_lower {f : Velocity} (hf : Nonnegative f) (v : V) {M : ℝ}
    (hm : frequency8 (physical f) v / speed v ≤ M) :
    0 ≤ M * coord v f + coord v (collision f) := by
  have hg : 0 ≤ HardSpheres.GainV (physical f) v := integral_nonneg (gainTerm_nonneg hf v)
  have hq : coord v (collision f) =
      load v * HardSpheres.GainV (physical f) v -
      frequency8 (physical f) v / speed v * coord v f := by
    rw [coord_source,source_collision,velocityQ,coord_physical,load]
    ring
  rw [hq]
  linarith only [mul_nonneg (load_pos v).le hg,mul_le_mul_of_nonneg_right hm (coord_nonneg v hf)]

lemma positive_limit {F : BVelocity} {l : Filter ℝ} {g : Gas}
    (h : Tendsto F l (𝓝 g.M)) (v : V) : ∀ᶠ x in l, 0 < coord v (F x) := by
  have hp : 0 < coord v g.M := by rw [coord_physical]; exact mul_pos (W_pos _) (g.strictlyPositive v)
  exact (((coord v).continuous.tendsto g.M).comp h).eventually (lt_mem_nhds hp)

theorem shock.incoming {m : ℝ} {F : BVelocity} (h : shock m F)
    (x : ℝ) {v : V} (hv : axial v ≠ 0) : 0 < physical (F x) v := by
  have hd : drift v ≠ 0 := div_ne_zero hv (speed_pos v).ne'
  let M := (1+‖v‖) * ‖F‖ * velocityMass / speed v
  have hm (t : ℝ) : frequency8 (physical (F t)) v / speed v ≤ M := by
    refine div_le_div_of_nonneg_right ((le_abs_self _).trans
      ((frequency_upper _ _).trans ?_)) (speed_pos v).le
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (F.norm_coe_le_norm _) (by positivity)) velocityMass_nonneg
  rw [← mul_pos_iff_of_pos_left (W_pos v),← coord_physical]
  exact incoming_positive (u := fun t => coord v (F t))
    (q := fun t => coord v (collision (F t))) hd
    (fun t => clm_derivative (Y := Velocity) (Z := ℝ) (coord v) (h.1.2.2.1 t))
    (fun t => coord_collision_lower (h.2 t) v (hm t))
    (positive_limit h.1.1 v) (positive_limit h.1.2.1 v) x

end Shock.Fredholm
