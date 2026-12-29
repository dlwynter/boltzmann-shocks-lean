import Shock.Fredholm.Triangle

/-! The uniform estimate with singular weight only on the acoustic source. -/
noncomputable section
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

def dataSize (b : Lifting) (k : ℝ) (f : KineticPath) (c : ℝ) :=
  |c| + ‖f‖ + ‖ac b f‖ / k

def triConstant (b : Lifting) (H : ℝ) := 1 + ‖pathFast b‖ +
  ‖tangentPath‖ * (5 + (‖phase‖ + 4*‖ac b‖*H)*‖pathFast b‖)

lemma triConstant_pos (b : Lifting) {H : ℝ} (hh : 0 ≤ H) : 0 < triConstant b H := by
  unfold triConstant
  positivity

private lemma tri_arith {k p a u v H x y c f l w q e : ℝ}
    (hk : 0 < k) (hp : 0 ≤ p) (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hh : 0 ≤ H) (hc : 0 ≤ c) (hf : 0 ≤ f) (hl : 0 ≤ l)
    (hx : x ≤ w + v*y) (hw : w ≤ u*f) (hy : y ≤ e + 4*q/k)
    (he : e ≤ c + p*w) (hq : q ≤ l + a*(H*k*w)) :
    x ≤ (1 + u + v*(5 + (p+4*a*H)*u)) * (c+f+l/k) := by
  let s := c+f+l/k
  have hs : 0 ≤ s := by unfold s; positivity
  have hw' : w ≤ u*s := hw.trans (mul_le_mul_of_nonneg_left (by
    unfold s; linarith [div_nonneg hl hk.le]) hu)
  have hy' : y ≤ (5+(p+4*a*H)*u)*s := by
    have he' : y ≤ c + p*w + 4*(l + a*(H*k*w))/k :=
      hy.trans (add_le_add he (by gcongr))
    rw [show c + p*w + 4*(l + a*(H*k*w))/k = c + 4*(l/k) + (p+4*a*H)*w by
      field_simp; ring] at he'
    have h₁ : c + 4*(l/k) ≤ 5*s := by unfold s; linarith [div_nonneg hl hk.le]
    linarith only [he',h₁,mul_le_mul_of_nonneg_left hw' (show 0 ≤ p+4*a*H by positivity)]
  change x ≤ _ * s
  linarith only [hs,hx,hw',mul_le_mul_of_nonneg_left hy' hv]

theorem triangle_bound (b : Lifting) (hb : ∀ q, moments (b q) = q)
    {k H : ℝ} (hk : 0 < k) (hh : 0 ≤ H)
    (R : PathOp) (hr : ‖R‖ ≤ H*k) (h : KineticDomain) :
    ‖position h‖ ≤ triConstant b H * dataSize b k (triangle b k R h) (phaseOnGraph h) := by
  let f := triangle b k R h
  let w := pathFast b f
  let y := amp b (position h)
  have hs : position h = w + tangentPath y := by
    change _ = position (fast b (triangle b k R h)) + _
    rw [fast_triangle]
    exact split_path b hb h
  have he : y 0 = phaseOnGraph h - phase w := by
    have h₁ : phaseOnGraph h = phase w + y 0 :=
      (congrArg phase hs).trans ((map_add phase _ _).trans (congrArg (_ + ·) (phase_tangent y)))
    rw [h₁,add_sub_cancel_left]
  have hy := ScalarODE.sup (triangle_ode b k R hb h) hk
  refine tri_arith hk (norm_nonneg phase) (norm_nonneg (ac b)) (norm_nonneg (pathFast b))
    (norm_nonneg tangentPath) hh (abs_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (w := ‖w‖) (y := ‖y‖) ?_ ((pathFast b).le_opNorm f) hy ?_ ?_
  · exact (congrArg norm hs).le.trans ((norm_add_le _ _).trans
      (add_le_add_right (tangentPath.le_opNorm y) _))
  · change |y 0| ≤ _
    rw [he]
    exact (abs_sub _ _).trans (add_le_add_right (phase.le_opNorm w) _)
  · exact (norm_add_le _ _).trans (add_le_add_right
      (((ac b).le_opNorm (R w)).trans
        (mul_le_mul_of_nonneg_left (R.le_of_opNorm_le hr _) (norm_nonneg _))) _)

lemma dataSize_subadd (b : Lifting) {k : ℝ} (hk : 0 < k) (f g : KineticPath) (c : ℝ) :
    dataSize b k (f+g) c ≤ dataSize b k f c + dataSize b k g 0 := by
  unfold dataSize
  rw [map_add (ac b),abs_zero]
  have h := div_le_div_of_nonneg_right (norm_add_le (ac b f) (ac b g)) hk.le
  rw [add_div] at h
  linarith only [h,norm_add_le f g]

end Shock.Fredholm
