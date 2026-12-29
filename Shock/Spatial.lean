import Shock.Localization
import Shock.Spatial.Orbit
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Spatial regularity and exponential decay in the full weighted space

Adapted from the supplied `ShockSpatial.lean`. The two tilts use half the
localization rate. The weighted translation differences have a smooth orbit
at zero, so the same exponent works at every positive derivative order.
Both the Fredholm and profile spaces store the full function `W * F`.
-/

/-! ## Exponential tilts at the two ends -/

noncomputable section
open Filter Topology Set MeasureTheory Shock.Fredholm
open scoped ContDiff ZeroAtInfty BoundedContinuousFunction
namespace SpatialRegularity
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open Real

/-- A profile tilted by half an available exponent tends to zero at both ends. -/
lemma tilt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℝ →ᵇ E)
    (f : E) (k C : ℝ) (hk : k ≠ 0) (hc : 0 ≤ C)
    (he : ∀ x, ‖F x - f‖ ≤ C * exp (-(2*k*x))) :
    ∃ H : C₀(ℝ,E), ∀ x, H x = exp (k*x) • (F x - f) := by
  refine ⟨⟨⟨_,(continuous_const.mul continuous_id).rexp.smul (F.continuous.sub continuous_const)⟩, ?_⟩,
    fun x => rfl⟩
  let B := C + (‖F‖ + ‖f‖)
  have hb : C ≤ B := le_add_of_nonneg_right (by positivity)
  have ht : Tendsto (fun x : ℝ => B * exp (-(|k| * ‖x‖))) (cocompact ℝ) (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_norm_cocompact_atTop (E := ℝ) |>.const_mul_atTop (abs_pos.mpr hk))
    simpa [Function.comp_def] using h.const_mul B
  apply squeeze_zero_norm _ ht
  intro x
  change ‖exp (k*x) • (F x - f)‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs,← abs_mul]
  rcases le_total 0 (k*x) with hx|hx
  · rw [abs_of_nonneg hx]
    calc
      _ ≤ exp (k*x) * (C * exp (-(2*k*x))) := mul_le_mul_of_nonneg_left (he x) (exp_pos _).le
      _ = C * exp (-(k*x)) := by
        rw [mul_left_comm, ← exp_add, show k*x + -(2*k*x) = -(k*x) by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_right hb (exp_pos _).le
  · rw [abs_of_nonpos hx, neg_neg,mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((norm_sub_le _ _).trans ((add_le_add_left (F.norm_coe_le_norm x) ‖f‖).trans
        (le_add_of_nonneg_left hc))) (exp_pos _).le

/-- Translation in the tilted coordinates. -/
lemma increments {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ →ᵇ E) (f : E) (k : ℝ) (H : C₀(ℝ,E))
    (hh : ∀ x, H x = exp (k*x) • (F x - f)) :
    ∃ z : ℝ → C₀(ℝ,E), Continuous z ∧ ∀ t x, z t x = exp (k*x) • (F (x+t) - F x) := by
  refine ⟨fun t => exp (-(k*t)) • shift t H - H,
    ((continuous_const.mul continuous_id).neg.rexp.smul (shift_cont H)).sub continuous_const, ?_⟩
  intro t x
  change exp (-(k*t)) • H (x+t) - H x = _
  rw [hh,hh,smul_smul,← exp_add, show -(k*t)+k*(x+t) = k*x by ring,← smul_sub,sub_sub_sub_cancel_right]

def weight (k x : ℝ) := exp (k*x) + exp (-k*x)

lemma weight_ge {k : ℝ} (x : ℝ) : exp (k*|x|) ≤ weight k x := by
  unfold weight
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right (exp_pos _).le
  · rw [abs_of_nonpos h, mul_neg, neg_mul]; exact le_add_of_nonneg_left (exp_pos _).le

lemma weight_data (k : ℝ) (hk : 0 < k) :
    ∃ d r : ℝ →ᵇ ℝ, (∀ x, r x * weight k x = 1) ∧
    ∀ x, HasDerivAt (weight k) (d x * weight k x) x := by
  have h₁ (x : ℝ) : 1 ≤ weight k x :=
    (Real.one_le_exp (by positivity : 0 ≤ k*|x|)).trans (weight_ge x)
  have hp (x : ℝ) : 0 < weight k x := lt_of_lt_of_le zero_lt_one (h₁ x)
  have hw : Continuous (weight k) := by unfold weight; fun_prop
  let r := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => (weight k x)⁻¹)
    (hw.inv₀ (fun x => (hp x).ne')) 1 (by
      intro x
      rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hp x))]
      exact inv_le_one_of_one_le₀ (h₁ x))
  let D := fun x => k * (exp (k*x) - exp (-k*x))
  have hd : Continuous D := by unfold D; fun_prop
  let d := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => D x / weight k x)
    (hd.div hw (fun x => (hp x).ne')) k (by
      intro x
      rw [Real.norm_eq_abs,abs_div,abs_of_pos (hp x),div_le_iff₀ (hp x)]
      unfold D weight
      rw [abs_mul,abs_of_pos hk]
      gcongr
      exact abs_sub_le_iff.mpr ⟨by linarith [exp_pos (-k*x)],by linarith [exp_pos (k*x)]⟩)
  refine ⟨d,r,fun x => inv_mul_cancel₀ (hp x).ne',fun x => ?_⟩
  change HasDerivAt (weight k) (D x / weight k x * weight k x) x
  rw [div_mul_cancel₀ _ (hp x).ne']
  have h := (((hasDerivAt_id' x).const_mul k).exp).add (((hasDerivAt_id' x).const_mul (-k)).exp)
  convert h using 1
  · rfl
  unfold D
  ring
end SpatialRegularity
end

/-! ## Construction of the weighted translation curve from localization -/

noncomputable section
open Filter Topology Set MeasureTheory Shock.Fredholm
open scoped ContDiff ZeroAtInfty BoundedContinuousFunction
namespace SpatialRegularity
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open Real

lemma tilted_collision (F : BVelocity) (f : Velocity) (he : collision f = 0)
    (k : ℝ) (H : KineticPath) (hh : ∀ x, H x = exp (k*x) • (F x - f)) :
    ∃ G : KineticPath, ∀ x, G x = exp (k*x) • collision (F x) := by
  refine ⟨pathL (fixed f) H + (1/2:ℝ) • pathL (F - fixed f) H, fun x => ?_⟩
  change L f (H x) + (1/2:ℝ) • L (F x - f) (H x) = _
  rw [hh,map_smul (L f),map_smul (L (F x-f)),smul_comm (1/2:ℝ) (exp (k*x)),
    L_diag,smul_smul (1/2:ℝ) (2:ℝ),show (1/2:ℝ)*2 = 1 by norm_num,one_smul,
    ← smul_add,L_expand,show f+(F x-f)=F x from add_sub_cancel f (F x),
    sub_add_cancel (collision (F x) - collision f) (collision (F x-f)),he,
    sub_zero (collision (F x))]

theorem orbit_from_ends {m : ℝ} (hm : 1 < m) (F : BVelocity) (hF : shock m F)
    (C k : ℝ) (hc : 0 ≤ C) (hk : 0 < k)
    (hr : ∀ x, ‖F x - (rightGas m).M‖ ≤ C * exp (-(2*k*x)))
    (hl : ∀ x, ‖F x - (upstream m).M‖ ≤ C * exp (-(2*(-k)*x))) :
    ∃ z : ℝ → KineticPath, ContDiffAt ℝ ∞ z 0 ∧
      ∀ t x, z t x = weight k x • (F (x+t) - F x) := by
  obtain ⟨H₁,h₁⟩ := tilt (E := Velocity) F _ k C hk.ne' hc hr
  obtain ⟨H₂,h₂⟩ := tilt (E := Velocity) F _ (-k) C (neg_ne_zero.mpr hk.ne') hc hl
  obtain ⟨G₁,hg₁⟩ := tilted_collision F _ (rightGas m).equilibrium k H₁ h₁
  obtain ⟨G₂,hg₂⟩ := tilted_collision F _ (upstream m).equilibrium (-k) H₂ h₂
  obtain ⟨z₁,hc₁,hz₁⟩ := increments (E := Velocity) F _ k H₁ h₁
  obtain ⟨z₂,hc₂,hz₂⟩ := increments (E := Velocity) F _ (-k) H₂ h₂
  obtain ⟨d,r,hrec,hd⟩ := weight_data k hk
  have hz (t x : ℝ) : (z₁+z₂) t x = weight k x • (F (x+t) - F x) := by
    change z₁ t x + z₂ t x = _
    rw [hz₁,hz₂,weight,add_smul]
  refine ⟨z₁+z₂,smooth_weighted_orbit hm F hF _ d r hrec hd _ (hc₁.add hc₂) hz (G₁+G₂) ?_, hz⟩
  intro x
  change G₁ x + G₂ x = _
  rw [hg₁,hg₂,weight,add_smul]

theorem profiles_orbit {M : ℝ} (hM : 1 < M) :
    ∃ δ > (0:ℝ), ∀ m ∈ Ioc 1 M, ∀ F, shock m F →
      ∃ z : ℝ → KineticPath, ContDiffAt ℝ ∞ z 0 ∧
      ∀ t x, z t x = weight (δ*(m-1)) x • (F (x+t) - F x) := by
  obtain ⟨C,hC,d,hd,h⟩ := Localization.oriented hM
  refine ⟨d/2,half_pos hd,?_⟩
  intro m hm F hF
  have hm' := sub_pos.mpr hm.1
  refine orbit_from_ends hm.1 F hF (C*(m-1)) (d/2*(m-1)) (by positivity) (by positivity) ?_ ?_
  · intro x
    rw [show 2 * (d/2*(m-1)) * x = d*(m-1)*(1*x) by ring]
    exact h m hm F hF 1 _ (.inr ⟨rfl,rfl⟩) x
  · intro x
    rw [show 2 * (-(d/2*(m-1))) * x = d*(m-1)*(-1*x) by ring]
    exact h m hm F hF (-1) _ (.inl ⟨rfl,rfl⟩) x

end SpatialRegularity
end

/-! ## Passing from the translation curve to spatial derivatives -/

noncomputable section
open Filter Topology Set MeasureTheory Shock.Fredholm
open scoped ContDiff ZeroAtInfty BoundedContinuousFunction
namespace SpatialRegularity
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open Real

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma iter_clm (L : X →L[ℝ] Y) {f : ℝ → X} {x : ℝ}
    (h : ContDiffAt ℝ ∞ f x) (n : ℕ) :
    iteratedDeriv n (L ∘ f) x = L (iteratedDeriv n f x) := by
  rw [iteratedDeriv_eq_iteratedFDeriv,L.iteratedFDeriv_comp_left (contDiffAt_infty.mp h n) le_rfl]
  rfl

/-- Exponential spatial decay at every positive order, with the same rate.
The constant may depend on the function and derivative order. -/
def SmoothDecay (k : ℝ) (F : ℝ → X) : Prop :=
  ContDiff ℝ ∞ F ∧ ∀ n : ℕ, 0 < n → ∃ C > (0:ℝ), ∀ x,
    ‖iteratedDeriv n F x‖ ≤ C * exp (-(k*|x|))

lemma reconstruct_decay (F : ℝ → X) (k : ℝ) (z : ℝ → C₀(ℝ,X))
    (hs : ContDiffAt ℝ ∞ z 0)
    (hz : ∀ t x, z t x = weight k x • (F (x+t) - F x)) :
    SmoothDecay k F := by
  have hp (x : ℝ) : 0 < weight k x := (exp_pos _).trans_le (weight_ge x)
  have eq (x t : ℝ) : F (x+t) = F x + (weight k x)⁻¹ • z t x := by
    rw [hz, inv_smul_smul₀ (hp x).ne',add_sub_cancel]
  have hd (x : ℝ) : ContDiffAt ℝ ∞ (fun t => F (x+t)) 0 := by
    simp_rw [eq]
    exact contDiffAt_const.add ((contDiffAt_const (c := (weight k x)⁻¹)).smul
      ((eval (Y := X) x).contDiff.contDiffAt.comp 0 hs))
  constructor
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    have h : ContDiffAt ℝ ∞ (fun t => F (x+t)) (x-x) := by rw [sub_self]; exact hd x
    have hx : ContDiffAt ℝ ∞ (fun y => y - x) x := by fun_prop
    have hh := h.comp (f := fun y => y-x) x hx
    simpa only [Function.comp_def, add_sub_cancel] using hh
  intro n hn
  refine ⟨‖iteratedDeriv n z 0‖+1,by positivity,fun x => ?_⟩
  have he : iteratedDeriv n F x =
      (weight k x)⁻¹ • (iteratedDeriv n z 0) x := by
    have hfun : (fun t => F (x+t)) =
        (fun t => F x + ((weight k x)⁻¹ • ((eval (Y := X) x) ∘ z)) t) := funext (eq x)
    have h := congrArg (fun g : ℝ → X => iteratedDeriv n g 0) hfun
    change iteratedDeriv n (fun t => F (x+t)) 0 = iteratedDeriv n (fun t => F x + ((weight k x)⁻¹ • ((eval (Y:=X) x) ∘ z)) t) 0 at h
    simp only [iteratedDeriv_comp_const_add,add_zero] at h
    rw [iteratedDeriv_const_add hn,
      iteratedDeriv_const_smul (contDiffAt_infty.mp ((eval (Y := X) x).contDiff.contDiffAt.comp 0 hs) n),
      iter_clm (eval (Y := X) x) hs] at h
    exact h
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hp x)),mul_comm,exp_neg]
  exact mul_le_mul ((point_le _ _).trans (le_add_of_nonneg_right zero_le_one))
    (by simpa only [one_div] using one_div_le_one_div_of_le (exp_pos _) (weight_ge (k:=k) x)) (inv_pos.mpr (hp x)).le
    (by positivity)

lemma SmoothDecay.map {F : ℝ → X} {k : ℝ} (h : SmoothDecay k F) (L : X →L[ℝ] Y) :
    SmoothDecay k (L ∘ F) := by
  refine ⟨L.contDiff.comp h.1, fun n hn => ?_⟩
  obtain ⟨C,hc,hC⟩ := h.2 n hn
  refine ⟨(‖L‖+1)*C,by positivity, fun x => ?_⟩
  rw [iter_clm L h.1.contDiffAt, mul_assoc]
  exact (L.le_opNorm _).trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
    (hC x) (norm_nonneg _) (by positivity))
end SpatialRegularity
end

/-! ## Statements in the physical function spaces -/

noncomputable section
open Filter Topology Set MeasureTheory Shock.Fredholm
open scoped ContDiff ZeroAtInfty BoundedContinuousFunction
namespace SpatialRegularity
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

open HardSpheres (V W)

/-- For every prescribed Mach ceiling, the same positive multiple of m - 1
works for every positive spatial derivative in the original weighted norm. -/
theorem spatial_regularity {M : ℝ} (hM : 1 < M) :
    ∃ δ > (0:ℝ), ∀ m ∈ Ioc 1 M, ∀ F : Shock.Path,
    Shock.Profile m F → Shock.Phase m F → SmoothDecay (δ*(m-1)) F := by
  obtain ⟨δ,hδ,h⟩ := profiles_orbit hM
  refine ⟨δ,hδ,fun m hm F hf hp => ?_⟩
  obtain ⟨z,hs,hz⟩ := h m hm F (Shock.Assembly.to_shock hm.1 hf hp)
  exact reconstruct_decay (X := Velocity) F (δ*(m-1)) z hs hz

/-- Bounded point evaluation in the physical coordinates. -/
def physAt (v : V) : Shock.Y →L[ℝ] ℝ :=
  (W v)⁻¹ • coord v

lemma physAt_apply (v : V) (g : Shock.Y) : physAt v g = Shock.phys g v := by
  change (W v)⁻¹ * g.val v = g.val v / W v
  rw [div_eq_mul_inv,mul_comm]

/-- No restriction on the normal velocity, including zero. -/
theorem SmoothDecay.physical {F : Shock.Path} {k : ℝ} (h : SmoothDecay k F) (v : V) :
    SmoothDecay k (fun x => Shock.phys (F x) v) := by
  have he : (fun x => Shock.phys (F x) v) = physAt v ∘ F :=
    funext fun x => (physAt_apply v (F x)).symm
  rw [he]
  exact h.map (physAt v)

/-- The pointwise estimate is uniform in velocity, even through grazing. -/
theorem SmoothDecay.pointwise {F : Shock.Path} {k : ℝ} (h : SmoothDecay k F)
    (n : ℕ) (hn : 0 < n) :
    ∃ C > (0:ℝ), ∀ x v, W v * |iteratedDeriv n (fun y => Shock.phys (F y) v) x| ≤
      C * Real.exp (-(k*|x|)) := by
  obtain ⟨C,hc,hC⟩ := h.2 n hn
  refine ⟨C,hc,fun x v => ?_⟩
  have he : (fun y => Shock.phys (F y) v) = physAt v ∘ F :=
    funext fun y => (physAt_apply v (F y)).symm
  rw [he,iter_clm (physAt v) h.1.contDiffAt,physAt_apply]
  exact (Shock.phys_bound _ _).trans (hC x)

end SpatialRegularity
end
