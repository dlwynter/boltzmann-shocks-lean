import Shock.Gevrey.Derivatives
import Shock.Gevrey.Phase
import Shock.Gevrey.Slab
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Uniform recovery of each normalized derivative

The scalar mean value theorem chooses the phase evaluation on a fixed
stretched interval. Away from Mach one, the second graph component at
one order controls the transported value at the next. We retain both
kinds of information in the induction hypothesis.
-/

noncomputable section
open Filter Topology Set SpatialRegularity
open scoped ContDiff ZeroAtInfty BoundedContinuousFunction
namespace Shock.Fredholm.Gevrey
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Mean value theorem in the stretched variable. Subtracting a constant
from the previous order is useful at order zero. -/
theorem recover_phase {m r d : ℝ} (he : 0 < m-1) (hr : 0 < r)
    {F : BVelocity} (hs : ContDiff ℝ ∞ F) (n : ℕ)
    {c : Velocity} (hc : ∀ x, ‖u (m-1) F n x - c‖ ≤ d) :
    ∃ s ∈ Icc (0:ℝ) r, (n+1 : ℕ) * |density (stretch m (u (m-1) F (n+1)) s)| ≤
      (2*‖density‖/r) * d := by
  let g := fun y => density (stretch m (u (m-1) F n) y)
  let g' := fun y => (n+1 : ℕ) * density (stretch m (u (m-1) F (n+1)) y)
  have hd (y : ℝ) : HasDerivAt g (g' y) y := by
    have h := (u_deriv he hs n (y/(m-1))).scomp y ((hasDerivAt_id' y).div_const (m-1))
    rw [smul_smul,show 1/(m-1)*((m-1)*(n+1 : ℕ)) = ((n+1 : ℕ) : ℝ) by field_simp] at h
    have h' := clm_derivative density h
    rw [map_smul density,smul_eq_mul] at h'
    exact h'
  have hcont : Continuous g := continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt
  obtain ⟨s,hs',heq⟩ := exists_hasDerivAt_eq_slope g g' hr hcont.continuousOn (fun y _ => hd y)
  have hdiff : |g r - g 0| ≤ ‖density‖ * (d+d) := by
    let V := fun y => stretch m (u (m-1) F n) y
    change |density (V r) - density (V 0)| ≤ _
    rw [← map_sub density,← Real.norm_eq_abs]
    refine (density.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg density))
    rw [← sub_sub_sub_cancel_right (V r) (V 0) c]
    exact (norm_sub_le _ _).trans (add_le_add (hc _) (hc _))
  refine ⟨s,⟨hs'.1.le,hs'.2.le⟩,?_⟩
  have h := congrArg abs heq
  dsimp only [g'] at h
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_div,sub_zero,abs_of_pos hr] at h
  exact h.le.trans ((div_le_div_of_nonneg_right hdiff hr.le).trans_eq (by ring))

/-- The first component is a bound modulo constants, needed in the weak
regime. The second is only asked for on the compact slab [a,M]. -/
structure Control (a m : ℝ) (F : BVelocity) (n : ℕ) (d : ℝ) : Prop where
  oscillation : ∃ c : Velocity, ∀ x, ‖u (m-1) F n x - c‖ ≤ d
  streaming : a ≤ m → ∀ x, ‖transport (u (m-1) F (n+1) x)‖ ≤ d

lemma Control.mono {a m d d' : ℝ} {F : BVelocity} {n : ℕ} (h : Control a m F n d)
    (hd : d ≤ d') : Control a m F n d' := by
  obtain ⟨c,hc⟩ := h.oscillation
  exact ⟨⟨c,fun x => (hc x).trans hd⟩,fun ha x => (h.streaming ha x).trans hd⟩

private lemma base_control {a m C A : ℝ} (ha : 1 < a) (he : 0 < m-1)
    {F : BVelocity} (hF : shock m F) (hs : ContDiff ℝ ∞ F) (hb : a ≤ m → ‖F‖ ≤ C)
    (h : ∀ x, ‖F x - (upstream m).M‖ ≤ A*(m-1)) :
    Control a m F 0 (max A ((C * (collisionConstant * C)) / (a-1)^2)) := by
  constructor
  · refine ⟨(m-1)⁻¹ • (upstream m).M,fun x => le_trans ?_ (le_max_left _ _)⟩
    rw [u,denom_zero,iteratedDeriv_zero,← smul_sub,norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr he).le,inv_mul_eq_div]
    exact (div_le_iff₀ he).mpr (h x)
  exact fun hm x => (base_stream ha hm hF hs (hb hm) x).trans (le_max_right _ _)

/-- Uniform unweighted induction step. The source has size ε U. The
factor ε cancels the weak inverse loss. On the slab we keep the full
graph bound long enough to obtain the next transported value. -/
theorem unweighted (b : Lifting) (hb : ∀ p, moments (b p) = p) {M : ℝ} (hM : 1 < M) :
    ∃ a > (1:ℝ), ∃ d₀ > (0:ℝ), ∃ K > (0:ℝ), ∀ m ∈ Ioc 1 M, ∀ F : BVelocity,
      shock m F → ContDiff ℝ ∞ F → Control a m F 0 d₀ ∧
      ∀ (n : ℕ) (d U : ℝ), 0 ≤ d → 0 ≤ U → Control a m F n d →
      ∀ z : KineticDomain, (∀ x, position z x = u (m-1) F (n+1) x) →
        ‖kinetic (shockField b F) z‖ ≤ (m-1)*U →
        ‖position z‖ ≤ K*(d+U) ∧ Control a m F (n+1) (K*(d+U)) := by
  obtain ⟨ε₀,hε,r,hr,P,hP,hphase⟩ := translated_phase b hb
  let a := min (1+ε₀) M
  have ha : 1 < a := lt_min (lt_add_of_pos_right _ hε) hM
  have ha' := sub_pos.mpr ha
  obtain ⟨C,hC,hslab⟩ := slab_bound b hb ha (min_le_right _ M)
  obtain ⟨A,hA,_,_,hentry⟩ := Localization.uniformEntry one_pos hM
  let Lw := P * (2*‖density‖/r + 1)
  let Ls := C * M
  let K := max Lw (max Ls (Ls/(a-1)))
  have hP' : 0 < Lw := by unfold Lw; positivity
  have hK : 0 < K := hP'.trans_le (le_max_left _ _)
  refine ⟨a,ha,max A ((C * (collisionConstant * C)) / (a-1)^2),
    hA.trans_le (le_max_left _ _),K,hK,?_⟩
  intro m hm F hF hs
  have he := sub_pos.mpr hm.1
  refine ⟨base_control ha he hF hs (fun h => (hslab m ⟨h,hm.2⟩ F hF).1)
    (fun x => (hentry m hm F hF (-1) _ (.inl ⟨rfl,rfl⟩) x).1),?_⟩
  intro n d U hd hU hc z hz hsrc
  have hstrong (ham : a ≤ m) : ‖z‖ ≤ Ls*(d+U) := by
    have htr : ‖Akin z‖ ≤ d := by
      refine sup_le hd fun x => ?_
      change ‖transport (position z x)‖ ≤ d
      rw [hz]
      exact hc.streaming ham x
    apply ((hslab m ⟨ham,hm.2⟩ F hF).2 z).trans
    unfold Ls
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((add_le_add hsrc htr).trans ?_) hC.le
    linarith only [mul_le_mul_of_nonneg_right hm.2 hU,le_mul_of_one_le_left hd hM.le,hU]
  have hpos : ‖position z‖ ≤ K*(d+U) := by
    rcases lt_or_ge m a with ham|ham
    · have he₀ : m-1 ≤ ε₀ := by
        have hma : m ≤ 1+ε₀ := ham.le.trans (min_le_left _ _)
        linarith
      obtain ⟨c,hc'⟩ := hc.oscillation
      obtain ⟨s,hs',hp⟩ := recover_phase he hr hs n hc'
      have hden : |density (stretch m (position z) s)| ≤ 2*‖density‖/r*d := by
        rw [show (position z : ℝ → Velocity) = u (m-1) F (n+1) from funext hz]
        exact (le_mul_of_one_le_left (abs_nonneg _)
          (Nat.one_le_cast.mpr (Nat.succ_pos n))).trans hp
      have hdiv := (div_le_iff₀ he).mpr (hsrc.trans_eq (mul_comm _ _))
      apply (hphase m he he₀ F hF s hs' z).trans
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (show Lw ≤ K from le_max_left _ _)
        (add_nonneg hd hU))
      unfold Lw
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((add_le_add hden hdiv).trans
        (by linarith only [show 0 ≤ 2*‖density‖/r*U by positivity,hd])) hP.le
    have hle : Ls ≤ K := (le_max_left _ _).trans (le_max_right _ _)
    exact (val_le (Y := Velocity) (Z := Velocity) transport z).trans
      ((hstrong ham).trans (mul_le_mul_of_nonneg_right hle (by positivity)))
  refine ⟨hpos,⟨⟨0,fun x => ?_⟩,fun ham x => ?_⟩⟩
  · rw [sub_zero,← hz]
    exact (point_le _ _).trans hpos
  have hle : Ls/(a-1) ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  apply (next_stream ha ham hs hz (hstrong ham) x).trans
  rw [← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right hle (by positivity)

end Shock.Fredholm.Gevrey
