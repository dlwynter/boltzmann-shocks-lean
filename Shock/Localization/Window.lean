import Shock.Fredholm.Logistic
import Shock.Fredholm.Windows

/-! A bounded logistic weight on an end of the line. Its logarithmic derivative
is uniformly small when its rate is small. Multiplication turns a perturbation
vanishing at just one end into an element of the transport graph. -/

noncomputable section
open Filter Topology Set
open scoped ZeroAtInfty BoundedContinuousFunction
namespace Shock.Fredholm.Localization
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000


def window (k s X x : ℝ) := step k (s*(x-X))
def driftWeight (k s X x : ℝ) := s*k*(1-window k s X x)

lemma window_cont (k s X : ℝ) : Continuous (window k s X) :=
  (step_cont k).comp (continuous_const.mul (continuous_id.sub continuous_const))

lemma window_pos (k s X x : ℝ) : 0 < window k s X x := step_pos _ _

lemma window_center (k s X : ℝ) : window k s X X = 1/2 := by simp [window,step_zero]

lemma window_deriv (k s X x : ℝ) : HasDerivAt (window k s X)
    (driftWeight k s X x * window k s X x) x := by
  have hd : HasDerivAt (fun u => s*(u-X)) s x := by
    simpa using (((hasDerivAt_id' x).sub_const X).const_mul s)
  have hw : driftWeight k s X x * window k s X x =
      k * step k (s*(x-X)) * (1 - step k (s*(x-X))) * s := by
    unfold driftWeight window
    ring
  rw [hw]
  exact (step_deriv k (s*(x-X))).comp x hd

lemma drift_bound {k s : ℝ} (hk : 0 < k) (hs : |s| = 1) (X x : ℝ) :
    ‖driftWeight k s X x‖ ≤ k := by
  have h : window k s X x < 1 := step_lt _ _
  rw [Real.norm_eq_abs,driftWeight,abs_mul,abs_mul,hs,one_mul,abs_of_pos hk,
    abs_of_pos (sub_pos.mpr h)]
  exact mul_le_of_le_one_right hk.le (sub_le_self _ (window_pos _ _ _ _).le)

section
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {k s : ℝ} {l r : Y}

private theorem windowPath (hk : 0 < k) (X : ℝ) (F : ℝ →ᵇ Y)
    (hl : Tendsto F atBot (𝓝 l)) (hr : Tendsto F atTop (𝓝 r))
    (hs : (s = -1 ∧ l = 0) ∨ (s = 1 ∧ r = 0)) :
    ∃ H : C₀(ℝ, Y), ∀ x, H x = window k s X x • F x := by
  have h₁ : Tendsto (fun t : ℝ => t-X) atBot atBot := by
    simp only [sub_eq_add_neg]
    exact tendsto_atBot_add_const_right atBot (-X) tendsto_id
  have h₂ : Tendsto (fun t : ℝ => t-X) atTop atTop := by
    simp only [sub_eq_add_neg]
    exact tendsto_atTop_add_const_right atTop (-X) tendsto_id
  refine ⟨⟨⟨_,(window_cont k s X).smul F.continuous⟩,?_⟩,fun _ => rfl⟩
  rw [cocompact_eq_atBot_atTop,tendsto_sup]
  rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have h₃ : Tendsto (window k (-1) X) atBot (𝓝 1) := by
      unfold window
      simp only [neg_one_mul]
      exact (step_right hk).comp (tendsto_neg_atBot_atTop.comp h₁)
    have h₄ : Tendsto (window k (-1) X) atTop (𝓝 0) := by
      unfold window
      simp only [neg_one_mul]
      exact (step_left hk).comp (tendsto_neg_atTop_atBot.comp h₂)
    exact ⟨by simpa only [smul_zero] using! h₃.smul hl,by simpa only [zero_smul] using! h₄.smul hr⟩
  · have h₃ : Tendsto (window k 1 X) atBot (𝓝 0) := by
      unfold window
      simp only [one_mul]
      exact (step_left hk).comp h₁
    have h₄ : Tendsto (window k 1 X) atTop (𝓝 1) := by
      unfold window
      simp only [one_mul]
      exact (step_right hk).comp h₂
    exact ⟨by simpa only [zero_smul] using! h₃.smul hl,by simpa only [smul_zero] using! h₄.smul hr⟩

/-- The weighted perturbation and the commutator with the transport operator. -/
theorem windowGraph (a : Y →L[ℝ] Y) (hk : 0 < k) (X : ℝ) (F G : ℝ →ᵇ Y)
    (hl : Tendsto F atBot (𝓝 l)) (hr : Tendsto F atTop (𝓝 r))
    (hs : (s = -1 ∧ l = 0) ∨ (s = 1 ∧ r = 0))
    (hg : Tendsto G atBot (𝓝 0)) (hj : Tendsto G atTop (𝓝 0))
    (hd : ∀ x, HasDerivAt (fun t => a (F t)) (G x) x) :
    ∃ h : Domain a, (∀ x, val a h x = window k s X x • F x) ∧ ∀ x,
      grad a h x = window k s X x • G x + driftWeight k s X x • a (val a h x) := by
  have hsign : |s| = 1 := by rcases hs with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num
  obtain ⟨H,hH⟩ := windowPath hk X F hl hr hs
  obtain ⟨P,hP⟩ := windowPath hk X G hg hj (s := s)
    (hs.imp (fun h => ⟨h.1,rfl⟩) (fun h => ⟨h.1,rfl⟩))
  let d : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (driftWeight k s X)
    (continuous_const.mul (continuous_const.sub (window_cont k s X))) k (drift_bound hk hsign X)
  let D := P + scale d (mult (BoundedContinuousFunction.const ℝ a) H)
  have he : (H,D) ∈ graph a := by
    intro x
    change HasDerivAt (fun t => a (H t)) (P x + driftWeight k s X x • a (H x)) x
    simp only [hH,hP,map_smul a]
    simpa only [mul_smul] using! (window_deriv k s X x).smul (hd x)
  refine ⟨⟨_,he⟩,hH,fun x => ?_⟩
  change P x + driftWeight k s X x • a (H x) = _ + driftWeight k s X x • a (H x)
  rw [hP]
end

end Shock.Fredholm.Localization
