import Shock.Restricted
/-! Extrema over the closed trajectory, with no constant depending on
the individual trajectory. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open OAI.BoltzmannNonuniqueness
open scoped RealInnerProductSpace ENNReal
namespace Shock

variable {F : Path} {φ : V → ℝ} {C m : ℝ} {g : Y}

theorem Cubic.continuous_change (h : Cubic φ C) (F : Path) :
    Continuous fun x => changeTest φ (F x) := by
  unfold changeTest
  refine continuous_of_dominated ?_ (fun x => Eventually.of_forall (h.Q_majorant F x))
    ((integrable_inv_E_pow 2 le_rfl).const_mul _) ?_
  · intro x
    exact ((h.gain (F x)).1.sub (h.loss (F x))).aestronglyMeasurable.congr
      (Eventually.of_forall fun v => by simp [velocityQ,mul_sub])
  exact Eventually.of_forall fun v => continuous_const.mul ((continuous_Q v).comp F.continuous)

theorem Equation.change (hf : Equation F) (h : Cubic φ C) {x y : ℝ} (hxy : x ≤ y) :
    (∫ t in x..y, changeTest φ (F t)) = flux φ (F y) - flux φ (F x) := by
  rcases hxy.eq_or_lt with rfl | hxy
  · simp
  rw [intervalIntegral.integral_of_le hxy.le]
  exact (hf.flux_balance h hxy).symm

theorem Equation.flux_deriv (hf : Equation F) (h : Cubic φ C) (x : ℝ) :
    HasDerivAt (fun y => flux φ (F y)) (changeTest φ (F x)) x := by
  have hc := h.continuous_change F
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (x-1) x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  refine (hd.add_const (flux φ (F (x-1)))).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds (show x-1 < x by linarith)] with y hy
  exact (sub_add_cancel _ _).symm.trans (congrArg (·+flux φ (F (x-1))) (hf.change h hy.le).symm)

theorem Signed.slice_fluxes (hf : Signed m F) (hg : g ∈ slices m F) : Fluxes m g := by
  have he {ψ : V → ℝ} (hψ : Invariant ψ) : flux ψ g = flux ψ (F 0) := by
    have hc := hψ.toCubic.flux_continuous
    have hu (x) := hf.toEquation.flux_eq hψ x 0
    exact le_antisymm (hf.extend_le hg hc (fun x => (hu x).le))
      (neg_le_neg_iff.mp (hf.extend_le hg hc.neg (fun x => neg_le_neg (hu x).ge)))
  exact ⟨(he invariant_mass).trans (hf.fluxes 0).1,fun i =>
    (he (invariant_coord i)).trans ((hf.fluxes 0).2.1 i),
    (he invariant_energy).trans (hf.fluxes 0).2.2⟩

theorem Signed.max_flux (hf : Signed m F) (h : Cubic φ C) :
    ∃ g ∈ slices m F, changeTest φ g = 0 ∧ ∀ y, |flux φ (F y)| ≤ |flux φ g| := by
  obtain ⟨g,hg,hmax⟩ := hf.compact.exists_isMaxOn ⟨left m,mem_insert _ _⟩
    h.flux_continuous.abs.continuousOn
  have hle (y) : |flux φ (F y)| ≤ |flux φ g| := hmax (by simp)
  refine ⟨g,hg,?_,hle⟩
  rcases hg with rfl|rfl|⟨x,rfl⟩
  · simp [changeTest,left,maxwell_Q zero_le_one]
  · simp [changeTest,right,maxwell_Q (compression_pos _).le]
  have hd := hf.toEquation.flux_deriv h x
  rcases le_total 0 (flux φ (F x)) with hp|hp
  · have hx : IsLocalMax (fun y => flux φ (F y)) x := Eventually.of_forall fun y =>
      (le_abs_self _).trans ((hle y).trans_eq (abs_of_nonneg hp))
    exact hx.hasDerivAt_eq_zero hd
  have hx : IsLocalMin (fun y => flux φ (F y)) x := Eventually.of_forall fun y =>
    neg_le_neg_iff.mp ((neg_le_abs _).trans ((hle y).trans_eq (abs_of_nonpos hp)))
  exact hx.hasDerivAt_eq_zero hd

end Shock
