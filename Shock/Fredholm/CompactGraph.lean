import Shock.Fredholm.FiniteMesh
import Shock.Fredholm.Velocity
import Shock.Fredholm.LocalLimit

/-! Compactness on the whole streaming graph by finite observation. -/
noncomputable section
open Set Metric Filter Topology
open scoped ZeroAtInfty
namespace Shock.Fredholm

variable {Y Z W : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] [MetricSpace W]

def graphBall (a : Y →L[ℝ] Z) (h : Domain a) : Prop :=
  ‖val a h‖ ≤ 1 ∧ ‖grad a h‖ ≤ 1

theorem compact_graph (a : Y →L[ℝ] Z) (T : Domain a →L[ℝ] C₀(ℝ,Z))
    (P : W → Z →L[ℝ] ℝ) (hp : ∀ v z, ‖P v z‖ ≤ ‖z‖)
    (hs : ∀ z C, 0 ≤ C → (∀ v, ‖P v z‖ ≤ C) → ‖z‖ ≤ C)
    {K : Set (ℝ × W)} (hk : IsCompact K)
    (hz : ∀ h x w, (x,w) ∉ K → P w (T h x) = 0)
    (hv : ∀ (x : ℕ → ℝ) (y : ℝ), Tendsto x atTop (𝓝 y) →
      ∀ (v : ℕ → W) (w : W), Tendsto v atTop (𝓝 w) →
      ∀ h : ℕ → Domain a, (∀ n, graphBall a (h n)) →
        Tendsto (fun n => P (v n) (T (h n) (x n)) - P w (T (h n) y)) atTop (𝓝 0)) :
    IsCompactOperator T := by
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall (σ₁₂ := RingHom.id ℝ) (M₁ := Domain a) (M₂ := C₀(ℝ,Z)) T zero_lt_one).mpr
  apply finite_mesh (P := fun g z => P z.2 (g z.1)) hk
  · rintro _ ⟨h,_,rfl⟩ _ ⟨k,_,rfl⟩ C hc ha
    rw [dist_eq_norm]
    apply sup_le hc
    intro x
    apply hs _ _ hc
    intro w
    rw [ZeroAtInftyContinuousMap.sub_apply,map_sub,← dist_eq_norm]
    by_cases he : (x,w) ∈ K
    · exact ha (x,w) he
    change dist (P w (T h x)) (P w (T k x)) ≤ C
    rw [hz h x w he,hz k x w he,dist_self]
    exact hc
  · refine ⟨‖T‖,?_⟩
    rintro _ ⟨h,hh,rfl⟩ z
    rw [mem_closedBall,dist_zero_right] at hh
    exact (hp _ _).trans ((point_le _ _).trans
      ((T.le_opNorm h).trans (mul_le_of_le_one_right (norm_nonneg T) hh)))
  · intro z u hu g hg
    choose h hb he using hg
    simp only [mem_closedBall,dist_zero_right] at hb
    simp only [← he]
    exact hv _ _ ((continuous_fst.tendsto u).comp hu) _ _ ((continuous_snd.tendsto u).comp hu) h
      (fun n => ⟨(val_le a _).trans (hb n),(grad_le a _).trans (hb n)⟩)

theorem compact_defects [Zero W] [ProperSpace W] (a : Y →L[ℝ] Z) (A D : BoundedContinuousFunction ℝ (Y →L[ℝ] Z))
    (P : W → Z →L[ℝ] ℝ) (hp : ∀ v z, ‖P v z‖ ≤ ‖z‖)
    (hs : ∀ z C, 0 ≤ C → (∀ v, ‖P v z‖ ≤ C) → ‖z‖ ≤ C)
    (R : ℝ)
    (hz : ∀ (p : Window) h x w, (x,w) ∉ tsupport p.f ×ˢ closedBall (0:W) R → P w (defect a A D p h x) = 0)
    (hv : ∀ p, ∀ (x : ℕ → ℝ) (y : ℝ), Tendsto x atTop (𝓝 y) →
      ∀ (v : ℕ → W) (w : W), Tendsto v atTop (𝓝 w) →
      ∀ h : ℕ → Domain a, (∀ n, graphBall a (h n)) →
        Tendsto (fun n => P (v n) (defect a A D p (h n) (x n)) - P w (defect a A D p (h n) y)) atTop (𝓝 0)) :
    LocalCompact a A D := by
  intro p h
  exact compact_graph a (defect a A D p) P hp hs
    ((show IsCompact (tsupport p.f) from h).prod (isCompact_closedBall (0:W) R)) (hz p) (hv p)

end Shock.Fredholm
