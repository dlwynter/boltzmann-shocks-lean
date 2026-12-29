import Shock.Gevrey.Bounds
import Shock.Gevrey.Taylor

/-!
# Spatial analyticity of one centred profile

The proof takes the split inverse of the given profile. Neither uniform
recovery on a compact slab nor translated phase control is used.
-/

noncomputable section
open Set SpatialRegularity
namespace Shock.Fredholm.Gevrey
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- Analyticity as a curve in the full weighted space. -/
theorem analytic_curve {m : ℝ} (hm : 1 < m) {F : BVelocity} (hF : shock m F) :
    AnalyticOnNhd ℝ F univ := by
  obtain ⟨hs,C,hC,A,hA,δ,hδ,h⟩ := fixed_bounds hm hF
  have he := sub_pos.mpr hm
  refine analytic_of_factorial (X := Velocity) hs (mul_pos hC he) (mul_pos hA he) ?_
  intro n hn x
  have hle : Real.exp (-(δ*(m-1)*|x|)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  exact (h n hn x).trans ((mul_le_of_le_one_right (by positivity) hle).trans_eq (by ring))

/-- Physical evaluation is continuous linear, including on the grazing plane. -/
theorem analytic_physical {m : ℝ} (hm : 1 < m) {F : Shock.Path}
    (hf : Shock.Profile m F) (hp : Shock.Phase m F) (v : HardSpheres.V) :
    AnalyticOnNhd ℝ (fun x => Shock.phys (F x) v) univ := by
  have h := analytic_curve hm (Shock.Assembly.to_shock hm hf hp)
  rw [show (fun x => Shock.phys (F x) v) = physAt v ∘ F from
    funext fun x => (physAt_apply v (F x)).symm]
  exact fun x hx => ((physAt v).analyticAt (F x)).comp (h x hx)

end Shock.Fredholm.Gevrey
