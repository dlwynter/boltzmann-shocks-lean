import Shock.Gevrey.Bounds
import Shock.Gevrey.Unweighted

/-!
# Uniform Gevrey bounds on the full Mach interval

The uniform recovery estimate supplies the initial and inductive constants
before the Mach number and profile are chosen. Point evaluation then transfers
the weighted norm estimate without changing its constants.
-/

noncomputable section
open Set SpatialRegularity
open scoped ContDiff
namespace Shock.Fredholm.Gevrey
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

/-- All constants in the Banach-valued derivative estimate depend only
on the upper Mach bound. -/
theorem uniform_bounds {M : ℝ} (hM : 1 < M) :
    ∃ C > (0:ℝ), ∃ A > (0:ℝ), ∃ δ > (0:ℝ), ∀ m ∈ Ioc 1 M, ∀ F : BVelocity,
      shock m F → ContDiff ℝ ∞ F ∧ Bounds F m C A δ := by
  let b := sonic.liftMoments
  obtain ⟨a,_,d₀,hd,K,hK,hu⟩ := unweighted b sonic.lift_apply hM
  obtain ⟨δ,hδ,H,hH,hw⟩ := weighted_end b sonic.lift_apply hM
  obtain ⟨C,hC,A,hA,h⟩ := factorial_bounds b hd hK hH hδ
  refine ⟨C,hC,A,hA,δ,hδ,?_⟩
  intro m hm F hF
  obtain ⟨k,hk,hs⟩ := qualitative hm.1 hF
  obtain ⟨h₀,hstep⟩ := hu m hm F hF hs.1
  have hr : Recovers b m F d₀ K :=
    ⟨Control a m F,fun _ _ _ hctrl hle => hctrl.mono hle,h₀,hstep⟩
  exact ⟨hs.1,h m hm.1 F hF ⟨k,hk,hs⟩ hr (hw m hm F hF)⟩

/-- The same estimate in the original physical variables. -/
theorem pointwise {F : Shock.Path} {m C A δ : ℝ} (hs : ContDiff ℝ ∞ F)
    (h : Bounds F m C A δ) (n : ℕ) (hn : 0 < n) (x : ℝ) (v : HardSpheres.V) :
    HardSpheres.W v * |iteratedDeriv n (fun y => Shock.phys (F y) v) x| ≤
      C * n.factorial * (A * (m - 1)) ^ n * (m - 1) *
        Real.exp (-(δ * (m - 1) * |x|)) := by
  have he : (fun y => Shock.phys (F y) v) = physAt v ∘ F :=
    funext fun y => (physAt_apply v (F y)).symm
  rw [he,iter_clm (physAt v) hs.contDiffAt,physAt_apply]
  exact (Shock.phys_bound _ _).trans (h n hn x)

end Shock.Fredholm.Gevrey
