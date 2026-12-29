import Shock.PlainProfile
import OAI.MathematicalPhysics.Boltzmann.Collision.SphereIsometryMeasure

/-! Isometry covariance of the physical equation and invariance from phased uniqueness. -/
noncomputable section
open MeasureTheory
open OAI.BoltzmannNonuniqueness (sphereIsometry sphereIsometry_measurePreserving)
open scoped RealInnerProductSpace
namespace HardSphereShock
set_option backward.isDefEq.respectTransparency false

variable (R : V ≃ₗᵢ[ℝ] V)

theorem Q_isometry (g : V → ℝ) (v : V) : Q g (R v) = Q (fun w => g (R w)) v := by
  have hf : frequency g (R v) = frequency (fun w => g (R w)) v := by
    unfold frequency
    rw [← R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding]
    simp_rw [← map_sub, R.norm_map]
  rw [Q, Q, hf]
  congr 1
  let e := R.toHomeomorph.toMeasurableEquiv.prodCongr (sphereIsometry R)
  have hm : MeasurePreserving e ((volume : Measure V).prod sphereArea)
      ((volume : Measure V).prod sphereArea) :=
    by
      have h := R.measurePreserving.prod (sphereIsometry_measurePreserving R)
      exact h
  unfold gain
  rw [← hm.integral_comp']
  apply integral_congr_ae
  filter_upwards [] with p
  have hω : ((e p).2 : V) = R p.2 := rfl
  have hx : (e p).1 = R p.1 := rfl
  simp only [rate, collisionKernel, scatterLeft, scatterRight, normalComponent,
    hω, hx, ← map_sub, R.inner_map_map, ← map_smul, ← map_add]

variable {m : ℝ} {F : ℝ → V → ℝ}

theorem Phase.isometry (hp : Phase m F) : Phase m (fun x v => F x (R v)) := by
  have hd := R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding (F 0)
  exact hd.trans hp

theorem IsProfile.isometry (hf : IsProfile m F) (hr : R (axis 1) = axis 1) :
    IsProfile m (fun x v => F x (R v)) := by
  have hw (v : V) : W (R v) = W v := by rw [W,E,R.norm_map]; rfl
  have ha (v : V) : axial (R v) = axial v := by
    have h := R.inner_map_map (axis 1) v
    rw [hr] at h
    simpa [axis,axial,EuclideanSpace.inner_single_left] using h
  have hu (u : ℝ) : R (axis u) = axis u := by
    have he : axis u = u • axis 1 := by
      ext i
      by_cases hi : i = Fin.last 2 <;> simp [axis,hi]
    rw [he, R.map_smul, hr]
  have hm (ρ u T : ℝ) (v : V) : maxwellian ρ u T (R v) = maxwellian ρ u T v := by
    have he : ‖R v - axis u‖ = ‖v - axis u‖ := by rw [← hu u, ← map_sub, R.norm_map, hu]
    rw [maxwellian, he]; rfl
  refine ⟨?_,?_,?_,?_,fun x v => hf.nonneg x (R v),?_⟩
  · intro x
    refine ⟨(hf.weighted x).1.comp R.continuous,?_⟩
    intro ε hε
    obtain ⟨r,hr',h⟩ := (hf.weighted x).2 _ hε
    refine ⟨r,hr',fun v hv => ?_⟩
    simpa only [hw] using h (R v) (by rwa [R.norm_map])
  · intro x ε hε
    obtain ⟨δ,hδ,h⟩ := hf.cont_x x ε hε
    refine ⟨δ,hδ,fun y hy v => ?_⟩
    simpa only [hw] using h y hy (R v)
  · intro ε hε
    obtain ⟨r,h⟩ := hf.left_limit ε hε
    refine ⟨r,fun x hx v => ?_⟩
    simpa only [hw,upstreamState,hm] using h x hx (R v)
  · intro ε hε
    obtain ⟨r,h⟩ := hf.right_limit ε hε
    refine ⟨r,fun x hx v => ?_⟩
    simpa only [hw,downstreamState,hm] using h x hx (R v)
  · intro x y hxy v
    simpa only [ha,Q_isometry] using hf.equation x y hxy (R v)

theorem invariant_of_unique (hf : IsProfile m F) (hp : Phase m F)
    (h : ∀ G, IsProfile m G → Phase m G → G = F) : AxisInvariant F := by
  intro R hr x v
  exact congrFun (congrFun (h _ (hf.isometry R hr) (hp.isometry R)) x) v

end HardSphereShock
