import Shock.Sanity
import Shock.ProfileMoments

/-! The entire plain class is equivalent to the internal profile class.
In particular none of the a priori estimates requires a symmetry hypothesis. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ZeroAtInfty
namespace HardSphereShock

def physicalPath (G : Shock.Path) (x : ℝ) := Shock.phys (G x)

variable {m : ℝ} {F : ℝ → V → ℝ}

theorem of_internal {G : Shock.Path} (hg : Shock.Profile m G) :
    IsProfile m (physicalPath G) where
  weighted x := weighted_phys _
  cont_x x ε hε := by
    obtain ⟨δ,hδ,hd⟩ := Metric.continuous_iff.mp G.continuous x ε hε
    exact ⟨δ,hδ,fun y hy => (close_iff _ _ _).mpr
      (hd y (by rwa [Real.dist_eq])).le⟩
  left_limit ε hε := by
    rw [upstream_eq]
    obtain ⟨R,hR⟩ := eventually_atBot.1 (Metric.tendsto_nhds.mp hg.upstream ε hε)
    exact ⟨R,fun x hx => (close_iff _ _ _).mpr (hR x hx).le⟩
  right_limit ε hε := by
    rw [downstream_eq]
    obtain ⟨R,hR⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hg.downstream ε hε)
    exact ⟨R,fun x hx => (close_iff _ _ _).mpr (hR x hx).le⟩
  nonneg := hg.nonneg
  equation := hg.balance

theorem IsProfile.to_internal (hf : IsProfile m F) :
    ∃ d : Shock.Deviation, Shock.Profile m (Shock.reconstruct m d) ∧
      physicalPath (Shock.reconstruct m d) = F := by
  let f (x : ℝ) : Shock.Y := (hf.weighted x).pack
  have he (x) : Shock.phys (f x) = F x := (hf.weighted x).unpack
  have hc : Continuous f := continuous_pack hf.weighted hf.cont_x
  have hl : Tendsto f atBot (𝓝 (Shock.left m)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨R,hR⟩ := hf.left_limit _ (half_pos hε)
    filter_upwards [eventually_le_atBot R] with x hx
    refine lt_of_le_of_lt ((close_iff _ _ _).mp ?_) (half_lt_self hε)
    rw [he,← upstream_eq]
    exact hR x hx
  have hr : Tendsto f atTop (𝓝 (Shock.right m)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨R,hR⟩ := hf.right_limit _ (half_pos hε)
    filter_upwards [eventually_ge_atTop R] with x hx
    refine lt_of_le_of_lt ((close_iff _ _ _).mp ?_) (half_lt_self hε)
    rw [he,← downstream_eq]
    exact hR x hx
  let d : Shock.Deviation := {
    toFun := fun x => f x - Shock.reference m x
    continuous_toFun := hc.sub (Shock.reference m).continuous
    zero_at_infty' := by
      rw [cocompact_eq_atBot_atTop,tendsto_sup]
      exact ⟨by simpa using hl.sub (Shock.reference_bot m),
        by simpa using hr.sub (Shock.reference_top m)⟩ }
  let G := Shock.reconstruct m d
  have heq : (G : ℝ → Shock.Y) = f := by
    funext x
    change Shock.reference m x + (f x - Shock.reference m x) = f x
    exact add_sub_cancel _ _
  have hp (x) : Shock.phys (G x) = F x := by rw [heq,he]
  refine ⟨d,?_,funext hp⟩
  show Shock.Profile m G
  exact {
    upstream := heq.symm ▸ hl
    downstream := heq.symm ▸ hr
    nonneg := by intro x v; rw [hp]; exact hf.nonneg _ _
    balance := by
      intro x y hxy v
      simp_rw [hp]
      exact hf.equation x y hxy v
    grazing := by
      intro x v hv
      rw [hp]
      exact grazing hf x v hv }

theorem profile_iff :
    IsProfile m F ↔ ∃ d : Shock.Deviation, Shock.Profile m (Shock.reconstruct m d) ∧
      physicalPath (Shock.reconstruct m d) = F := by
  refine ⟨IsProfile.to_internal,?_⟩
  rintro ⟨d,h,rfl⟩
  exact of_internal h

theorem profile_estimates (M : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ m ∈ Icc 1 M, ∀ F, IsProfile m F →
      ∀ x, density (F x) ∈ Icc (5/8) C ∧
      (∫ v, ‖v‖ * F x v) ≤ C ∧ (∫ v, ‖v‖^4 * F x v) ≤ C ∧
      ∀ v, frequency (F x) v ∈ Icc (c * Real.sqrt (E v)) (C * Real.sqrt (E v)) := by
  obtain ⟨A,hA,ha⟩ := Shock.uniform_moments M
  obtain ⟨_,B,_,hB,hb⟩ := Shock.no_cold_concentration M
  obtain ⟨c,D,hc,hD,hd⟩ := Shock.frequency_bounds M
  refine ⟨c,A+B+D,hc,by positivity,?_⟩
  intro m hm F hf x
  obtain ⟨d,hg,rfl⟩ := hf.to_internal
  have h₁ : A ≤ A+B+D := by linarith
  have h₂ : B ≤ A+B+D := by linarith
  have h₃ : D ≤ A+B+D := by linarith
  have hu := ha m hm _ hg x
  refine ⟨⟨(hg.toSigned.fluxes x).density_floor (hg.nonneg x),
    (hb m hm _ hg x).2.trans h₂⟩,?_,hu.2.trans h₁,fun v =>
      ⟨(hd m hm _ hg x v).1,(hd m hm _ hg x v).2.trans
        (mul_le_mul_of_nonneg_right h₃ (Real.sqrt_nonneg _))⟩⟩
  have he := hu.1.trans h₁
  simp only [Shock.moment,pow_one] at he
  exact he

end HardSphereShock
