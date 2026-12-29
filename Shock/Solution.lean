import Shock.Main
import Shock.Isometry
import Shock.Spatial
import Shock.Gevrey.Analytic
import Shock.Gevrey.Uniform

/-! The main theorems in the approved plain-function formulation. -/
noncomputable section
open Set
namespace HardSphereShock

lemma physicalPath_injective : Function.Injective physicalPath := by
  intro F G h
  apply BoundedContinuousFunction.ext
  intro x
  exact Shock.phys_ext (fun v => congrFun (congrFun h x) v)

lemma physicalPath_translate (G : Shock.Path) (s : ℝ) :
    physicalPath (Shock.translate G s) = fun x v => physicalPath G (x + s) v := by
  funext x v
  change Shock.phys (G (s+x)) v = Shock.phys (G (x+s)) v
  rw [add_comm]

theorem existence {m : ℝ} (hm : 1 < m) :
    ∃ F : ℝ → V → ℝ, IsProfile m F ∧ Phase m F ∧ (∀ x v, 0 < F x v) ∧
      ∀ x, Fluxes m (F x) := by
  obtain ⟨F,hf,hp,hpos,hflux⟩ := Shock.strong_shock hm
  exact ⟨physicalPath F,of_internal hf,hp,hpos,hflux⟩

theorem weak_uniqueness :
    ∃ b : ℝ, 1 < b ∧ ∀ m ∈ Ioo 1 b, ∃ F : ℝ → V → ℝ,
      IsProfile m F ∧ Phase m F ∧ AxisInvariant F ∧
      (∀ G : ℝ → V → ℝ, IsProfile m G → Phase m G → G = F) ∧
      ∀ G : ℝ → V → ℝ, IsProfile m G → ∃! s : ℝ, (fun x v => G (x + s) v) = F := by
  obtain ⟨b,hb,h⟩ := Shock.weak_profile_uniqueness
  refine ⟨b,hb,?_⟩
  intro m hm
  obtain ⟨F,hf,hp,hu,ht⟩ := h m hm
  have uniq : ∀ G, IsProfile m G → Phase m G → G = physicalPath F := by
    intro G hg hc
    obtain ⟨d,hd,rfl⟩ := hg.to_internal
    exact congrArg physicalPath (hu _ hd hc)
  refine ⟨physicalPath F,of_internal hf,hp,invariant_of_unique (of_internal hf) hp uniq,uniq,?_⟩
  intro G hg
  obtain ⟨d,hd,rfl⟩ := hg.to_internal
  obtain ⟨s,hs,hs'⟩ := ht _ hd
  refine ⟨s,?_,fun t h' => hs' t (physicalPath_injective ?_)⟩
  · exact (physicalPath_translate _ s).symm.trans (congrArg physicalPath hs)
  · rw [physicalPath_translate]
    exact h'

open scoped ContDiff

/-! ## Exponential localization and spatial regularity -/

theorem exponential_localization {M : ℝ} (hM : 1 < M) :
    ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ m ∈ Ioc 1 M, ∀ F : ℝ → V → ℝ,
      IsProfile m F → Phase m F → ∀ (x : ℝ) (v : V),
        (x ≤ 0 → W v * |F x v - upstreamState m v| ≤
          C * (m - 1) * Real.exp (-(δ * (m - 1) * |x|))) ∧
        (0 ≤ x → W v * |F x v - downstreamState m v| ≤
          C * (m - 1) * Real.exp (-(δ * (m - 1) * |x|))) := by
  obtain ⟨C,hC,δ,hδ,h⟩ := Shock.exponential_localization hM
  refine ⟨C,hC,δ,hδ,fun m hm F hf hp x v => ?_⟩
  obtain ⟨d,hd,rfl⟩ := hf.to_internal
  obtain ⟨hl,hr⟩ := h m hm _ hd hp x
  rw [upstream_eq,downstream_eq]
  unfold physicalPath
  rw [← Shock.phys_sub,← Shock.phys_sub]
  exact ⟨fun hx => (Shock.phys_bound _ v).trans (hl hx),
    fun hx => (Shock.phys_bound _ v).trans (hr hx)⟩

theorem classical_solution {M : ℝ} (hM : 1 < M) :
    ∀ m ∈ Ioc 1 M, ∀ F : ℝ → V → ℝ, IsProfile m F → Phase m F →
      (∀ v : V, ContDiff ℝ ∞ (fun x => F x v)) ∧
      ∀ (x : ℝ) (v : V), axial v * deriv (fun y => F y v) x = Q (F x) v := by
  obtain ⟨_,_,h⟩ := SpatialRegularity.spatial_regularity hM
  intro m hm F hf hp
  have hs (v : V) : ContDiff ℝ ∞ (fun x => F x v) := by
    obtain ⟨d,hd,rfl⟩ := hf.to_internal
    exact ((h m hm _ hd hp).physical v).1
  refine ⟨hs,?_⟩
  -- Differentiate the balance law with the normal velocity still on the left.
  intro x v
  have hc := (source_regular hf.weighted hf.cont_x v).1
  have hi := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (x-1) x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hd := ((hs v).differentiable (by simp) x).hasDerivAt
  apply ((hd.sub_const (F (x-1) v)).const_mul (axial v)).unique
  refine hi.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds (show x-1 < x by linarith)] with y hy
  exact hf.equation (x-1) y hy v

theorem derivative_decay {M : ℝ} (hM : 1 < M) :
    ∃ δ > (0 : ℝ), ∀ m ∈ Ioc 1 M, ∀ F : ℝ → V → ℝ,
      IsProfile m F → Phase m F → ∀ n : ℕ, 1 ≤ n → ∃ C > (0 : ℝ),
        ∀ (x : ℝ) (v : V), W v * |iteratedDeriv n (fun y => F y v) x| ≤
          C * Real.exp (-(δ * (m - 1) * |x|)) := by
  obtain ⟨δ,hδ,h⟩ := SpatialRegularity.spatial_regularity hM
  refine ⟨δ,hδ,fun m hm F hf hp n hn => ?_⟩
  obtain ⟨d,hd,rfl⟩ := hf.to_internal
  exact (h m hm _ hd hp).pointwise n hn

/-! ## Uniform Gevrey decay and spatial analyticity -/

theorem gevrey_decay {M : ℝ} (hM : 1 < M) :
    ∃ C > (0:ℝ), ∃ A > (0:ℝ), ∃ δ > (0:ℝ), ∀ m ∈ Ioc 1 M, ∀ F : ℝ → V → ℝ,
      IsProfile m F → Phase m F → ∀ n : ℕ, 1 ≤ n → ∀ (x : ℝ) (v : V),
        W v * |iteratedDeriv n (fun y => F y v) x| ≤
          C * n.factorial * (A * (m - 1)) ^ n * (m - 1) *
            Real.exp (-(δ * (m - 1) * |x|)) := by
  obtain ⟨C,hC,A,hA,δ,hδ,h⟩ := Shock.Fredholm.Gevrey.uniform_bounds hM
  refine ⟨C,hC,A,hA,δ,hδ,fun m hm F hf hp n hn x v => ?_⟩
  obtain ⟨d,hd,rfl⟩ := hf.to_internal
  obtain ⟨hs,hb⟩ := h m hm (Shock.reconstruct m d) (Shock.Assembly.to_shock hm.1 hd hp)
  exact Shock.Fredholm.Gevrey.pointwise hs hb n hn x v

theorem analytic_profile {m : ℝ} (hm : 1 < m) :
    ∀ F : ℝ → V → ℝ, IsProfile m F → Phase m F →
      ∀ v : V, AnalyticOnNhd ℝ (fun x => F x v) Set.univ := by
  intro F hf hp v
  obtain ⟨d,hd,rfl⟩ := hf.to_internal
  exact Shock.Fredholm.Gevrey.analytic_physical hm hd hp v

end HardSphereShock
