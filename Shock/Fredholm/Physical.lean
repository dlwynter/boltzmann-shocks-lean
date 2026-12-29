import Shock.Fredholm.Interface

/-! The physical form of the full-space continuation theorem. -/
noncomputable section
open Filter Topology MeasureTheory
open HardSpheres (V axial E velocityQ)
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

/-- Existence at every prescribed Mach number above one, conditional on
the two companion compactness statements. -/
theorem arbitrary_amplitude (hc : SlabCompact) (hs : SonicLimit) {m : ℝ} (hm : 1 < m) :
    ∃ F : BVelocity,
      Tendsto F atBot (𝓝 (upstream m).M) ∧ Tendsto F atTop (𝓝 (downstream m hm.le).M) ∧
      (∀ (x y : ℝ) (v : V), axial v * (physical (F y) v - physical (F x) v) =
        ∫ t in x..y, velocityQ (physical (F t)) v) ∧
      (∫ v, physical (F 0) v) = (1 + downstreamDensity m)/2 ∧
      (∀ x v, 0 < physical (F x) v) ∧
      (∀ x, flux (F x) = flux (upstream m).M) ∧ stationary F := by
  obtain ⟨F,hF,hp⟩ := global_existence (deviationCompact_iff.mpr hc) hs hm
  obtain ⟨hl,hr,he,hc',_⟩ := (shock_iff hm F).mp hF
  exact ⟨F,hl,hr,he,hc',hp,
    stationary_flux hF.1.2.2.1 hl,hF.1.2.2.1⟩

end Shock.Fredholm
