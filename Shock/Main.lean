import Shock.Fredholm.Translation
import Shock.Assembly

/-! Physical existence and exhaustive uniqueness on the common path space. -/
noncomputable section
open Filter Topology Set MeasureTheory
open HardSpheres (V axial velocityQ)
set_option backward.isDefEq.respectTransparency false

namespace Shock.Fredholm

/-- Physical existence for each supersonic Mach number, with all inputs discharged. -/
theorem physical_existence {m : ℝ} (hm : 1 < m) :
    ∃ F : BVelocity,
      Tendsto F atBot (𝓝 (upstream m).M) ∧ Tendsto F atTop (𝓝 (downstream m hm.le).M) ∧
      (∀ (x y : ℝ) (v : V), axial v * (physical (F y) v - physical (F x) v) =
        ∫ t in x..y, velocityQ (physical (F t)) v) ∧
      (∫ v, physical (F 0) v) = (1 + downstreamDensity m)/2 ∧
      (∀ x v, 0 < physical (F x) v) ∧
      (∀ x, flux (F x) = flux (upstream m).M) ∧ stationary F :=
  arbitrary_amplitude Shock.Assembly.slab_compact Shock.Assembly.sonic_limit_full hm

/-- Exhaustiveness only in the weak-shock regime, in the full velocity space. -/
theorem weak_exhaustive :
    ∀ᶠ m in weakMach, ∃ F : BVelocity, shock m F ∧ ∀ G : BVelocity,
      Tendsto G atBot (𝓝 (upstream m).M) → Tendsto G atTop (𝓝 (rightGas m).M) →
      stationary G → (∀ x, Nonnegative (G x)) → ∃! s : ℝ, translateProfile G s = F :=
  exhaustive_translates Shock.Assembly.sonic_limit_full

end Shock.Fredholm

namespace Shock

/-- Existence in the full compactness class. -/
theorem strong_shock {m : ℝ} (hm : 1 < m) :
    ∃ F : Path, Profile m F ∧ Phase m F ∧ (∀ x v, 0 < phys (F x) v) ∧
      ∀ x, Fluxes m (F x) := by
  obtain ⟨F, hl, hr, he, hc, hpos, _, _⟩ := Fredholm.physical_existence hm
  have hf := (Fredholm.shock_iff hm F).mpr ⟨hl, hr, he, hc, fun x v => (hpos x v).le⟩
  obtain ⟨h, hp⟩ := Assembly.of_shock hm hf
  exact ⟨F, h, hp, hpos, h.toSigned.fluxes⟩

theorem translate_eq (F : Path) (s : ℝ) : translate F s = Fredholm.translateProfile F s := by
  apply BoundedContinuousFunction.ext
  intro x
  change F (s+x) = F (x+s)
  rw [add_comm]

/-- On an interval immediately above Mach one there is a unique phased
profile, and each profile admits exactly one translation to it. -/
theorem weak_profile_uniqueness :
    ∃ b : ℝ, 1 < b ∧ ∀ m ∈ Ioo 1 b, ∃ F : Path, Profile m F ∧ Phase m F ∧
      (∀ G : Path, Profile m G → Phase m G → G = F) ∧
      ∀ G : Path, Profile m G → ∃! s : ℝ, translate G s = F := by
  have hu := Fredholm.exhaustive_weak Assembly.sonic_limit_full
    Fredholm.sonic.liftMoments Fredholm.sonic.lift_apply
  obtain ⟨b, hb, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (Fredholm.weak_exhaustive.and hu)
  refine ⟨b, hb, ?_⟩
  intro m hm
  obtain ⟨⟨F, hf, hshift⟩, H, _, _, _, huniq⟩ := h hm
  obtain ⟨hp, hc⟩ := Assembly.of_shock hm.1 hf
  refine ⟨F, hp, hc, ?_, ?_⟩
  · intro G hg hphase
    exact (huniq _ (Assembly.to_shock hm.1 hg hphase)).trans (huniq F hf).symm
  · intro G hg
    obtain ⟨hl, hr, hs, hn⟩ := Assembly.profile_data hm.1 hg
    rw [← Fredholm.rightGas_eq hm.1.le] at hr
    obtain ⟨s, he, hsole⟩ := hshift G hl hr hs hn
    exact ⟨s, (translate_eq G s).trans he,
      fun t ht => hsole t ((translate_eq G t).symm.trans ht)⟩

end Shock
