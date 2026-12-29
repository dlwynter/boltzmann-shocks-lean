import Shock.Fredholm.Slab
import Shock.Theorem

/-! Identify the end states and compactness conclusions on the common path space. -/
noncomputable section
open Filter Topology Set MeasureTheory
open HardSpheres (V axial E velocityQ maxwell8)
set_option backward.isDefEq.respectTransparency false

namespace Shock.Assembly

theorem axis_eq (u : ℝ) : axis u = u • Fredholm.normal := by
  change axis u = u • axis 1
  ext i
  by_cases h : i = Fin.last 2 <;> simp [axis, h]

theorem maxwell_eq (ρ u T : ℝ) (hρ : 0 < ρ) (hT : 0 < T) :
    (maxwell ρ u T hT) = (Fredholm.normalizedGas ρ u T hρ hT).M := by
  apply Fredholm.physical_ext
  intro v
  change phys (maxwell ρ u T hT) v = _
  rw [maxwell, phys_gaussian, Fredholm.Gas.M_apply]
  simp only [amplitude, one_div, axis_eq, Fredholm.Gas.μ, maxwell8,
    Fredholm.Gas.center, Fredholm.normalizedGas]

theorem compression_eq {m : ℝ} (hm : 1 ≤ m) :
    compression m = Fredholm.downstreamDensity m := by
  simp only [compression, max_eq_right hm, Fredholm.downstreamDensity]

theorem left_eq {m : ℝ} (hm : 1 ≤ m) :
    (left m) = (Fredholm.upstream m).M := by
  rw [left, maxwell_eq _ _ _ one_pos one_pos]
  simp only [speed, max_eq_right hm, Fredholm.upstream, Fredholm.sonicSpeed]

theorem right_eq {m : ℝ} (hm : 1 ≤ m) :
    (right m) = (Fredholm.downstream m hm).M := by
  have hpos : 0 < m := zero_lt_one.trans_le hm
  have hu : speed m / compression m = Fredholm.downstreamSpeed Fredholm.sonicSpeed m := by
    simp only [speed, compression, max_eq_right hm, Fredholm.downstreamSpeed, Fredholm.sonicSpeed]
    field_simp
  have ht : temperature m = Fredholm.downstreamTemp m := by
    simp only [temperature, max_eq_right hm, Fredholm.downstreamTemp]
  rw [right, maxwell_eq _ _ _ (compression_pos m) (temperature_pos m)]
  apply Fredholm.physical_ext
  intro v
  rw [Fredholm.Gas.M_apply, Fredholm.Gas.M_apply]
  simp only [Fredholm.Gas.μ, Fredholm.Gas.center, Fredholm.downstream, Fredholm.normalizedGas]
  rw [hu, compression_eq hm, ht]

/-- The ordered equation gives the strong transport derivative even before
centering. This also applies to the competitors in the uniqueness theorem. -/
theorem profile_data {m : ℝ} (hm : 1 < m) {F : Path} (h : Profile m F) :
    Tendsto F atBot (𝓝 (Fredholm.upstream m).M) ∧
    Tendsto F atTop (𝓝 (Fredholm.downstream m hm.le).M) ∧
    Fredholm.stationary F ∧ ∀ x, Fredholm.Nonnegative (F x) := by
  rw [← left_eq hm.le, ← right_eq hm.le]
  exact ⟨h.upstream, h.downstream, (Fredholm.stationary_iff_ordered _).mpr h.balance, h.nonneg⟩

theorem to_shock {m : ℝ} (hm : 1 < m) {F : Path}
    (h : Profile m F) (hp : Phase m F) : Fredholm.shock m F := by
  obtain ⟨hl, hr, hs, hn⟩ := profile_data hm h
  apply (Fredholm.shock_iff hm _).mpr
  refine ⟨hl, hr, (Fredholm.stationary_iff_integrated _).mp hs, ?_, hn⟩
  rw [← compression_eq hm.le]
  exact hp

theorem of_shock {m : ℝ} (hm : 1 < m) {F : Fredholm.BVelocity}
    (h : Fredholm.shock m F) : Profile m F ∧ Phase m F := by
  obtain ⟨hl, hr, _, hp, hn⟩ := (Fredholm.shock_iff hm F).mp h
  have hs : Fredholm.stationary F := h.1.2.2.1
  have he : Equation F := by
    refine ⟨(Fredholm.stationary_iff_ordered F).mp hs, ?_⟩
    intro x v hv
    exact Fredholm.stationary_grazing hs x hv
  rw [← left_eq hm.le] at hl
  rw [← right_eq hm.le] at hr
  rw [← compression_eq hm.le] at hp
  exact ⟨⟨⟨he, hl, hr⟩, hn⟩, hp⟩

theorem shock_iff_profile {m : ℝ} (hm : 1 < m) (F : Fredholm.BVelocity) :
    Fredholm.shock m F ↔ Profile m F ∧ Phase m F := by
  refine ⟨of_shock hm, ?_⟩
  rintro ⟨h, hp⟩
  exact to_shock hm h hp

def sendProfile (p : ℝ × Deviation) : ℝ × Fredholm.BVelocity :=
  (p.1, reconstruct p.1 p.2)

theorem send_continuous : Continuous sendProfile :=
  continuous_fst.prodMk continuous_reconstruct

/-- Recover a deviation for every centered shock, so the image contains
the full slab even though the two constructions use different references. -/
theorem slab_image (a b : ℝ) (ha : 1 < a) :
    sendProfile '' (phasedProfiles b ∩ {p : ℝ × Deviation | a ≤ p.1}) =
      Fredholm.profileSlab a b := by
  ext z
  constructor
  · rintro ⟨p, ⟨⟨hm, hf, hp⟩, hlow⟩, rfl⟩
    have h : a ≤ p.1 := hlow
    exact ⟨⟨h, hm.2⟩, to_shock (ha.trans_le h) hf hp⟩
  · rintro ⟨hm, hf⟩
    have h : 1 < z.1 := ha.trans_le hm.1
    obtain ⟨hp, hc⟩ := of_shock h hf
    obtain ⟨d, hd⟩ := hp.toSigned.deviation
    refine ⟨(z.1, d), ⟨⟨⟨h.le, hm.2⟩, ?_, ?_⟩, hm.1⟩, ?_⟩
    · change Profile z.1 (reconstruct z.1 d)
      rw [hd]
      exact hp
    · change Phase z.1 (reconstruct z.1 d)
      rw [hd]
      exact hc
    · exact Prod.ext rfl hd

theorem slab_compact : Fredholm.SlabCompact := by
  intro a b ha _
  rw [← slab_image a b ha]
  have hc : IsClosed {p : ℝ × Deviation | a ≤ p.1} := isClosed_le continuous_const continuous_fst
  exact ((isCompact_phased_profiles b).inter_right hc).image send_continuous

/-- A convergent Mach sequence lies in one bounded interval. The companion
limit on that interval is uniform over the whole spatial line. -/
theorem sonic_limit_full : Fredholm.SonicLimit := by
  apply Fredholm.sonic_iff_sequential.mpr
  intro m F hm ht hf
  obtain ⟨M, hM⟩ := ht.bddAbove_range
  have hb (n : ℕ) : m n ∈ Icc 1 M := ⟨(hm n).le, hM (mem_range_self n)⟩
  have hp (n : ℕ) : Profile (m n) (F n) := (of_shock (hm n) (hf n)).1
  have h := sonic_limit M m F hb hp ht
  have he : BoundedContinuousFunction.const ℝ (left 1) = Fredholm.fixed Fredholm.sonic.M :=
    BoundedContinuousFunction.ext fun _ => left_eq (le_refl 1)
  rwa [he] at h

end Shock.Assembly
