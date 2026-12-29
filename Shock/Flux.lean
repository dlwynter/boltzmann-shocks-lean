import Shock.MaxwellFlux
import Shock.Balance

noncomputable section
open MeasureTheory Filter Topology Set HardSpheres
namespace Shock
variable {T : ℝ}

theorem Signed.fluxes {m : ℝ} {F : Path} (hf : Signed m F) (x : ℝ) :
    Fluxes m (F x) := by
  refine ⟨?_,fun i => ?_,?_⟩
  · rw [hf.flux_eq invariant_mass,left,maxwell_mass_flux,one_mul]
  · rw [hf.flux_eq (invariant_coord i),left,maxwell_momentum_flux,one_mul]
  · rw [hf.flux_eq invariant_energy,left,maxwell_energy_flux,one_mul,mul_one]

theorem LocalLimit.fluxes {m : ℕ → ℝ} {b : ℝ} {F : ℕ → Path} {G : Path}
    (hl : LocalLimit F G) (hf : ∀ n, Signed (m n) (F n)) (hb : Tendsto m atTop (𝓝 b)) (x : ℝ) :
    Fluxes b (G x) := by
  have h (φ : V → ℝ) (hφ : Invariant φ) : flux φ (G x) = flux φ (left b) := by
    have hc := hφ.toCubic.flux_continuous
    exact tendsto_nhds_unique ((hc.tendsto _).comp (hl.point x))
      ((((hc.comp continuous_left).tendsto _).comp hb).congr'
        (Eventually.of_forall fun n => ((hf n).flux_eq hφ x).symm))
  refine ⟨?_,fun i => ?_,?_⟩
  · rw [h _ invariant_mass,left,maxwell_mass_flux,one_mul]
  · rw [h _ (invariant_coord i),left,maxwell_momentum_flux,one_mul]
  · rw [h _ invariant_energy,left,maxwell_energy_flux,one_mul,mul_one]

end Shock
