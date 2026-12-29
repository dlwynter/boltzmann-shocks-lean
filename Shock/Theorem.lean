import Shock.ProfileMoments
import Shock.Holder
import Shock.Compact
import Shock.Classify
import Shock.SecondLaw

/-! Uniform estimates and compactness for the entire phased family.
Constants are chosen before the profile or its Mach parameter. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open OAI.BoltzmannNonuniqueness
open scoped RealInnerProductSpace ENNReal
namespace Shock

variable {m B R C T : ℝ} {F : Path}

theorem uniform_weight8 (M : ℝ) : UniformWeight8 M :=
  (uniform_moments M).weight (no_cold_concentration M)

theorem common_tails (M : ℝ) : CommonTails M := (uniform_weight8 M).tails
theorem uniform_holder (M : ℝ) : UniformHolder M := (uniform_weight8 M).holder

theorem local_profile_compactness (M : ℝ) : LocalProfileCompactness M :=
  (uniform_moments M).compactness (uniform_holder M) second_law

theorem isCompact_phased_profiles (M : ℝ) : IsCompact (phasedProfiles M) :=
  (local_profile_compactness M).isCompact_phased_profiles

theorem sonic_limit (M : ℝ) : SonicLimit M := (local_profile_compactness M).sonic_limit
end Shock
