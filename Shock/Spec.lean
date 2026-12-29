import Shock.Ends
import HardSpheres.Direct

/-! Stationary specification. None of the uniform constants or the entropy
inequality are part of the solution class. -/
noncomputable section
open MeasureTheory Filter Topology Set HardSpheres
open scoped ZeroAtInfty ENNReal
open OAI.BoltzmannNonuniqueness
namespace Shock

def Nonnegative (F : Path) := ∀ x v, 0 ≤ phys (F x) v
def Phase (m : ℝ) (F : Path) := density (F 0) = (1 + compression m)/2

structure Equation (F : Path) : Prop where
  balance : ∀ x y : ℝ, x < y → ∀ v : V,
    axial v * (phys (F y) v - phys (F x) v) = ∫ z in x..y, velocityQ (phys (F z)) v
  grazing : ∀ x v, axial v = 0 → velocityQ (phys (F x)) v = 0

structure Signed (m : ℝ) (F : Path) : Prop extends Equation F where
  upstream : Tendsto F atBot (𝓝 (left m))
  downstream : Tendsto F atTop (𝓝 (right m))

structure Profile (m : ℝ) (F : Path) : Prop extends Signed m F where
  nonneg : Nonnegative F

def signedProfiles (M : ℝ) : Set (ℝ × Deviation) :=
  {p | p.1 ∈ Icc 1 M ∧ Signed p.1 (reconstruct p.1 p.2) ∧ Phase p.1 (reconstruct p.1 p.2)}

def phasedProfiles (M : ℝ) : Set (ℝ × Deviation) :=
  {p | p.1 ∈ Icc 1 M ∧ Profile p.1 (reconstruct p.1 p.2) ∧ Phase p.1 (reconstruct p.1 p.2)}

def translate (F : Path) (a : ℝ) : Path :=
  F.compContinuous ⟨fun x => a+x, by fun_prop⟩

def flux (φ : V → ℝ) (g : Y) : ℝ := ∫ v, axial v * φ v * phys g v
def Fluxes (m : ℝ) (g : Y) : Prop :=
  flux (fun _ => 1) g = speed m ∧
  (∀ i : Fin 3, flux (fun v => v i) g = axis (speed m ^ 2 + 1) i) ∧
  flux (fun v => ‖v‖ ^ 2) g = speed m * (speed m ^ 2 + 5)

def entropyFlux (g : Y) :=
  ∫ v, axial v * (phys g v * Real.log (phys g v) - phys g v)

/-- Lower semicontinuous extension on the nonnegative quadrant. -/
def relativeCost (a b : ℝ) : ℝ≥0∞ :=
  if a = b then 0 else if a * b = 0 then ⊤ else ENNReal.ofReal ((a-b) * Real.log (a/b))

def dissipation (g : Y) : ℝ≥0∞ :=
  ∫⁻ v, ∫⁻ p, ENNReal.ofReal (rate v p / 4) *
    relativeCost (phys g v * phys g p.1)
      (phys g (scatterLeft v p.1 p.2) * phys g (scatterRight v p.1 p.2)) ∂pairVol

def EntropyInequality (F : Path) :=
  ∀ x y, x < y →
    entropyFlux (F y) ≤ entropyFlux (F x) ∧
    (∫⁻ z in Icc x y, dissipation (F z)) ≤ ENNReal.ofReal (entropyFlux (F x) - entropyFlux (F y))

def Classified (m : ℝ) (F : Path) :=
  (∀ x, F x = left m) ∨ (∀ x, F x = right m) ∨
    (1 < m ∧ Tendsto F atBot (𝓝 (left m)) ∧ Tendsto F atTop (𝓝 (right m)))

structure Entire (m : ℝ) (F : Path) : Prop extends Equation F where
  nonneg : Nonnegative F
  conserved : ∀ x, Fluxes m (F x)
  entropy : EntropyInequality F
  ends : Classified m F
  rigid : (∀ x, entropyFlux (F x) = entropyFlux (F 0)) →
    (∀ x, F x = left m) ∨ (∀ x, F x = right m)

def UniformMoments (M : ℝ) := ∃ C : ℝ, 0 < C ∧ ∀ m ∈ Icc 1 M, ∀ F, Profile m F →
  ∀ x, moment 1 (F x) ≤ C ∧ moment 4 (F x) ≤ C
def NoColdConcentration (M : ℝ) := ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
  ∀ m ∈ Icc 1 M, ∀ F, Profile m F → ∀ x, density (F x) ∈ Icc c C
def FrequencyBounds (M : ℝ) := ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
  ∀ m ∈ Icc 1 M, ∀ F, Profile m F → ∀ x v,
    frequency8 (phys (F x)) v ∈ Icc (c * bracket v) (C * bracket v)
def UniformWeight8 (M : ℝ) := ∃ C : ℝ, 0 < C ∧ ∀ m ∈ Icc 1 M, ∀ F, Profile m F →
  ∀ x v, W v * phys (F x) v ≤ C
def CommonTails (M : ℝ) := ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
  ∀ m ∈ Icc 1 M, ∀ F, Profile m F → ∀ x v, R ≤ E v → W v * phys (F x) v ≤ ε
def UniformGaussian (M : ℝ) := ∃ α C : ℝ, 0 < α ∧ 0 < C ∧
  ∀ m ∈ Icc 1 M, ∀ F, Profile m F → ∀ x v,
    W v * Real.exp (α * ‖v‖^2) * phys (F x) v ≤ C
def UniformHolder (M : ℝ) := ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 < C ∧
  ∀ m ∈ Icc 1 M, ∀ F, Profile m F → ∀ x y v w, ‖v‖ ≤ R → ‖w‖ ≤ R →
    |phys (F x) v - phys (F y) w| ≤ C * Real.sqrt (|x-y| + ‖v-w‖)
def LocalProfileCompactness (M : ℝ) :=
  ∀ (m : ℕ → ℝ) (F : ℕ → Path) (a : ℕ → ℝ), (∀ n, m n ∈ Icc 1 M) →
    (∀ n, Profile (m n) (F n)) →
    ∃ (i : ℕ → ℕ) (b : ℝ) (G : Path), StrictMono i ∧ b ∈ Icc 1 M ∧
      Tendsto (m ∘ i) atTop (𝓝 b) ∧
      TendstoLocallyUniformly (fun n => ⇑(translate (F (i n)) (a (i n)))) G atTop ∧
      Entire b G
def SonicLimit (M : ℝ) :=
  ∀ (m : ℕ → ℝ) (F : ℕ → Path), (∀ n, m n ∈ Icc 1 M) → (∀ n, Profile (m n) (F n)) →
    Tendsto m atTop (𝓝 1) → Tendsto F atTop (𝓝 (BoundedContinuousFunction.const ℝ (left 1)))
def CompactPhased (M : ℝ) := IsCompact (phasedProfiles M)
def SignedIsolation (M : ℝ) :=
  ∃ U : Set (ℝ × Deviation), IsOpen U ∧ signedProfiles M ∩ U = phasedProfiles M

end Shock
