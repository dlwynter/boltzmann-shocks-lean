import OAI.MathematicalPhysics.Boltzmann.Model
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-! Velocity and angular measures for hard spheres. The auxiliary unit circle
has total volume one. It allows the collision identities for product measures
to be applied to functions that depend only on velocity. -/

noncomputable section
open MeasureTheory Set
namespace HardSpheres

abbrev V := OAI.BoltzmannNonuniqueness.Velocity
abbrev S := OAI.BoltzmannNonuniqueness.Sphere
abbrev X := AddCircle (1 : ℝ)
abbrev Z := X × V
abbrev Slice := Z → ℝ

def phaseVol : Measure Z := (volume : Measure X).prod (volume : Measure V)
def pairVol : Measure (V × S) :=
  (volume : Measure V).prod OAI.BoltzmannNonuniqueness.sphereArea

def axial (v : V) : ℝ := v (Fin.last 2)

def E (v : V) : ℝ := 1 + ‖v‖ ^ 2
def W (v : V) : ℝ := E v ^ 4

def rate (v : V) (p : V × S) : ℝ :=
  OAI.BoltzmannNonuniqueness.collisionKernel v p.1 p.2 / (2 * Real.pi)

def gainTerm (g : V → ℝ) (v : V) (p : V × S) : ℝ :=
  rate v p * g (OAI.BoltzmannNonuniqueness.scatterLeft v p.1 p.2) *
    g (OAI.BoltzmannNonuniqueness.scatterRight v p.1 p.2)

def lossTerm (g : V → ℝ) (v : V) (p : V × S) : ℝ := rate v p * g v * g p.1

def fiber (g : Slice) (x : X) : V → ℝ := fun v => g (x,v)
def gain (g : Slice) (z : Z) : ℝ := ∫ p, gainTerm (fiber g z.1) z.2 p ∂pairVol
def loss (g : Slice) (z : Z) : ℝ := ∫ p, lossTerm (fiber g z.1) z.2 p ∂pairVol

def fluxTerm (g : V → ℝ) (v w : V) : ℝ :=
  if (1 / 256 : ℝ) ^ 2 * E v ≤ E w then |axial w - axial v| * g w else 0

end HardSpheres
