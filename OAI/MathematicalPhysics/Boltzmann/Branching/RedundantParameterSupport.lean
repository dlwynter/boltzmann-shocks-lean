/- Modified from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache 2.0).
   Only tangentOffset and its supporting imports are retained. The unrelated
   estimates and their Jets.ThermalPointBounds dependency are omitted.
   See vendor/README.md and vendor/LICENSE-OpenAI.txt. -/
import OAI.MathematicalPhysics.Boltzmann.Branching.ChartPointLift
import OAI.MathematicalPhysics.Boltzmann.Branching.RedundantPlaneIntegral
import OAI.MathematicalPhysics.Boltzmann.Compactness.NormalizedKernelAction

namespace OAI

section

/-! # Tangential displacement in the Carleman chart -/

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ENNReal RealInnerProductSpace
open BoltzmannNonuniqueness.VelocityWeight
open BoltzmannNonuniqueness.PlaneChart
open BoltzmannNonuniqueness.TransverseLine
open BoltzmannNonuniqueness.TransverseAverage

namespace BoltzmannNonuniqueness.RedundantPlane

def tangentOffset (v p : Velocity) : ℝ :=
  inner ℝ (quarterTurn (direction (normal v p))) (transverse v)

end BoltzmannNonuniqueness.RedundantPlane

end

end

end OAI
