import Shock.Fredholm.Source
import Shock.Fredholm.Moments
import HardSpheres.WeakForm

/-! Signed mass, normal momentum and energy identities. -/
noncomputable section
open MeasureTheory HardSpheres Filter Topology
open OAI.BoltzmannNonuniqueness.CollisionCompactness
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

lemma weak_collision {φ : V → ℝ} (hc : Continuous φ) (hb : ∀ v, |φ v| ≤ E v)
    (hj : ∀ z : CollisionSpace, collisionJump (fun p : Z => φ p.2) z = 0)
    (f : Velocity) (hf : Nonnegative f) :
    moment φ hc hb (collision f) = 0 := by
  let F : Slice := fun z => physical f z.2
  let ψ : Slice := fun z => φ z.2
  have hm : Measurable F := (physical_cont f).measurable.comp measurable_snd
  have hp (z : Z) : 0 ≤ F z ∧ W z.2 * F z ≤ ‖f‖ := positive_bound hf z.2
  have hψ : Measurable ψ := hc.measurable.comp measurable_snd
  have hφ (z : Z) : |ψ z| ≤ 1 * E z.2 := by rw [one_mul]; exact hb z.2
  have h := (full_test (norm_nonneg f) hm hp hψ hφ).2.2
  have he (z : Z) : fullQ F z = source (collision f) z.2 := by
    rw [source_collision,fullQ_fiber z (integrable_inputs (norm_nonneg f) hm hp z).2]
    rfl
  have hh (z : CollisionSpace) : collisionJump ψ z = 0 := hj z
  rw [phaseVol,integral_prod _ (full_test_integrable (norm_nonneg f) hm hp hψ hφ)] at h
  simp only [hh,zero_mul,integral_zero,zero_div,he,ψ,space_const8] at h
  exact h

theorem moments_collision_nonneg (f : Velocity) (hf : Nonnegative f) :
    moments (collision f) = 0 := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · exact weak_collision (φ := fun _ => 1) continuous_const (by simp [one_le_E])
      (collisionJump_mass (fun _ => 1)) f hf
  · exact weak_collision (φ := axial) (by unfold axial; fun_prop)
      (fun v => (abs_axial_le_norm v).trans (norm_le_E v))
      (collisionJump_momentum (Fin.last 2)) f hf
  · exact weak_collision (φ := fun v => ‖v‖^2) (by fun_prop) (fun v => by
      rw [abs_of_nonneg (sq_nonneg _),E]; linarith) collisionJump_energy f hf

  · exact weak_collision (φ := fun v => v 0) (by fun_prop)
      (fun v => (coord_bound8 v 0).trans (norm_le_E v)) (collisionJump_momentum 0) f hf
  · exact weak_collision (φ := fun v => v 1) (by fun_prop)
      (fun v => (coord_bound8 v 1).trans (norm_le_E v)) (collisionJump_momentum 1) f hf

lemma collision_parallelogram (f g : Velocity) :
    collision (f+(1:ℝ) • g) + collision (f+(-1:ℝ) • g) -
      (2:ℝ) • collision f = (2:ℝ) • collision g := by
  apply source_ext
  intro v
  simp only [source_sub,source_add,source_smul,source_collision,expansion]
  ring

lemma moments_add (f g : Velocity) : moments (f + g) = moments f + moments g := map_add moments f g
lemma moments_sub (f g : Velocity) : moments (f - g) = moments f - moments g := map_sub moments f g
lemma moments_smul (c : ℝ) (f : Velocity) : moments (c • f) = c • moments f := map_smul moments c f

theorem moments_collision (f : Velocity) : moments (collision f) = 0 := by
  have hp : Nonnegative (modulus f + (1:ℝ) • f) := by
    intro v
    rw [physical_add,modulus_apply,physical_smul,one_mul]
    linarith [neg_le_abs (physical f v)]
  have hn : Nonnegative (modulus f + (-1:ℝ) • f) := by
    intro v
    rw [physical_add,modulus_apply,physical_smul,neg_one_mul]
    linarith [le_abs_self (physical f v)]
  have hf : Nonnegative (modulus f) := fun v => (modulus_apply f v).symm ▸ abs_nonneg _
  have h := congrArg moments (collision_parallelogram (modulus f) f)
  rw [moments_sub,moments_add,moments_smul,moments_smul,moments_collision_nonneg _ hp,
    moments_collision_nonneg _ hn,moments_collision_nonneg _ hf,
    add_zero,smul_zero,sub_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left (by norm_num)

theorem moments_L (f h : Velocity) : moments (L f h) = 0 := by
  rw [L_apply,mixedLM_apply,mixed,moments_sub,moments_sub,moments_collision,
    moments_collision,moments_collision,sub_zero,sub_zero]

end Shock.Fredholm
