import Shock.Fredholm.QuadraticFlux

/-! Vanishing of the continuous collision jump and constancy in space. -/
noncomputable section
open MeasureTheory Filter Topology HardSpheres
open OAI.BoltzmannNonuniqueness (scatterLeft scatterRight scatterPair normalComponent collisionKernel)
open scoped RealInnerProductSpace
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

theorem transport_injective : Function.Injective transport := by
  intro f k he
  apply physical_ext
  have h₁ (w : V) (hw : axial w ≠ 0) : physical f w = physical k w := by
    apply mul_left_cancel₀ hw
    rw [← transport_physical,← transport_physical,he]
  intro v
  by_cases hv : axial v = 0
  · let z := fun t : ℝ => v + t • normal
    have ht : Tendsto z (𝓝[≠] 0) (𝓝 v) := by
      have hh : Continuous z := by unfold z; fun_prop
      simpa [z] using (hh.continuousWithinAt (x := 0) (s := {(0:ℝ)}ᶜ)).tendsto
    refine tendsto_nhds_unique_of_eventuallyEq ((physical_cont f).continuousAt.tendsto.comp ht)
      ((physical_cont k).continuousAt.tendsto.comp ht) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht'
    apply h₁
    rw [← inner_normal]
    simp only [z,inner_add_right,real_inner_smul_right,inner_normal,hv,axial_normal,zero_add,mul_one]
    exact ht'
  exact h₁ v hv

namespace Gas
variable (m : Gas)

lemma jump_eq (f : Velocity) (z : Event) :
    jump (m.test f) z = m.pair z *
      (m.ratio f (rev z).1.1 + m.ratio f (rev z).1.2 - (m.ratio f z.1.1 + m.ratio f z.1.2)) := by
  simp only [jump,test,pair_swap,pair_rev]
  change _ + m.pair z * m.ratio f (rev z).1.2 - _ - m.pair z * m.ratio f z.1.2 = _
  ring

lemma invariant_jump {f : Velocity} (h : Invariant (m.ratio f)) (z : Event) :
    jump (m.test f) z = 0 := by
  rw [jump_eq,show m.ratio f (rev z).1.1 + m.ratio f (rev z).1.2 = _ from
    h z.1.1 z.1.2 z.2,sub_self,mul_zero]

theorem L_zero_of_invariant {f : Velocity} (h : Invariant (m.ratio f)) : L m.M f = 0 := by
  apply source_ext
  intro v
  rw [L_integral]
  simp_rw [m.invariant_jump h,mul_zero,zero_mul,integral_zero]
  exact (zero_div _).symm

variable {m} {C : ℝ} {f : Velocity}

lemma Controlled.zero_weighted_jump (h : m.Controlled C f) (hd : m.D f f = 0) (z : Event) :
    m.weight z = 0 ∨ jump (m.test f) z = 0 := by
  let _ := event_support
  obtain ⟨hi,he⟩ := h.dissipation h
  rw [hd,mul_zero] at he
  have hc : Continuous (fun z => m.weight z * jump (m.test f) z * jump (m.test f) z) := by
    fun_prop
  have hn (y : Event) : 0 ≤ m.weight y * jump (m.test f) y * jump (m.test f) y := by
    rw [mul_assoc,← sq]
    exact mul_nonneg (m.weight_nn y) (sq_nonneg _)
  by_contra! hh
  exact (integral_pos_of_integrable_nonneg_nonzero hc hi hn
    (mul_ne_zero (mul_ne_zero hh.1 hh.2) hh.2)).ne he.symm

theorem Controlled.invariant (h : m.Controlled C f) (hd : m.D f f = 0) :
    Invariant (m.ratio f) := by
  intro v w n
  let z : Event := ((v,w),n)
  rcases h.zero_weighted_jump hd z with hw|hj
  · have hi := (mul_eq_zero.mp hw).resolve_right (pow_ne_zero 2 (mul_pos m.pos (m.pair_pos z)).ne')
    change |normalComponent v w n| / (2 * Real.pi) = 0 at hi
    have hh := abs_eq_zero.mp ((div_eq_zero_iff.mp hi).resolve_right (by positivity))
    simp [scatterLeft,scatterRight,hh]
  rw [jump_eq] at hj
  exact sub_eq_zero.mp ((mul_eq_zero.mp hj).resolve_left (m.pair_pos z).ne')

lemma Solution.invariant {h : BVelocity} (he : m.Solution h) (x : ℝ) : Invariant (m.ratio (h x)) := by
  obtain ⟨N,hN⟩ := he.control
  exact (hN x).invariant (he.zero_dissipation x)

theorem Solution.constant {h : BVelocity} (he : m.Solution h) (x y : ℝ) : h x = h y := by
  apply transport_injective
  apply constant_of_zero_derivative (f := fun t => transport (h t)) _ x y
  intro t
  have hd := he t
  rw [m.L_zero_of_invariant (he.invariant t)] at hd
  exact hd

theorem kernel_invariant (m : Gas) (f : Velocity) : L m.M f = 0 ↔ Invariant (m.ratio f) := by
  refine ⟨fun h => ?_,m.L_zero_of_invariant⟩
  let u : BVelocity := BoundedContinuousFunction.const ℝ f
  have he : m.Solution u := by
    intro t
    change HasDerivAt (fun _ => transport f) (L m.M f) t
    rw [h]
    exact hasDerivAt_const t (transport f)
  exact he.invariant 0

end Gas
end Shock.Fredholm
