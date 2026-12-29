import Shock.Fredholm.Streaming
import Shock.Fredholm.FullLine
import Mathlib.Topology.MetricSpace.Contracting

/-! Full-line inversion. A constant upper bound for normalized loss is
added to both sides. Contract in the path norm and recover the graph
regularity from the equation. -/
noncomputable section
open MeasureTheory Set
open scoped ZeroAtInfty BoundedContinuousFunction NNReal
namespace Shock.Fredholm
open HardSpheres (V)
set_option backward.isDefEq.respectTransparency false

abbrev domainSpace := graph (Y := Velocity) (Z := Velocity) transport
abbrev position := val (Y := Velocity) (Z := Velocity) transport
abbrev derivative := grad (Y := Velocity) (Z := Velocity) transport

theorem graph_pointwise (h k : KineticPath) :
    (h,k) ∈ domainSpace ↔ ∀ x v, HasDerivAt
      (fun t => drift v * coord v (h t)) (coord v (k x)) x := by
  constructor
  · intro he x v
    exact (coord v).hasFDerivAt.comp_hasDerivAt x (he x)
  · intro he
    apply (mem_graph_iff (Y := Velocity) (Z := Velocity) transport (h,k)).mpr
    intro x y
    apply coord_ext
    intro v
    change coord v (transport (h y) - transport (h x)) = coord v (∫ t in x..y, k t)
    refine (map_sub (coord v) _ _).trans (Eq.trans ?_
      (ContinuousLinearMap.intervalIntegral_comp_comm (E := Velocity) (coord v)
        (k.continuous.intervalIntegrable x y)))
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => he t v)
      (((coord v).continuous.comp k.continuous).intervalIntegrable x y)).symm

theorem flight_solution (g : KineticPath) {M : ℝ} (hM : 0 < M) :
    (M⁻¹ • free M⁻¹ g, g - M • (M⁻¹ • free M⁻¹ g)) ∈ domainSpace := by
  rw [smul_inv_smul₀ hM.ne']
  apply (graph_pointwise _ _).mpr
  intro x v
  have hd := flight_deriv ((coord v).continuous.comp g.continuous)
    (fun t => (coord_le _ _).trans (point_le g t)) (drift v * M⁻¹) x
  simp only [ZeroAtInftyContinuousMap.smul_apply,ZeroAtInftyContinuousMap.sub_apply,
    map_smul,map_sub,smul_eq_mul,free_apply, ← mul_assoc]
  exact hd

theorem transport_bound {h g : KineticPath} {M : ℝ} (hM : 0 < M)
    (he : (h,g - M • h) ∈ domainSpace) : ‖h‖ ≤ M⁻¹ * ‖g‖ := by
  refine sup_le (by positivity) fun x => coord_norm_le (by positivity) fun v => ?_
  apply maximum_principle (a := drift v) (ν := fun _ => M)
    (u := fun t => coord v (h t)) (g := fun t => coord v (g t)) hM
    (fun _ => le_rfl) (by positivity) ((coord v).continuous.comp h.continuous)
    (fun t => (coord_le _ _).trans (point_le h t)) _ _ x
  · intro t
    have hd := (graph_pointwise _ _).mp he t v
    simpa only [ZeroAtInftyContinuousMap.sub_apply,ZeroAtInftyContinuousMap.smul_apply,
      map_sub,map_smul,smul_eq_mul] using hd
  · intro t
    rw [mul_inv_cancel_left₀ hM.ne']
    exact (coord_le _ _).trans (point_le g t)

lemma clm_invertible {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (T : X →L[ℝ] Y)
    (hi : Function.Injective T) (hs : Function.Surjective T) : T.IsInvertible :=
  ⟨ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs),rfl⟩

/-- The unknown path is measured in the Y supremum norm throughout the
fixed-point argument. There is no smallness condition in graph norm. -/
theorem perturb_graph {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (G : Submodule ℝ (X × X)) [CompleteSpace G]
    (A : X →L[ℝ] X)
    {M q : ℝ} (hM : 0 < M) (hq : 0 ≤ q) (hlt : q < M)
    (ha : ∀ h, ‖M • h - A h‖ ≤ q * ‖h‖)
    (P : X → X) (hP : ∀ g, (P g, g - M • P g) ∈ G)
    (hb : ∀ h g, (h, g - M • h) ∈ G → ‖h‖ ≤ M⁻¹ * ‖g‖) :
    ((ContinuousLinearMap.snd ℝ X X).comp G.subtypeL +
      A.comp ((ContinuousLinearMap.fst ℝ X X).comp G.subtypeL)).IsInvertible := by
  have diff (g f : X) : ‖P g - P f‖ ≤ M⁻¹ * ‖g - f‖ := by
    apply hb
    rw [smul_sub,sub_sub_sub_comm]
    have hh := G.sub_mem (hP g) (hP f)
    exact hh
  let T (g h : X) := P (g + (M • h - A h))
  have hq' : M⁻¹ * q < 1 := by rwa [inv_mul_eq_div,div_lt_one hM]
  have hc (g : X) : ContractingWith ⟨M⁻¹*q,by positivity⟩ (T g) := by
    refine ⟨hq', LipschitzWith.of_dist_le_mul fun h k => ?_⟩
    rw [dist_eq_norm,dist_eq_norm]
    change ‖T g h - T g k‖ ≤ M⁻¹ * q * ‖h-k‖
    refine (diff (g + (M • h - A h)) (g + (M • k - A k))).trans ?_
    rw [add_sub_add_left_eq_sub, sub_sub_sub_comm, ← smul_sub, ← map_sub, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ha _) (inv_nonneg.mpr hM.le)
  have sol (g : X) : ∃ h, (h, g - A h) ∈ G := by
    let h := ContractingWith.fixedPoint (T g) (hc g)
    have he : T g h = h := (hc g).fixedPoint_isFixedPt
    have hd := hP (g + (M • h - A h))
    change (T g h, g + (M • h - A h) - M • T g h) ∈ G at hd
    rw [he,show g + (M • h - A h) - M • h = g - A h by abel] at hd
    exact ⟨h,hd⟩
  let position := (ContinuousLinearMap.fst ℝ X X).comp G.subtypeL
  let derivative := (ContinuousLinearMap.snd ℝ X X).comp G.subtypeL
  apply clm_invertible (X := G) (Y := X)
  · intro x y hxy
    let z := x-y
    have hz : derivative z + A (position z) = 0 := by
      change (derivative + A.comp position) (x-y) = 0
      rw [map_sub,hxy,sub_self]
    have hd : (position z, M • position z - A (position z) - M • position z) ∈ G := by
      rw [show M • position z - A (position z) - M • position z = derivative z by
        rw [eq_neg_of_add_eq_zero_left hz]; abel]
      exact z.property
    have hn := (hb _ _ hd).trans (mul_le_mul_of_nonneg_left (ha _)
      (inv_nonneg.mpr hM.le))
    rw [← mul_assoc] at hn
    have he : position z = 0 := by
      by_contra h
      exact (not_lt.mpr hn) (mul_lt_of_lt_one_left (norm_pos_iff.mpr h) hq')
    apply sub_eq_zero.mp
    rw [he,map_zero,add_zero] at hz
    exact Subtype.ext (Prod.ext he hz)
  · intro g
    obtain ⟨h,hh⟩ := sol g
    exact ⟨⟨(h,g - A h),hh⟩,sub_add_cancel g (A h)⟩

theorem transport_inverse (A : KineticPath →L[ℝ] KineticPath)
    {M q : ℝ} (hM : 0 < M) (hq : 0 ≤ q) (hlt : q < M)
    (ha : ∀ h, ‖M • h - A h‖ ≤ q * ‖h‖) :
    (derivative + A.comp position).IsInvertible :=
  perturb_graph (X := KineticPath) domainSpace A hM hq hlt ha
    (fun g => M⁻¹ • free M⁻¹ g) (fun g => flight_solution g hM) (fun _ _ => transport_bound hM)

theorem free_inverse :
    (derivative + position).IsInvertible := by
  have ht := transport_inverse (ContinuousLinearMap.id ℝ KineticPath)
    zero_lt_one (le_refl (0:ℝ)) zero_lt_one (by simp)
  simpa using ht

end Shock.Fredholm
