import Shock.Fredholm.StartingSolution

/-! Conjugation by the scalar integrating factor converts the sonic
problem with a free amplitude into a regular phased problem. -/
noncomputable section
open Filter Topology
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

def weightedTransport (k : ℝ) : PathOp :=
  (scale (Y := Velocity) (scalarWeight k)).comp
    (mult (Y := Velocity) (Z := Velocity) (frozenOp transport))

lemma weightedTransport_apply (k : ℝ) (h : KineticPath) (x : ℝ) :
    weightedTransport k h x = slowDrift k x • transport (h x) := rfl

lemma transport_norm (v : Velocity) : ‖transport v‖ ≤ ‖v‖ := by
  have he : ‖transport v‖ ≤ 1*‖v‖ := transportLM_bound v
  rwa [one_mul] at he

lemma weightedTransport_norm {k : ℝ} (hk : 0 < k) : ‖weightedTransport k‖ ≤ k := by
  apply ContinuousLinearMap.opNorm_le_bound _ hk.le
  intro h
  refine sup_le (by positivity) fun x => ?_
  rw [weightedTransport_apply,norm_smul]
  exact mul_le_mul (slowDrift_bound hk x) ((transport_norm _).trans (point_le h x))
    (norm_nonneg (transport (h x))) hk.le

lemma weightedTransport_exact (b : Lifting) (k : ℝ) :
    discrepancy b k (weightedTransport k) = 0 := by
  apply ContinuousLinearMap.ext
  intro y
  change discrepancy b k (weightedTransport k) y = 0
  rw [discrepancy_apply,sub_eq_zero]
  apply ZeroAtInftyContinuousMap.ext
  intro x
  rw [ac_apply,weightedTransport_apply,excite_apply,map_smul (acoustic b),
    map_smul transport,map_smul (acoustic b)]
  change slowDrift k x • (y x • acoustic b dStar) = slowDrift k x • y x
  rw [acoustic_unit,smul_eq_mul (y x),mul_one]

theorem weighted_coercive (b : Lifting) (hb : ∀ q, moments (b q) = q) :
    ∃ k > 0, ∃ C > 0, ∀ h : KineticDomain, phaseOnGraph h = 0 →
      ‖position h‖ ≤ C * ‖adjusted b (weightedTransport k) h‖ := by
  have he : Tendsto (fun k => triConstant b 1 * errorSize b k k 0) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simp only [errorSize,zero_mul,mul_zero,zero_div,add_zero]
    have ht : Tendsto (fun k : ℝ => k) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using! (ht.const_mul ‖pathPerp b‖).const_mul (triConstant b 1)
  obtain ⟨k,hk,hs⟩ := ((show ∀ᶠ k in 𝓝[>] (0:ℝ), 0 < k from self_mem_nhdsWithin).and
    (he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))).exists
  have hi := (bordered_estimate b hb hk zero_le_one (weightedTransport k)
    (weightedTransport_norm hk) (by rw [one_mul]) (by rw [weightedTransport_exact,norm_zero]) hs.le).2
  have hc := triConstant_pos b zero_le_one
  refine ⟨k,hk,2*triConstant b 1*(1+‖ac b‖/k),by positivity,fun h hp => ?_⟩
  have h₁ := hi h
  rw [hp] at h₁
  rw [mul_assoc]
  exact h₁.trans (mul_le_mul_of_nonneg_left (dataSize_bound b hk _) (by positivity))

def omega (k x : ℝ) := (factor k x)⁻¹
lemma omega_pos (k x : ℝ) : 0 < omega k x := inv_pos.mpr (factor_pos _ _)
lemma omega_deriv (k x : ℝ) : HasDerivAt (omega k) (slowDrift k x * omega k x) x := by
  convert (factor_deriv k x).inv (factor_pos k x).ne' using 1
  · rfl
  unfold omega
  have := factor_pos k x
  field_simp

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
def decayWeight {k : ℝ} (hk : 0 < k) (F : BPath X) : Decay X :=
  ⟨⟨fun x => omega k x • F x, (continuous_iff_continuousAt.mpr fun x =>
    (omega_deriv k x).continuousAt).smul F.continuous⟩,by
    have ht : Tendsto (omega k) (cocompact ℝ) (𝓝 0) := tendsto_inv_atTop_zero.comp (factor_limit hk)
    refine squeeze_zero_norm (fun x => ?_) (show Tendsto (fun x => omega k x * ‖F‖)
      (cocompact ℝ) (𝓝 0) from by simpa using ht.mul_const ‖F‖)
    rw [norm_smul,Real.norm_of_nonneg (omega_pos k x).le]
    exact mul_le_mul_of_nonneg_left (F.norm_coe_le_norm _) (omega_pos k x).le⟩

lemma localization {k : ℝ} (hk : 0 < k) (A : Endomorphism X) (F G : BPath X)
    (hd : ∀ x, HasDerivAt (fun t => A (F t)) (G x) x) :
    ∃ h : Domain A, (∀ x, val A h x = omega k x • F x) ∧
      ∀ x, grad A h x = omega k x • G x + slowDrift k x • A (val A h x) := by
  let H := decayWeight hk F
  let D := decayWeight hk G + scale (Y := X) (scalarWeight k) (mult (frozen A) H)
  have he : (H,D) ∈ graph A := by
    intro x
    change HasDerivAt (fun t => A (omega k t • F t))
      (omega k x • G x + slowDrift k x • A (omega k x • F x)) x
    simp only [map_smul]
    simpa only [mul_smul] using! (omega_deriv k x).smul (hd x)
  exact ⟨⟨_,he⟩,fun _ => rfl,fun _ => rfl⟩

end
end Shock.Fredholm
