import Shock.Gevrey.Pair

/-!
# A uniform bound for the pair of operators away from Mach one

The coefficient field varies continuously in the path norm. A local
lower bound for (B,A) is stable under perturbation of B. Compactness
is applied to the entire centred family, including nonunique fibres.
-/

noncomputable section
open Filter Topology Set SpatialRegularity
open scoped ZeroAtInfty BoundedContinuousFunction
namespace Shock.Fredholm.Gevrey
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section
variable {X Y P : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace P]

/-- Openness with an explicit loss of at most a factor of two. -/
private lemma pair_near (B D A : X →L[ℝ] Y) {C : ℝ} (hC : 0 < C)
    (h : ∀ z, ‖z‖ ≤ C * (‖B z‖ + ‖A z‖)) (hd : C * ‖D - B‖ ≤ 1/2) (z : X) :
    ‖z‖ ≤ 2*C * (‖D z‖ + ‖A z‖) := by
  have hh := (norm_sub_le (D z) ((D - B) z)).trans
    (add_le_add le_rfl ((D - B).le_opNorm z))
  rw [sub_apply,sub_sub_cancel] at hh
  linarith only [h z,mul_le_mul_of_nonneg_left hh hC.le,
    mul_le_mul_of_nonneg_right hd (norm_nonneg z)]

theorem compact_pair {S : Set P} (hk : IsCompact S) (B : P → X →L[ℝ] Y) (A : X →L[ℝ] Y)
    (hc : Continuous B) (hf : ∀ p ∈ S, (B p).IsFredholm) (ha : Function.Injective A) :
    ∃ C > (0:ℝ), ∀ p ∈ S, ∀ z, ‖z‖ ≤ C * (‖B p z‖ + ‖A z‖) := by
  apply hk.induction_on (p := fun U => ∃ C > (0:ℝ),
    ∀ p ∈ U, ∀ z, ‖z‖ ≤ C * (‖B p z‖ + ‖A z‖))
  · exact ⟨1,one_pos,by simp⟩
  · rintro U V h ⟨C,hC,hu⟩
    exact ⟨C,hC,fun p hp => hu p (h hp)⟩
  · rintro U V ⟨C,hC,hu⟩ ⟨D,hD,hv⟩
    refine ⟨max C D,hC.trans_le (le_max_left _ _),fun p hp z => ?_⟩
    rcases hp with hp|hp
    · exact (hu p hp z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    exact (hv p hp z).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · intro p hp
    obtain ⟨C,hC,h⟩ := pair_bound (B p) A (hf p hp) ha
    have ht := (tendsto_iff_norm_sub_tendsto_zero.mp (hc.tendsto p)).const_mul C
    rw [mul_zero] at ht
    refine ⟨{t | C * ‖B t - B p‖ ≤ 1/2},mem_nhdsWithin_of_mem_nhds
      (ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))),2*C,by positivity,?_⟩
    exact fun t h' => pair_near (B p) (B t) A hC h h'

end

/-- A single constant bounds the profiles and controls the full graph norm
by the kinetic residual and transported value on the closed Mach slab. -/
theorem slab_bound (b : Lifting) (hb : ∀ p, moments (b p) = p)
    {a M : ℝ} (ha : 1 < a) (haM : a ≤ M) :
    ∃ C > (0:ℝ), ∀ m ∈ Icc a M, ∀ F : BVelocity, shock m F →
      ‖F‖ ≤ C ∧ ∀ z : KineticDomain,
        ‖z‖ ≤ C * (‖kinetic (shockField b F) z‖ + ‖Akin z‖) := by
  have hk := Shock.Assembly.slab_compact a M ha haM
  obtain ⟨N,hN⟩ := hk.exists_bound_of_continuousOn continuous_snd.continuousOn
  let B := fun p : ℝ × BVelocity => kinetic (shockField b p.2)
  have hf (p) (hp : p ∈ profileSlab a M) : (B p).IsFredholm :=
    full_line_fredholm p.1 (ha.trans_le hp.1.1) b hb p.2
      (shock.admissible (ha.trans_le hp.1.1) hp.2)
  obtain ⟨C,hC,h⟩ := compact_pair (X := KineticDomain) (Y := KineticPath)
    hk B Akin ((kinetic_cont b).comp continuous_snd) hf Akin_injective
  refine ⟨max C N,hC.trans_le (le_max_left _ _),fun m hm F hF => ?_⟩
  have hp : (m,F) ∈ profileSlab a M := ⟨hm,hF⟩
  exact ⟨(hN _ hp).trans (le_max_right _ _),fun z => (h _ hp z).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩

end Shock.Fredholm.Gevrey
