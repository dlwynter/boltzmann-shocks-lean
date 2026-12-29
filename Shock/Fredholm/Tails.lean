import Shock.Fredholm.Graph
import Shock.Fredholm.CompactParametrix
import Mathlib.Tactic.Linarith

noncomputable section
open Filter Topology Set Metric
open scoped ZeroAtInfty BoundedContinuousFunction
namespace Shock.Fredholm

variable {S : Type*} [TopologicalSpace S]
  {Y Z : Type*} [NormedAddCommGroup Y] [NormedAddCommGroup Z]

/-- A compact family of weighted slices has uniformly vanishing tails.
This also applies to spatial paths in the image of a kernel ball. -/
theorem uniform_tail {K : Set C₀(S,Y)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in cocompact S, ∀ f ∈ K, ‖f x‖ < ε := by
  apply hK.induction_on (p := fun s => ∀ᶠ x in cocompact S, ∀ f ∈ s, ‖f x‖ < ε)
  · simp
  · intro s t h ht
    exact ht.mono fun _ hx f hf => hx f (h hf)
  · intro s t hs ht
    filter_upwards [hs, ht] with x hx hy f hf
    exact hf.elim (hx f) (hy f)
  · intro f _
    refine ⟨ball f (ε/2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (half_pos hε)), ?_⟩
    filter_upwards [(zero_at_infty f).norm.eventually
      (gt_mem_nhds (show ‖(0 : Y)‖ < ε/2 by simpa using half_pos hε))] with x hx g hg
    have hgf : ‖g - f‖ < ε/2 := by rwa [← dist_eq_norm]
    have h := (point_le (g - f) x).trans_lt hgf
    change ‖g x - f x‖ < ε/2 at h
    linarith [norm_le_norm_sub_add (g x) (f x)]

variable [NormedSpace ℝ Y] [NormedSpace ℝ Z] [CompleteSpace Y] [CompleteSpace Z]

/-- Uniform smallness at spatial infinity for approximate null vectors.
Only a bound in the path norm is needed. -/
theorem fredholm_tail {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {B : X →L[ℝ] Z} (v : X →L[ℝ] C₀(S,Y)) (hv : ∀ z, ‖v z‖ ≤ ‖z‖)
    (hB : B.IsFredholm) (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ x in cocompact S, ∀ h, ‖v h‖ ≤ M → ‖B h‖ < δ → ‖v h x‖ < ε := by
  let : CompleteSpace B.range := hB.isClosed_range.isComplete.completeSpace_coe
  obtain ⟨C, hC, hpre⟩ := B.rangeRestrict.exists_preimage_norm_le (by
    rintro ⟨_, z, rfl⟩
    exact ⟨z, rfl⟩)
  let P := v.domRestrict B.ker
  have : FiniteDimensional ℝ B.ker := hB.finite_ker
  have : FiniteDimensional ℝ P.range := LinearMap.finiteDimensional_range P.toLinearMap
  let K := P.range.subtypeL '' closedBall (0 : P.range) (M + ε/2)
  have hK : IsCompact K := (isCompact_closedBall _ _).image P.range.subtypeL.continuous
  refine ⟨ε/2/C, by positivity, ?_⟩
  filter_upwards [uniform_tail hK (half_pos hε)] with x hx h hh hb
  obtain ⟨z, hz, hn⟩ := hpre (B.rangeRestrict h)
  have hbz : B z = B h := congrArg Subtype.val hz
  have hs : ‖v z‖ < ε/2 :=
    (hv z).trans_lt (hn.trans_lt ((mul_comm C ‖B h‖).trans_lt ((lt_div_iff₀ hC).mp hb)))
  have hm : v (h-z) ∈ K := by
    have hk : h-z ∈ B.ker := by change B (h-z) = 0; rw [map_sub, hbz, sub_self]
    refine ⟨⟨v (h-z), ⟨⟨h-z, hk⟩, rfl⟩⟩, ?_, rfl⟩
    rw [mem_closedBall, dist_zero_right]
    change ‖v (h-z)‖ ≤ M + ε/2
    rw [map_sub]
    exact (norm_sub_le _ _).trans (add_le_add hh hs.le)
  have h₁ := hx _ hm
  rw [map_sub, ZeroAtInftyContinuousMap.sub_apply] at h₁
  linarith [(point_le (v z) x).trans_lt hs, norm_le_norm_sub_add (v h x) (v z x)]

end Shock.Fredholm
