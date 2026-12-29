import Shock.Fredholm.Graph
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-! A finite observation criterion for compactness in a supremum norm. -/
noncomputable section
open Filter Topology Set Metric
namespace Shock.Fredholm
variable {X Y : Type} [MetricSpace X] [MetricSpace Y]
  {S : Set Y} {K : Set X} {P : Y → X → ℝ}

omit [MetricSpace Y] in
theorem observation_nhds
    (hv : ∀ x : ℕ → X, ∀ z, Tendsto x atTop (𝓝 z) →
      ∀ y : ℕ → Y, (∀ n, y n ∈ S) →
      Tendsto (fun n => P (y n) (x n) - P (y n) z) atTop (𝓝 0))
    (z : X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U, z ∈ U ∧ IsOpen U ∧ ∀ x ∈ U, ∀ y ∈ S, dist (P y x) (P y z) < δ := by
  have he : ∀ᶠ x in 𝓝 z, ∀ y ∈ S, dist (P y x) (P y z) < δ := by
    by_contra h
    have hm : z ∈ closure {x | ¬ ∀ y ∈ S, dist (P y x) (P y z) < δ} :=
      mem_closure_iff_frequently.mpr (not_eventually.mp h)
    obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp hm
    simp only [mem_ofPred_eq,not_forall] at hx
    choose y hy hy' using hx
    obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp (hv x z ht y hy) δ hδ).exists
    rw [dist_zero_right,← dist_eq_norm] at hn
    exact hy' n hn
  obtain ⟨U,hu,ho,hz⟩ := _root_.mem_nhds_iff.mp he
  exact ⟨U,hz,ho,fun x hx => hu hx⟩

theorem finite_mesh [CompleteSpace Y] (hk : IsCompact K)
    (hd : ∀ y ∈ S, ∀ y' ∈ S, ∀ C : ℝ, 0 ≤ C →
      (∀ z ∈ K, dist (P y z) (P y' z) ≤ C) → dist y y' ≤ C)
    (hb : ∃ B : ℝ, ∀ y ∈ S, ∀ z, ‖P y z‖ ≤ B)
    (hv : ∀ x : ℕ → X, ∀ z, Tendsto x atTop (𝓝 z) →
      ∀ y : ℕ → Y, (∀ n, y n ∈ S) →
      Tendsto (fun n => P (y n) (x n) - P (y n) z) atTop (𝓝 0)) :
    IsCompact (closure S) := by
  classical
  obtain ⟨B,hB⟩ := hb
  suffices TotallyBounded S from this.closure.isCompact_of_isClosed isClosed_closure
  refine totallyBounded_of_finite_discretization fun ε hε => ?_
  let δ := ε / 5
  have hδ : 0 < δ := by unfold δ; positivity
  choose U hm ho hu using fun z => observation_nhds hv z hδ
  obtain ⟨D,_,hD,hc⟩ := hk.elim_finite_subcover_image (b := K) (c := U)
    (fun z _ => ho z) (fun z hz => mem_biUnion hz (hm z))
  obtain ⟨E,_,hE,he⟩ := (isCompact_closedBall (0:ℝ) B).finite_cover_balls hδ
  have hs (y : S) (z : D) : ∃ r : E, dist (P y.val z.val) r.val < δ := by
    obtain ⟨r,hr,h⟩ := mem_iUnion₂.mp (he (show P y.val z.val ∈ closedBall (0:ℝ) B by
      rw [mem_closedBall,dist_zero_right]; exact hB _ y.property _))
    exact ⟨⟨r,hr⟩,h⟩
  choose F hF using hs
  let := hD.fintype
  let := hE.fintype
  refine ⟨D → E,by infer_instance,F,?_⟩
  intro y y' hy
  refine lt_of_le_of_lt (hd _ y.property _ y'.property (4 * δ) (by positivity) ?_)
    (by unfold δ; linarith)
  intro z hz
  obtain ⟨w,hw,hzw⟩ := mem_iUnion₂.mp (hc hz)
  have h₁ := hu w z hzw _ y.property
  have h₂ := hu w z hzw _ y'.property
  have h₃ := hF y ⟨w,hw⟩
  rw [hy] at h₃
  have h₄ := hF y' ⟨w,hw⟩
  refine (dist_triangle4_right _ _ (P y.val w) (P y'.val w)).trans ?_
  have h₅ := dist_triangle_right (P y.val w) (P y'.val w) (F y' ⟨w,hw⟩).val
  dsimp only at h₃ h₄
  linarith

end Shock.Fredholm
