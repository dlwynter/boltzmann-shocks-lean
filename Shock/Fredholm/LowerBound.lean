import Shock.Fredholm.EntireLimit

/-! The uniform whole-line lower bound by translation of an almost maximum. -/
noncomputable section
open Filter Topology
open scoped ZeroAtInfty BoundedContinuousFunction NNReal
namespace Shock.Fredholm

variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable (a B : Y →L[ℝ] Z)

lemma normalize_peak (n : ℕ) (h : Domain a)
    (he : (n+1:ℝ)*‖line a (frozen B) h‖ < ‖val a h‖) :
    ∃ g : Domain a, 1/2 ≤ ‖val a g 0‖ ∧ ‖g‖ ≤ 2 + ‖B‖ ∧
      ‖line a (frozen B) g‖ ≤ 1/(n+1:ℝ) := by
  let H := (‖val a h‖)⁻¹ • h
  have hp : 0 < ‖val a h‖ := lt_of_le_of_lt (by positivity) he
  have hv : ‖val a H‖ = 1 := by
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  have hx : ∃ x, 1/2 ≤ ‖val a H x‖ := by
    by_contra! hh
    have hf := sup_le (f := val a H) (by norm_num : (0:ℝ) ≤ 1/2) (fun t => (hh t).le)
    linarith
  obtain ⟨x,hx⟩ := hx
  have hs : ‖line a (frozen B) (move a x H)‖ ≤ 1/(n+1:ℝ) := by
    apply (move_line_norm a B x H).trans
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_eq_div,
      div_le_div_iff₀ hp (by positivity),one_mul,mul_comm]
    exact he.le
  have hb : ‖val a (move a x H)‖ ≤ 1 := (move_val_norm a x H).trans_eq hv
  refine ⟨move a x H,by rwa [move_val,zero_add],(graph_bound a B _).trans ?_,hs⟩
  have hh : 1/(n+1:ℝ) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; simp
  linarith only [hs,hh,mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 1+‖B‖)]

variable [CompleteSpace Y] [CompleteSpace Z] (D : ℝ →ᵇ (Y →L[ℝ] Z))

theorem line_bound (hi : (line a D).IsInvertible) (hc : LocalCompact a (frozen B) D)
    (hk : ∀ f : ℝ →ᵇ Y, Entire a B f → f = 0) :
    ∃ C > 0, ∀ h : Domain a, ‖h‖ ≤ C * ‖line a (frozen B) h‖ := by
  suffices hs : ∃ C > 0, ∀ h : Domain a, ‖val a h‖ ≤ C * ‖line a (frozen B) h‖ by
    obtain ⟨C,hC,h⟩ := hs
    refine ⟨1+(1+‖B‖)*C,by positivity,fun x => (graph_bound a B x).trans ?_⟩
    linarith only [mul_le_mul_of_nonneg_left (h x) (by positivity : 0 ≤ 1+‖B‖)]
  by_contra! hn
  have ht (n : ℕ) : ∃ g : Domain a, 1/2 ≤ ‖val a g 0‖ ∧ ‖g‖ ≤ 2 + ‖B‖ ∧
      ‖line a (frozen B) g‖ ≤ 1/(n+1:ℝ) := by
    obtain ⟨h,he⟩ := hn (n+1:ℝ) (by positivity)
    exact normalize_peak a B n h he
  choose g hg using ht
  let u := Ultrafilter.map g (Ultrafilter.of atTop)
  have hu : (u : Filter (Domain a)) ≤ map g atTop := map_mono (Ultrafilter.of_le atTop)
  have hm : ∀ᶠ x in (u : Filter (Domain a)), ‖x‖ ≤ 2 + ‖B‖ := by
    apply Eventually.filter_mono hu
    rw [eventually_map]
    exact Eventually.of_forall fun n => (hg n).2.1
  have hz : Tendsto (line a (frozen B)) u (𝓝 0) := by
    apply Tendsto.mono_left _ hu
    rw [tendsto_map'_iff]
    exact squeeze_zero_norm (fun n => (hg n).2.2) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨f,hf,hl⟩ := entire_limit a B D hi hc u hm hz
  have hh : (1:ℝ)/2 ≤ ‖f 0‖ := ge_of_tendsto (hl 0).norm
    (by apply Eventually.filter_mono hu; rw [eventually_map]; exact Eventually.of_forall fun n => (hg n).1)
  rw [hk f hf] at hh
  change (1:ℝ)/2 ≤ ‖(0:Y)‖ at hh
  norm_num at hh

theorem line_closed (hi : (line a D).IsInvertible) (hc : LocalCompact a (frozen B) D)
    (hk : ∀ f : ℝ →ᵇ Y, Entire a B f → f = 0) :
    Function.Injective (line a (frozen B)) ∧ IsClosed (Set.range (line a (frozen B))) := by
  obtain ⟨C,hC,h⟩ := line_bound a B D hi hc hk
  have ha := AddMonoidHomClass.antilipschitz_of_bound (line a (frozen B)) (K := ⟨C,hC.le⟩) h
  exact ⟨ha.injective,ha.isClosed_range (line a (frozen B)).uniformContinuous⟩

end Shock.Fredholm
