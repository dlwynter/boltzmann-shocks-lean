import Shock.Fredholm.LocalLimit

/-! The local graph limit is a bounded entire solution. -/
noncomputable section
open Filter Set Topology
open scoped ZeroAtInfty BoundedContinuousFunction
namespace Shock.Fredholm

variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable (a : Y →L[ℝ] Z)

def shift (b : ℝ) : C₀(ℝ,Y) →L[ℝ] C₀(ℝ,Y) :=
  LinearMap.mkContinuous
    { toFun := fun g => ⟨⟨fun x => g (x+b),g.continuous.comp
        (continuous_id.add continuous_const)⟩,(zero_at_infty g).comp
          (show Tendsto (fun x => x+b) (cocompact ℝ) (cocompact ℝ) from
            (Homeomorph.addRight b).map_cocompact.le)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (by intro g; rw [one_mul]; exact sup_le (norm_nonneg g) fun x => point_le g (x+b))

def move (b : ℝ) : Domain a →L[ℝ] Domain a :=
  (((shift b).comp (val a)).prod ((shift b).comp (grad a))).codRestrict (graph a) (by
    intro h x
    change HasDerivAt (fun t => a (val a h (t+b))) (grad a h (x+b)) x
    simpa only [one_smul,Function.comp_def] using
      (graph_deriv a h (x+b)).scomp x ((hasDerivAt_id' x).add_const b))

lemma move_val (b : ℝ) (g : Domain a) (x : ℝ) :
    val a (move a b g) x = val a g (x+b) := rfl

lemma move_line (B : Y →L[ℝ] Z) (b : ℝ) (g : Domain a) (x : ℝ) :
    line a (frozen B) (move a b g) x = line a (frozen B) g (x+b) := rfl

lemma move_val_norm (b : ℝ) (g : Domain a) : ‖val a (move a b g)‖ ≤ ‖val a g‖ :=
  sup_le (norm_nonneg _) (fun x => point_le (val a g) (x+b))

lemma move_line_norm (B : Y →L[ℝ] Z) (b : ℝ) (g : Domain a) :
    ‖line a (frozen B) (move a b g)‖ ≤ ‖line a (frozen B) g‖ :=
  sup_le (norm_nonneg _) (fun x => point_le (line a (frozen B) g) (x+b))

lemma graph_bound (B : Y →L[ℝ] Z) (g : Domain a) :
    ‖g‖ ≤ ‖line a (frozen B) g‖ + (1+‖B‖)*‖val a g‖ := by
  change max ‖val a g‖ ‖grad a g‖ ≤ _
  apply max_le
  · linarith only [norm_nonneg (line a (frozen B) g),mul_nonneg (norm_nonneg B) (norm_nonneg (val a g))]
  refine sup_le (by positivity) fun t => ?_
  have he : grad a g t = line a (frozen B) g t - B (val a g t) :=
    (add_sub_cancel_right _ _).symm
  rw [he]
  exact (norm_sub_le _ _).trans ((add_le_add (point_le _ _) ((B.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (point_le _ _) (norm_nonneg _)))).trans
      (by linarith only [norm_nonneg (val a g)]))

variable [CompleteSpace Y] [CompleteSpace Z]
  (B : Y →L[ℝ] Z) (D : ℝ →ᵇ (Y →L[ℝ] Z))

theorem local_solution (hi : (line a D).IsInvertible) (hc : LocalCompact a (frozen B) D)
    (u : Ultrafilter (Domain a)) {M : ℝ} (hm : ∀ᶠ h in (u : Filter (Domain a)), ‖h‖ ≤ M)
    (hz : Tendsto (line a (frozen B)) u (𝓝 0)) (x : ℝ) :
    ∃ g : Domain a, grad a g x = -B (val a g x) ∧
      ∀ᶠ y in 𝓝 x, Tendsto (fun h => val a h y) u (𝓝 (val a g y)) := by
  obtain ⟨p,hp,_,hw⟩ := plateau ‖x‖ zero_lt_one
  obtain ⟨he,hd⟩ := hw x le_rfl
  obtain ⟨g,hg⟩ := compact_cut_limit a (frozen B) D hi hc u hm hz p hp
  refine ⟨g,?_,?_⟩
  · apply eq_neg_of_add_eq_zero_left
    have h₁ := ((eval x).comp (line a (frozen B))).continuous.continuousAt.tendsto.comp hg
    have h₂ := (eval x).continuous.continuousAt.tendsto.comp hz
    apply tendsto_nhds_unique_of_eventuallyEq h₁ h₂
    refine Eventually.of_forall fun h => ?_
    change line a (frozen B) (cut a p h) x = line a (frozen B) h x
    simp only [line_apply,cut_grad,cut_val,he.self_of_nhds,hd,one_smul,zero_smul,add_zero]
  filter_upwards [he] with y hy
  apply (((eval y).comp (val a)).continuous.continuousAt.tendsto.comp hg).congr'
  refine Eventually.of_forall fun h => ?_
  change val a (cut a p h) y = _
  rw [cut_val,hy,one_smul]

theorem entire_limit (hi : (line a D).IsInvertible) (hc : LocalCompact a (frozen B) D)
    (u : Ultrafilter (Domain a)) {M : ℝ} (hm : ∀ᶠ h in (u : Filter (Domain a)), ‖h‖ ≤ M)
    (hz : Tendsto (line a (frozen B)) u (𝓝 0)) :
    ∃ f : ℝ →ᵇ Y, Entire a B f ∧ ∀ t, Tendsto (fun h => val a h t) u (𝓝 (f t)) := by
  have hlim (x : ℝ) : ∃ v, Tendsto (fun h => val a h x) u (𝓝 v) := by
    obtain ⟨g,_,ht⟩ := local_solution a B D hi hc u hm hz x
    exact ⟨_,ht.self_of_nhds⟩
  choose f hf using hlim
  have locally (x : ℝ) : ∃ g : Domain a, grad a g x = -B (val a g x) ∧
      f =ᶠ[𝓝 x] val a g := by
    obtain ⟨g,he,ht⟩ := local_solution a B D hi hc u hm hz x
    exact ⟨g,he,ht.mono fun y hy => tendsto_nhds_unique (hf y) hy⟩
  have hcont : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨g,_,he⟩ := locally x
    exact (val a g).continuous.continuousAt.congr he.symm
  have hbound (t : ℝ) : ‖f t‖ ≤ M := le_of_tendsto (hf t).norm
    (hm.mono fun g hg => (point_le _ t).trans ((val_le a g).trans hg))
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup f hcont M hbound,?_,hf⟩
  intro x
  obtain ⟨g,hg,he⟩ := locally x
  change HasDerivAt (fun t => a (f t)) (-B (f x)) x
  rw [he.self_of_nhds,← hg]
  exact (graph_deriv a g x).congr_of_eventuallyEq (he.mono fun y hy => congrArg a hy)

end Shock.Fredholm
