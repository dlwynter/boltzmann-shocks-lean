import Shock.Maxwell

noncomputable section
open Filter Topology Set MeasureTheory HardSpheres
open scoped ZeroAtInfty
namespace Shock

theorem velocity_subseq (v : ℕ → V) : ∃ i : ℕ → ℕ, Tendsto i atTop atTop ∧
    (Tendsto (v ∘ i) atTop (cocompact V) ∨ ∃ w, Tendsto (v ∘ i) atTop (𝓝 w)) := by
  by_cases h : ∃ R, ∃ᶠ n in atTop, v n ∈ Metric.closedBall 0 R
  · obtain ⟨R,hR⟩ := h
    obtain ⟨w,_,i,hi,hw⟩ := (isCompact_closedBall _ _).tendsto_subseq' hR
    exact ⟨i,hi.tendsto_atTop,Or.inr ⟨w,hw⟩⟩
  refine ⟨id,tendsto_id,Or.inl ?_⟩
  intro s hs
  obtain ⟨r,hr⟩ := (Metric.mem_cocompact_iff_closedBall_compl_subset (0:V)).mp hs
  exact (not_frequently.mp (not_exists.mp h r)).mono fun _ => @hr _

/-- Test weighted convergence on arbitrary moving velocities, including those
escaping to infinity. This avoids an assumption of a common rate at infinity. -/
theorem tendsto_weighted {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {g : ι → Y} {f : Y}
    (h : ∀ i : ℕ → ι, Tendsto i atTop l → ∀ v : ℕ → V,
      ∃ j : ℕ → ℕ, Tendsto (fun n => (g (i (j n))).val (v (j n)) - f.val (v (j n)))
        atTop (𝓝 0)) : Tendsto g l (𝓝 f) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  by_contra! hn
  obtain ⟨i,hi,hg⟩ := exists_seq_forall_of_frequently hn
  have h' (n : ℕ) : ∃ v, ε/2 < |(g (i n)).val v - f.val v| := by
    by_contra! hk
    exact (not_le_of_gt (half_lt_self he)) ((hg n).trans (dist_le_coord (half_pos he).le hk))
  choose v hv using h'
  obtain ⟨j,hj⟩ := h i hi v
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp hj _ (half_pos he)).exists
  rw [dist_zero_right,Real.norm_eq_abs] at hn
  exact (hv (j n)).not_ge hn.le

theorem continuous_gaussian {A u b : ℝ → ℝ} (hA : Continuous A) (hu : Continuous u)
    (hb : Continuous b) (hp : ∀ m, 0 < b m) :
    Continuous (fun m => gaussian (A m) (u m) (b m) (hp m)) := by
  refine continuous_iff_continuousAt.mpr fun m => tendsto_weighted ?_
  intro i hi v
  obtain ⟨j,hj,hd⟩ := velocity_subseq v
  have hj' := hi.comp hj
  have ht := (hA.tendsto m).comp hj'
  have hs := (hu.tendsto m).comp hj'
  have hr := (hb.tendsto m).comp hj'
  refine ⟨j,?_⟩
  rcases hd with hv|⟨w,hw⟩
  · have hl := ht.mul (kernel_decay hs hr (hp m) hv)
    rw [mul_zero] at hl
    have hx := hl.sub ((zero_at_infty (gaussian (A m) (u m) (b m) (hp m)).val).comp hv)
    rw [sub_zero] at hx
    exact hx
  have hc : Continuous (fun p : ℝ × V => A p.1 * kernel (u p.1) (b p.1) p.2) := by
    unfold kernel W E
    fun_prop
  have hx := ((hc.tendsto (m,w)).comp (hj'.prodMk_nhds hw)).sub
    ((hc.tendsto (m,w)).comp (tendsto_const_nhds.prodMk_nhds hw))
  rw [sub_self] at hx
  exact hx

theorem continuous_maxwell {ρ u T : ℝ → ℝ} (hρ : Continuous ρ) (hu : Continuous u)
    (hT : Continuous T) (hp : ∀ m, 0 < T m) :
    Continuous (fun m => maxwell (ρ m) (u m) (T m) (hp m)) := by
  apply continuous_gaussian (u := u) _ hu
  · exact continuous_const.div (continuous_const.mul hT) fun m => by have := hp m; positivity
  · unfold amplitude
    exact hρ.div (((continuous_const (y := 2 * Real.pi)).mul hT).rpow_const fun m =>
      Or.inr (by norm_num)) (fun m => by have := hp m; positivity)

@[fun_prop] theorem continuous_speed : Continuous speed := by unfold speed; fun_prop
@[fun_prop] theorem continuous_compression : Continuous compression := by
  unfold compression
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro m
  positivity

@[fun_prop] theorem continuous_temperature : Continuous temperature := by
  unfold temperature
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro m
  have : 0 < max 1 m := lt_max_of_lt_left zero_lt_one
  positivity

@[fun_prop] theorem continuous_left : Continuous left :=
  continuous_maxwell continuous_const continuous_speed continuous_const (fun _ => one_pos)
@[fun_prop] theorem continuous_right : Continuous right :=
  continuous_maxwell continuous_compression
    (continuous_speed.div continuous_compression fun m => (compression_pos m).ne')
    continuous_temperature temperature_pos


def cutoff (x : ℝ) := max 0 (min 1 ((x+1)/2))
def reference (m : ℝ) : Path :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => (1-cutoff x) • left m + cutoff x • right m, by unfold cutoff; fun_prop⟩
    (2 * (‖left m‖ + ‖right m‖)) (by
      have h (x : ℝ) : ‖(1-cutoff x) • left m + cutoff x • right m‖ ≤
          ‖left m‖ + ‖right m‖ := by
        have h₀ : 0 ≤ cutoff x := le_max_left _ _
        have h₁ : cutoff x ≤ 1 := max_le zero_le_one (min_le_left _ _)
        refine (norm_add_le ((1-cutoff x) • left m) (cutoff x • right m)).trans (add_le_add ?_ ?_) <;>
          rw [norm_smul (α := ℝ) (β := Y),Real.norm_eq_abs,abs_of_nonneg (by linarith)] <;>
          exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
      intro x y
      rw [dist_eq_norm (E := Y)]
      refine (norm_sub_le (E := Y) _ _).trans ?_
      rw [two_mul]
      exact add_le_add (h x) (h y))

theorem reference_bot (m : ℝ) : Tendsto (reference m) atBot (𝓝 (left m)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot (-1:ℝ)] with x hx
  change left m = (1-cutoff x) • left m + cutoff x • right m
  simp [cutoff, max_eq_left ((min_le_right _ _).trans (show (x+1)/2 ≤ 0 by linarith))]

theorem reference_top (m : ℝ) : Tendsto (reference m) atTop (𝓝 (right m)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  change right m = (1-cutoff x) • left m + cutoff x • right m
  simp [cutoff, min_eq_left (show 1 ≤ (x+1)/2 by linarith)]

def reconstruct (m : ℝ) (h : Deviation) : Path := reference m + h.toBCF

theorem reconstruct_bot (m : ℝ) (h : Deviation) :
    Tendsto (reconstruct m h) atBot (𝓝 (left m)) := by
  have hz := zero_at_infty h
  rw [cocompact_eq_atBot_atTop,tendsto_sup] at hz
  simpa only [add_zero] using! (reference_bot m).add hz.1

theorem reconstruct_top (m : ℝ) (h : Deviation) :
    Tendsto (reconstruct m h) atTop (𝓝 (right m)) := by
  have hz := zero_at_infty h
  rw [cocompact_eq_atBot_atTop,tendsto_sup] at hz
  simpa only [add_zero] using! (reference_top m).add hz.2

theorem reference_dist (m n : ℝ) :
    dist (reference m) (reference n) ≤ dist (left m) (left n) + dist (right m) (right n) := by
  simp only [dist_eq_norm]
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro x
  change ‖((1-cutoff x) • left m + cutoff x • right m) -
      ((1-cutoff x) • left n + cutoff x • right n)‖ ≤ _
  rw [add_sub_add_comm, ← smul_sub, ← smul_sub]
  have h₀ : 0 ≤ cutoff x := le_max_left _ _
  have h₁ : cutoff x ≤ 1 := max_le zero_le_one (min_le_left _ _)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith)] <;>
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

@[fun_prop] theorem continuous_reference : Continuous reference := by
  refine continuous_iff_continuousAt.mpr fun m => tendsto_iff_dist_tendsto_zero.mpr ?_
  have h := ((continuous_left.tendsto m).dist tendsto_const_nhds (b := left m)).add
    ((continuous_right.tendsto m).dist tendsto_const_nhds (b := right m))
  simp only [dist_self,add_zero] at h
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => reference_dist n m) h

theorem continuous_reconstruct :
    Continuous (fun p : ℝ × Deviation => reconstruct p.1 p.2) :=
  (continuous_reference.comp continuous_fst).add
    (ZeroAtInftyContinuousMap.isometry_toBCF.continuous.comp continuous_snd)

end Shock
