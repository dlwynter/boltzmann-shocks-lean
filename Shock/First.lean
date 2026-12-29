import Shock.Recovery

/-! Recover the first velocity moment by summing over normal slabs.
There is no cone estimate or transverse mean assumption in this step. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
namespace Shock

variable {g : Y} {F : Path} {R m : ℝ}

theorem Profile.slab_all (hf : Profile m F) (hR : ∀ x, density (F x) ≤ R)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    part (wedge 0 t) 0 (F x) ≤ 48*R^2*t := by
  rcases le_total (t*R) (1/2) with h|h
  · linarith only [hf.slab_mass hR ht h x]
  have hρ : 0 ≤ density (F x) := integral_nonneg (hf.nonneg x)
  have hd : moment 0 (F x) = density (F x) := by simp [moment,density]
  refine (part_le (wedge_meas _ _) (by decide : 0 ≤ 4) (hf.nonneg x)).trans ?_
  linarith only [hd,hρ,hR x,mul_le_mul_of_nonneg_right h (hρ.trans (hR x))]

private def residual (s : Set V) (g : Y) :=
  part s 1 g - flux (unsigned s 3) g

private lemma residual_step (hn : ∀ v, 0 ≤ phys g v)
    {s t : Set V} (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : t ⊆ s)
    {A : ℝ} (hA : 0 ≤ A) (h : ∀ v ∉ t, 1 ≤ |axial v| * A^2) :
    residual s g ≤ residual t g + A * part s 0 g := by
  have hi := part_int hs (by decide : 1 ≤ 4) g
  have hj := part_int ht (by decide : 1 ≤ 4) g
  have hk := (unsigned_cubic hs le_rfl).flux_integrable g
  have hl := (unsigned_cubic ht le_rfl).flux_integrable g
  have hp := part_int hs (by decide : 0 ≤ 4) g
  unfold residual part flux
  rw [← integral_sub hi hk,← integral_sub hj hl,← integral_const_mul,← integral_add
    (show Integrable (fun v => cut t 1 v * phys g v - axial v * unsigned t 3 v * phys g v)
      volume from hj.sub hl) (hp.const_mul _)]
  apply integral_mono (hi.sub hk) ((hj.sub hl).add (hp.const_mul _))
  intro v
  simp only [Pi.add_apply,Pi.sub_apply,unsigned,← mul_assoc,direction_eq,← sub_mul,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (hn v)
  by_cases hv : v ∈ t
  · simp [cut,hv,hst hv,radial,hA]
  by_cases hu : v ∈ s
  · simp only [cut,indicator_of_mem hu,indicator_of_notMem hv,radial,pow_one,pow_zero,
      mul_one,mul_zero,sub_zero,zero_add]
    rcases le_total ‖v‖ A with hx|hx
    · exact (sub_le_self _ (by positivity)).trans hx
    have hm := (h v hv).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA hx 2)
      (abs_nonneg _))
    linarith only [hA,mul_le_mul_of_nonneg_right hm (norm_nonneg v)]
  simp [cut,hu,hv]

private lemma residual_le {s : Set V} (_hs : MeasurableSet s) (hn : ∀ v, 0 ≤ phys g v) :
    residual s g ≤ part s 1 g := by
  rw [residual,unsigned_eq]
  exact sub_le_self _ (integral_nonneg fun v =>
    mul_nonneg (mul_nonneg (abs_nonneg _) (cut_nn _ _ _)) (hn v))

/-- A full-space substitute for the old thin-cone first-moment argument. -/
theorem Profile.first_of_bulk_three (hf : Profile m F) (hR : ∀ x, density (F x) ≤ R)
    (x : ℝ) : moment 1 (F x) ≤ bulk 3 (F x) + R + 192 * R^2 := by
  let g := F x
  let S (n : ℕ) := wedge 0 ((1/4)^n)
  have hm (n) : MeasurableSet (S n) := wedge_meas _ _
  have h₀ := residual_step (hf.nonneg x) MeasurableSet.univ (hm 0) (subset_univ _)
    (A := 1) zero_le_one (fun v hv => by
      simp [S,wedge] at hv
      simpa using hv.le)
  have hstep (n : ℕ) : residual (S n) g ≤ residual (S (n+1)) g + 96*R^2*(1/2)^n := by
    have ht : S (n+1) ⊆ S n := by
      intro v hv
      simp only [S,wedge,mem_ofPred_eq,pow_zero,mul_one] at hv ⊢
      exact hv.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _))
    have hu (v : V) (hv : v ∉ S (n+1)) : 1 ≤ |axial v| * ((2:ℝ)^(n+1))^2 := by
      have hv' : (1/4:ℝ)^(n+1) ≤ |axial v| := by
        simp only [S,wedge,mem_ofPred_eq,pow_zero,mul_one,not_le] at hv
        exact hv.le
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hv' (sq_nonneg _))
      rw [← pow_mul,mul_comm (n+1),pow_mul,← mul_pow]
      norm_num
    refine (residual_step (hf.nonneg x) (hm n) (hm (n+1)) ht (by positivity) hu).trans ?_
    refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left
      (hf.slab_all hR (by positivity : (0:ℝ) < (1/4)^n) x) (by positivity)).trans_eq ?_)
    have he : (2:ℝ)^n * (1/4)^n = (1/2)^n := by rw [← mul_pow]; norm_num
    rw [pow_succ]
    linear_combination 96*R^2*he
  have hi (n : ℕ) :
      residual (S 0) g + 192*R^2*(1/2)^n ≤ residual (S n) g + 192*R^2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ (1/2:ℝ) n]
      linarith only [ih,hstep n]
  have hp (n : ℕ) : residual (S 0) g ≤ part (S n) 1 g + 192*R^2 := by
    have hnn : 0 ≤ 192*R^2*(1/2:ℝ)^n := by positivity
    linarith only [hi n,hnn,residual_le (hm n) (hf.nonneg x)]
  have hl : Tendsto (fun n => part (S n) 1 g) atTop (𝓝 0) := by
    have he := (band_limit MeasurableSet.univ (hf.nonneg x) (by decide : 1 ≤ 4) 0 1).comp
      (show Tendsto (fun n : ℕ => 2*n) atTop atTop from
        tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id)
    simpa only [S,g,Function.comp_def,band,univ_inter,one_mul,pow_mul,
      show (1/2:ℝ)^2 = 1/4 by norm_num] using he
  have he := ge_of_tendsto' (hl.add_const (192*R^2)) hp
  have hρ : moment 0 (F x) = density (F x) := by simp [moment,density]
  rw [residual,part_univ,part_univ,hρ] at h₀
  unfold bulk
  unfold g at he
  linarith only [he,h₀,hR x]

end Shock
