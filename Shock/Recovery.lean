import Shock.Bands

/-! The peak of the flux in a band is controlled by gain at that
slice. No spatial derivative estimate for the gain is used. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open OAI.BoltzmannNonuniqueness
open scoped RealInnerProductSpace ENNReal
namespace Shock

variable {g : Y} {m t R C : ℝ} {F : Path} {s : Set V} {k : ℕ}

theorem band_loss (hs : MeasurableSet s) (hk : k ≤ 3) (hn : ∀ v, 0 ≤ phys g v)
    {d : ℝ} (hd : 0 ≤ d) (_ht : 0 < t)
    (hp : ∀ v ∈ s, d * |axial v| ≤ 2*t*frequency8 (phys g) v) :
    d * |flux (cut s k) g| ≤ 2*t * lossTest (cut s k) g := by
  have h := cut_cubic hs hk
  unfold flux lossTest
  refine (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hd).trans ?_
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_mono ((h.flux_integrable g).abs.const_mul d) ((h.loss g).const_mul _)
  intro v
  simp only [abs_mul,abs_of_nonneg (cut_nn _ _ _),abs_of_nonneg (hn _)]
  by_cases hv : v ∈ s
  · linarith only [mul_le_mul_of_nonneg_right (hp v hv) (mul_nonneg (cut_nn s k v) (hn v))]
  simp [cut,hv]

theorem Profile.slab_mass (hf : Profile m F) (hR : ∀ x, density (F x) ≤ R)
    (ht : 0 < t) (hu : t*R ≤ 1/2) (x : ℝ) :
    part (wedge 0 t) 0 (F x) ≤ 8*(6*R^2)*t := by
  apply wedge_bound (k := 0) (l := 0) (hf.nonneg _) (by decide) (by decide) ht
  intro u h₁ h₂ s hs hsub
  have h := cut_cubic hs (by decide : 0 ≤ 3)
  obtain ⟨g,hg,hz,hm⟩ := hf.toSigned.max_flux h
  have hn (v) := (hf.positive_ends g hg v).le
  have hf' := hf.toSigned.slice_fluxes hg
  have hd : 0 ≤ density g := integral_nonneg hn
  have hb : density g ≤ R := hf.toSigned.extend_le hg continuous_density hR
  have ha (v) (hv : v ∈ s) : |axial v| ≤ u := by simpa [wedge] using hsub hv
  have hl := band_loss hs (by decide : 0 ≤ 3) hn zero_le_one h₁ (fun v hv => by
    have hν : 1/2 ≤ frequency8 (phys g) v := by
      have hx := mul_le_mul ((le_abs_self _).trans ((ha v hv).trans h₂)) hb hd ht.le
      linarith only [hx,hu,hf'.project_normal hn v,speed_lower m]
    linarith only [ha v hv,mul_le_mul_of_nonneg_left hν h₁.le])
  have hg' := slab_gain hs hn h₁.le ha
  rw [h.change] at hz
  refine (hm x).trans ?_
  linarith only [hl,mul_le_mul_of_nonneg_left hg' h₁.le,congrArg (u * ·) hz,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hb 2) (sq_nonneg u)]

theorem off_cone (hn : ∀ v, 0 ≤ phys g v) (hk : k ≤ 3) (t : ℝ) :
    t * (moment (k+1) g - part (cone t) (k+1) g) ≤ bulk k g := by
  have hi := moment_integrable (k+1) (by omega) g
  have hj := part_int (cone_meas t) (show k+1 ≤ 4 by omega) g
  rw [moment,part,← integral_sub hi hj,← integral_const_mul]
  apply integral_mono ((hi.sub hj).const_mul t) ((unsigned_cubic MeasurableSet.univ hk).flux_integrable g)
  intro v
  simp only [Pi.sub_apply,unsigned,← mul_assoc,direction_eq,cut,indicator_of_mem (mem_univ v),radial]
  by_cases hv : v ∈ cone t
  · simp only [indicator_of_mem hv,radial,sub_self,mul_zero]
    exact mul_nonneg (mul_nonneg (abs_nonneg _) (by positivity)) (hn v)
  have hx : t*‖v‖ ≤ |axial v| := le_of_not_ge hv
  rw [indicator_of_notMem hv,zero_mul,sub_zero,pow_succ]
  linarith only [mul_le_mul_of_nonneg_right hx (mul_nonneg (pow_nonneg (norm_nonneg v) k) (hn v))]

end Shock
