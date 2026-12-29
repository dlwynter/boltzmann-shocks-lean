import Shock.Intermediate

/-! Uniform continuity on compact cylinders for the source after a low flight.
The index of the input may vary arbitrarily along the filter. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open OAI.BoltzmannNonuniqueness
open scoped RealInnerProductSpace ENNReal
namespace Shock


variable {ι : Type} {l : Filter ι} {B : ℝ} {v : V}

theorem tends_product {a b d : ι → ℝ} {u : ℝ} (ha : Tendsto a l (𝓝 u))
    (hb : Tendsto (fun i => b i - d i) l (𝓝 0)) (hd : ∀ i, |d i| ≤ B) :
    Tendsto (fun i => a i*b i - u*d i) l (𝓝 0) := by
  have he : Tendsto (fun i => (a i-u)*d i) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun i => |a i-u| * B) (fun _ => norm_nonneg _) (fun i => ?_) ?_
    · rw [Real.norm_eq_abs,abs_mul]; exact mul_le_mul_of_nonneg_left (hd i) (abs_nonneg _)
    simpa using ((ha.sub_const u).abs.mul_const B)
  have ht := (ha.mul hb).add he
  rw [mul_zero,add_zero] at ht
  exact ht.congr' (Eventually.of_forall fun i => by dsimp; ring)

theorem lin_phys (g f : Y) (w : V) :
    phys (normalize (linearSource g f)) w = (bracket w)⁻¹ * linearPart (phys g) (phys f) w := by
  change (linearSource g f).val w / W w = _
  rw [linearSource_eq]; have := W_pos w; have := bracket_pos w; field_simp

theorem linear_tends {g : Y} {G H K : ι → Y} {V' : ι → V} (hg : Tendsto G l (𝓝 g))
    (hv : Tendsto V' l (𝓝 v)) (hh : ∀ i, ‖H i‖ ≤ B) (hu : ∀ i, ‖K i‖ ≤ B) (hB : 0 ≤ B)
    (hk : Tendsto (fun i => size (H i-K i)) l (𝓝 0)) :
    Tendsto (fun i => phys (normalize (linearSource (G i) (H i))) (V' i) -
      phys (normalize (linearSource g (K i))) v) l (𝓝 0) := by
  have h₁ := cross_tends hg hv hh hB hk
  have h₂ := tends_product (continuous_phys.continuousAt.tendsto.comp (hg.prodMk_nhds hv))
    (freq_tends hv hh hk) (fun i => (freq_abs (K i) v).trans
      (mul_le_mul_of_nonneg_left (hu i) (by have := bracket_pos v; have := velocityMass_nonneg; positivity)))
  have ht : Tendsto (fun i => linearPart (phys (G i)) (phys (H i)) (V' i) -
      linearPart (phys g) (phys (K i)) v) l (𝓝 0) := by
    have hs := h₁.sub h₂
    rw [sub_zero] at hs
    exact hs.congr' (Eventually.of_forall fun i => by dsimp [crossGain,linearPart]; ring)
  have he (i) : |linearPart (phys g) (phys (K i)) v| ≤ bracket v * (‖linearSource g‖*B) := by
    have hp := (le_mul_of_one_le_left (abs_nonneg _) (one_le_W v)).trans
      ((phys_bound (normalize (linearSource g (K i))) v).trans ((normalize.norm_map _).trans_le
        (((linearSource g).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hu i) (norm_nonneg _)))))
    rwa [lin_phys,abs_mul,abs_inv,abs_of_pos (bracket_pos _),inv_mul_le_iff₀ (bracket_pos _)] at hp
  simp_rw [lin_phys]
  exact tends_product ((continuous_bracket.continuousAt.tendsto.comp hv).inv₀
    (bracket_pos v).ne') ht he

theorem compact_eval {P Q : ι → Shock.Z} {V' : ι → V} (hv : Tendsto V' l (𝓝 v))
    (hs : Tendsto (fun i => ‖P i-Q i‖) l (𝓝 0))
    {K : Set Shock.Z} (hK : IsCompact K) (hk : ∀ i, Q i ∈ K) :
    Tendsto (fun i => phys (normalize (P i)) (V' i) - phys (normalize (Q i)) v) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have ht : ∀ᶠ w in 𝓝 v, ∀ q ∈ K, |phys (normalize q) w - phys (normalize q) v| < ε/2 := by
    apply hK.eventually_forall_of_forall_eventually
    intro q _
    have hc : Continuous (fun p : V × Shock.Z =>
        |phys (normalize p.2) p.1 - phys (normalize p.2) v|) :=
      let hq := normalize.continuous.comp (continuous_snd (X := V))
      ((continuous_phys.comp (hq.prodMk continuous_fst)).sub
        (continuous_phys.comp (hq.prodMk continuous_const))).abs
    exact (hc.tendsto (v,q)).eventually (gt_mem_nhds (by simpa using half_pos he))
  filter_upwards [hv.eventually ht,hs.eventually (gt_mem_nhds (half_pos he))] with i hi hi'
  rw [dist_zero_right,Real.norm_eq_abs]
  apply (abs_sub_le _ (phys (normalize (Q i)) (V' i)) _).trans_lt
  have hp := phys_bound (normalize (P i-Q i)) (V' i)
  rw [normalize.norm_map,map_sub,phys_sub] at hp
  exact (add_lt_add (((le_mul_of_one_le_left (abs_nonneg _) (one_le_W _)).trans hp).trans_lt hi')
    (hi _ (hk i))).trans_eq (add_halves _)

theorem correction_tends {R : Correction} (hr : Collective R)
    {X : ι → ℝ} {x : ℝ} (hx : Tendsto X l (𝓝 x))
    {H K : ι → Y} {V' : ι → V} (hv : Tendsto V' l (𝓝 v))
    (hh : ∀ i, ‖H i‖ ≤ B) (hu : ∀ i, ‖K i‖ ≤ B)
    (hk : Tendsto (fun i => ‖advect (H i-K i)‖) l (𝓝 0)) :
    Tendsto (fun i => phys (normalize (R (X i) (advect (H i)))) (V' i) -
      phys (normalize (R x (advect (K i)))) v) l (𝓝 0) := by
  obtain ⟨s,hS,hs⟩ := hr.images B
  refine compact_eval hv ?_ hS (fun i => hs x _ ((advect_bound _).trans (hu i)))
  have ht := ((((hr.cont.continuousAt.tendsto.comp hx).sub_const (R x)).norm).mul_const B).add
    (hk.const_mul ‖R x‖)
  simp only [sub_self,norm_zero,zero_mul,mul_zero,add_zero] at ht
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) ht
  refine (norm_sub_le_norm_sub_add_norm_sub _ (R x (advect (H i))) _).trans (add_le_add ?_ ?_)
  · exact ((R (X i) - R x).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((advect_bound _).trans (hh i)) (norm_nonneg _))
  rw [← map_sub,← map_sub]; exact (R x).le_opNorm _

end Shock

