import Shock.PairEnergy
import Shock.TaperPeak

/-! Uniform absolute continuity in space of the integrated density.
The entropy budget is used with a continuous signed lower bound. -/
noncomputable section
open MeasureTheory Set HardSpheres
open scoped ENNReal
namespace Shock

structure SlabBudget (m B : ℝ) : Prop extends Budget m B where
  pressure_le : pressure m ≤ B
  cost : taperCost m ≤ B
  endpoint : fluxCost m ≤ B

theorem slabBudget_exists (M : ℝ) : ∃ B : ℝ, 1 ≤ B ∧ ∀ m ∈ Icc 1 M, SlabBudget m B := by
  obtain ⟨A,hA,ha⟩ := budget_exists M
  let f := fun m => max (pressure m) (max (taperCost m) (fluxCost m))
  have hc : Continuous f := (show Continuous pressure by unfold pressure; fun_prop).max
    (continuous_taperCost.max continuous_fluxCost)
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := (1:ℝ)) (b := M)).bddAbove_image hc.continuousOn
  have hb : 1 ≤ max A D := hA.trans (le_max_left _ _)
  refine ⟨max A D,hb,fun m hm => ?_⟩
  obtain ⟨_,he,hs⟩ := ha m hm
  have hu : f m ≤ max A D := (hD (mem_image_of_mem _ hm)).trans (le_max_right _ _)
  obtain ⟨hp,ht⟩ := max_le_iff.mp hu
  exact ⟨⟨hb,he.trans (le_max_left _ _),hs.trans (le_max_left _ _)⟩,hp,
    (max_le_iff.mp ht).1,(max_le_iff.mp ht).2⟩

variable {m B a b L : ℝ} {F : Path} {g : Y}

def intervalCost (B L : ℝ) := B^2 + 2*B*L^4 * Probe.odds (2*B*L^4) * (12^4 * B^2)

theorem Fluxes.density_penalty (h : Fluxes m g) (hg : Positive g) (hc : SlabBudget m B)
    (hL : 32768*B ≤ L) :
    ENNReal.ofReal (L/2 * density g + 16384*changeTest taper g - intervalCost B L) ≤
      Shock.dissipation g := by
  have hb : 0 < B := zero_lt_one.trans_le hc.one
  have h₁ : 1 ≤ L := by linarith only [hL,hc.one]
  have hl : 0 < L := zero_lt_one.trans_le h₁
  have hn (v) := (hg v).le
  have hd : 0 ≤ density g := integral_nonneg hn
  have hp := pow_le_pow_left₀ (pressure_pos m).le hc.pressure_le 2
  have hr : (∫ p, tensorTest g (normalProbe 3).loss p) ≤ 12^4 * B^2 :=
    (h.probe_reverse hn).trans (mul_le_mul_of_nonneg_left hp (by norm_num))
  have hg₁ : 0 ≤ ∫ p, tensorTest g (normalProbe 3).gain p := by
    apply integral_nonneg
    rintro ⟨v,w⟩
    exact mul_nonneg (mul_nonneg ((by positivity : 0 ≤ ‖v-w‖*min (‖v-w‖^3) 1/2).trans
      (normalProbe_gain 3 v w)) (hn v)) (hn w)
  have hg₂ := mul_le_mul_of_nonneg_right hc.pressure_le
    (mul_nonneg (pow_nonneg hl.le 4) hg₁)
  have he := mul_le_mul_of_nonneg_left (h.probe_creation hn h₁) hl.le
  rw [mul_add,← mul_assoc L (1/L),mul_one_div_cancel hl.ne',one_mul] at he
  have ht : 0 < 2*B*L^4 := by positivity
  apply le_trans _ ((normalProbe 3).penalty_pair hg ht)
  apply ENNReal.ofReal_le_ofReal
  unfold intervalCost
  linarith only [he,hg₂,hp,h.taper_coercive hn,mul_le_mul_of_nonneg_right hc.cost hd,
    mul_le_mul_of_nonneg_right hL hd,
    mul_le_mul_of_nonneg_left hr (mul_pos ht (Probe.odds_pos (2*B*L^4))).le]

theorem Profile.density_integrated (hf : Profile m F) (hc : SlabBudget m B)
    (hL : 32768*B ≤ L) (hab : a ≤ b) :
    L/2 * (∫ x in a..b, density (F x)) ≤ 32769*B + (b-a)*intervalCost B L := by
  have hi : IntervalIntegrable (fun x => density (F x)) volume a b :=
    (continuous_density.comp F.continuous).intervalIntegrable a b
  have hj := (taper_cubic.continuous_change F).intervalIntegrable (μ := volume) a b
  have hk : IntervalIntegrable (fun _ => intervalCost B L) volume a b := intervalIntegrable_const
  have hu := hf.spend hc.toBudget hab zero_le_one
    (((hi.const_mul (L/2)).add (hj.const_mul 16384)).sub hk) (fun x => by
      rw [ENNReal.ofReal_one,one_mul]
      exact (hf.toSigned.fluxes x).density_penalty (hf.positive x) hc hL)
  rw [intervalIntegral.integral_sub ((hi.const_mul _).add (hj.const_mul _)) hk,
    intervalIntegral.integral_add (hi.const_mul _) (hj.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    hf.toEquation.change taper_cubic hab,intervalIntegral.integral_const,smul_eq_mul] at hu
  linarith only [hu,hc.endpoint,(abs_le.mp (hf.taper_peak a)).2,(abs_le.mp (hf.taper_peak b)).1]

theorem short_intervals (B : ℝ) (hB : 1 ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℝ} {F : Path}, Profile m F → SlabBudget m B →
      ∀ {a b : ℝ}, a ≤ b → (∫ x in a..b, density (F x)) ≤ ε + (b-a)*C := by
  let L := 32768*B+65538*B/ε
  have hb : 0 < B := zero_lt_one.trans_le hB
  have hl : 0 < L := by unfold L; positivity
  have hL : 32768*B ≤ L := le_add_of_nonneg_right (by positivity)
  have he : 32769*B ≤ L/2*ε := by
    unfold L
    rw [div_mul_eq_mul_div,add_mul,div_mul_cancel₀ _ hε.ne']
    linarith only [mul_pos hb hε]
  have hu : 0 < intervalCost B L := by
    have := Probe.odds_pos (2*B*L^4)
    unfold intervalCost
    positivity
  refine ⟨intervalCost B L/(L/2),by positivity,?_⟩
  intro m F hf hc a b hab
  apply le_of_mul_le_mul_left _ (show 0 < L/2 by positivity)
  rw [mul_add,mul_left_comm (L/2) (b-a),mul_div_cancel₀ _ (by positivity : L/2 ≠ 0)]
  exact (hf.density_integrated hc hL hab).trans (add_le_add he le_rfl)
end Shock
