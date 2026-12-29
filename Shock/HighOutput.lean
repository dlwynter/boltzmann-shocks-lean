import Shock.SourceOp

/-! A uniform gap at high output velocity for the linearized source. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open OAI.BoltzmannNonuniqueness
open scoped RealInnerProductSpace ENNReal
namespace Shock


def gapCost := (2*(1+gainFluxConstant)+1)*(2*velocityMass)

theorem linear_high {g f : Y} (hg : ∀ w, 0 ≤ phys g w) (hf : ‖f‖ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) {v : V} (ht : ∀ w, w ∉ lowSet v → |g.val w| ≤ δ)
    (hv : |g.val v| ≤ δ) :
    |(linearSource g f).val v| ≤ 15/16*(frequency8 (phys g) v / bracket v) + gapCost*δ := by
  have hb (w) : 0 ≤ phys g w ∧ W w * phys g w ≤ ‖g‖ :=
    ⟨hg w,(weighted_phys _ _).trans_le ((le_abs_self _).trans (coord_le _ _))⟩
  have hm := (phys_continuous g).measurable
  have he (w) : |phys f w| ≤ eighthProfile w := by
    simpa only [one_mul] using bound_by_eighthProfile (fun u => (phys_bound f u).trans hf) w
  have hu := linearPart_le_positive hm eighthProfile_measurable hb eighthProfile_bound he v
  have hl := linear_gain_split hm hb v hδ.le (fun w hw =>
    (weighted_phys _ _).trans_le ((le_abs_self _).trans (ht w hw)))
  have hp := frequency8_nonneg (fun w => (eighthProfile_bound w).1) v
  have ha : W v * phys g v ≤ δ := (weighted_phys _ _).trans_le ((le_abs_self _).trans hv)
  have hc := gainFluxConstant_pos
  unfold positiveLinear at hu
  rw [linearSource_eq,abs_div,abs_mul,abs_of_pos (W_pos _),abs_of_pos (bracket_pos _),
    div_le_iff₀ (bracket_pos _),gapCost]
  rw [add_mul,mul_assoc (15/16:ℝ),div_mul_cancel₀ _ (bracket_pos _).ne']
  linarith only [hl,mul_le_mul_of_nonneg_left hu (W_pos v).le,mul_le_mul_of_nonneg_right ha hp,
    mul_le_mul_of_nonneg_left (eighth_rate v)
      (show 0 ≤ (2*(1+gainFluxConstant)+1)*δ by positivity)]

variable {A : Path} {R : Correction} {N T X : Op} {c L : ℝ}

theorem Represents.high (h : Represents A R N) (hr : Collective R)
    (ha : Nonnegative A) (hk : IsCompact (closure (range A))) (hd : Damping (rateCoeff A) c L) :
    ∃ r : ℝ, 0 < r ∧ ∀ f : Path, ‖f‖ ≤ 1 → ∀ x v, r ≤ ‖v‖ →
      |evalW (N f) x v| ≤ rateCoeff A x v * (31/32) := by
  obtain ⟨δ,hδ,he⟩ := exists_pos_mul_lt (show 0 < c/32 by have := hd.pos; positivity) (gapCost+1)
  obtain ⟨K,hK,hi⟩ := hr.images 1
  obtain ⟨a,ha',hu⟩ := uniform_tails hk hδ
  obtain ⟨b,hb,ht⟩ := uniform_tails hK hδ
  refine ⟨256^2*a+b,by positivity,fun f hf x v hv => ?_⟩
  have hv' := hv.trans (norm_le_E v)
  have ht' := hu (A x) (subset_closure (mem_range_self x))
  have hf' := (f.norm_coe_le_norm x).trans hf
  have hco := ht _ (hi x _ ((advect_bound _).trans hf')) v (by linarith)
  have hm := linear_high (ha x) hf' hδ (v := v)
    (fun w hw => ht' w (by have hx : (1/256:ℝ)^2*E v < E w := lt_of_not_ge hw; linarith))
    (ht' v (by linarith))
  rw [evalW,h]
  change |(linearSource (A x) (f x)).val v + (R x (advect (f x))).val v| ≤ _
  refine (abs_add_le _ _).trans ((add_le_add hm hco).trans ?_)
  have hc := (hd.range x v).1
  unfold rateCoeff at *
  linarith only [he,hc]

def radialCut (r : ℝ) (v : V) := max 0 (min 1 (2 - ‖v‖ / r))

theorem radialCut_mem (r : ℝ) (v) : radialCut r v ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem radialCut_inner {r : ℝ} (hr : 0 < r) {v : V} (h : ‖v‖ ≤ r) : radialCut r v = 1 := by
  have ht := (div_le_one hr).mpr h
  rw [radialCut,min_eq_left (by linarith),max_eq_right zero_le_one]

theorem radialCut_outer {r : ℝ} (hr : 0 < r) {v} (h : 1+(2*r)^2 ≤ E v) : radialCut r v = 0 := by
  have ht : 2*r ≤ ‖v‖ := by unfold E at h; nlinarith [norm_nonneg v]
  have hx := (le_div_iff₀ hr).mpr ht
  exact max_eq_left ((min_le_right (1:ℝ) (2-‖v‖ / r)).trans (by linarith))

theorem radialCut_op (r : ℝ) :
    ∃ X : Op, Multiplies (fun _ => radialCut r) X ∧ LocalOperator X := by
  have hc : Continuous (Function.uncurry (fun _ : ℝ => radialCut r)) := by
    change Continuous (fun p : ℝ × V => max 0 (min 1 (2-‖p.2‖/r))); fun_prop
  obtain ⟨X,hx,_,hl⟩ := multiplier_exists hc
    zero_le_one (fun _ v => by rw [abs_of_nonneg (radialCut_mem r v).1]; exact (radialCut_mem r v).2)
  exact ⟨X,hx,hl⟩

theorem high_contraction (h : Represents A R N) (hr : Collective R)
    (ha : Nonnegative A) (hk : IsCompact (closure (range A))) (hd : Damping (rateCoeff A) c L)
    (ht : Solves (rateCoeff A) T) :
    ∃ r : ℝ, 0 < r ∧ ∀ X : Op, Multiplies (fun _ => radialCut r) X →
      ‖T*(1-X)*N‖ ≤ 31/32 := by
  obtain ⟨r,hr',hh⟩ := h.high hr ha hk hd
  refine ⟨r,hr',fun X hx => ContinuousLinearMap.opNorm_le_of_unit_norm (by norm_num)
    fun f hf => path_bound (by norm_num) fun x v => ?_⟩
  change |evalW (T ((1-X) (N f))) x v| ≤ _
  refine ht.compare hd (by norm_num) (fun y => ?_) x
  change |evalW (N f - X (N f)) y v| ≤ _
  rw [evalW_sub,hx,← one_sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr (radialCut_mem _ _).2)]
  rcases le_total r ‖v‖ with hv|hv
  · exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (radialCut_mem _ _).1)).trans
      (hh f hf.le y v hv)
  rw [radialCut_inner hr' hv,sub_self,zero_mul]
  exact mul_nonneg (hd.pos.le.trans (hd.range _ _).1) (by norm_num)
end Shock

