import Shock.ShiftFlux
import Shock.GainRegular

/-! The polarized Fourier identity on the signed space. -/
noncomputable section
open MeasureTheory Set Filter Topology HardSpheres
open OAI.BoltzmannNonuniqueness
open scoped RealInnerProductSpace ENNReal
namespace Shock

open scoped ZeroAtInfty

theorem phys_smul (s : ℝ) (g : Y) (v : V) : phys (s • g) v = s * phys g v := mul_div_assoc _ _ _

def crossGain (g h : Y) (v : V) := ∫ p, linearGainTerm (phys g) (phys h) v p ∂pairVol

theorem cross_int (g h : Y) (v) : Integrable (linearGainTerm (phys g) (phys h) v) pairVol :=
  integrable_linearGainTerm (phys_continuous _).measurable (phys_continuous _).measurable
    (phys_bound _) (phys_bound _) _

theorem cross_swap (g h : Y) (v) : crossGain g h v = crossGain h g v := by
  unfold crossGain
  apply integral_congr_ae
  filter_upwards [] with p
  unfold linearGainTerm
  rw [add_comm]

theorem cross_lin (s t : ℝ) (g h k : Y) (v) :
    crossGain (s • g + t • h) k v = s*crossGain g k v + t*crossGain h k v := by
  rw [crossGain,crossGain,crossGain,← integral_const_mul,← integral_const_mul,
    ← integral_add ((cross_int _ _ _).const_mul _) ((cross_int _ _ _).const_mul _)]
  apply integral_congr_ae
  filter_upwards [] with p
  simp only [linearGainTerm,phys_add,phys_smul]
  ring

theorem cross_sub (g h k : Y) (v) :
    crossGain (g-h) k v = crossGain g k v - crossGain h k v := by
  simpa [sub_eq_add_neg] using cross_lin 1 (-1) g h k v

theorem cross_diag (g : Y) (v) : crossGain g g v = 2 * GainV (phys g) v := by
  rw [crossGain,GainV,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with p
  simp only [linearGainTerm,gainTerm,childPair]
  ring

theorem avg_sub (g h k : Y) (v : V) :
    avg (g-h) k v v = avg g k v v - avg h k v v := by
  unfold avg
  rw [← integral_sub (mixed_cut _ _ _ _).1 (mixed_cut _ _ _ _).1]
  simp_rw [mixed_sub]

theorem avg_add (g h k : Y) (v : V) :
    avg (g+h) k v v = avg g k v v + avg h k v v := by
  have ht := avg_sub (g+h) h k v
  rw [show g+h-h=g by abel] at ht
  exact (eq_sub_iff_add_eq.mp ht).symm

theorem avg_polar_pos {g h : Y} (hg : ∀ v, 0 ≤ phys g v) (hh : ∀ v, 0 ≤ phys h v) (v) :
    (2:ℂ) * avg g h v v = ↑(Real.pi * crossGain g h v) := by
  have hh' (w) : 0 ≤ phys (g+h) w := by rw [phys_add]; exact add_nonneg (hg w) (hh w)
  have hx (p : Y) (hp : ∀ v, 0 ≤ phys p v) :
      (2:ℂ)*avg p p v v = ↑(Real.pi * crossGain p p v) := by
    rw [cross_diag,show avg p p v v = _ from (fourier_gain hp v).2]
    push_cast; ring
  have hc (p q r : Y) : crossGain (p+q) r v = crossGain p r v + crossGain q r v := by
    simpa using cross_lin 1 1 p q r v
  have he := hx _ hh'
  rw [avg_add,avg_swap g,avg_swap h (g+h),avg_add,avg_add,avg_swap h g,
    hc,cross_swap g,cross_swap h (g+h),hc,hc,cross_swap h g] at he
  have ha := hx g hg
  have hb := hx h hh
  push_cast at *
  linear_combination (he - ha - hb)/2

theorem diff_nonneg (g : Y) : ∃ u w : Y, (∀ v, 0 ≤ phys u v) ∧ (∀ v, 0 ≤ phys w v) ∧ g = u-w := by
  let w : Y :=  { toFun := fun v => |g.val v|,
                   continuous_toFun := (map_continuous g.val).abs,
                   zero_at_infty' := by simpa using (zero_at_infty g.val).abs }
  have hw (v) : phys w v = |phys g v| := by rw [phys,phys,abs_div,abs_of_pos (W_pos _)]; rfl
  exact ⟨g+w,w,fun v => by rw [phys_add,hw]; linarith [neg_le_abs (phys g v)],
    fun v => by rw [hw]; exact abs_nonneg _,by abel⟩

theorem avg_polar (g h : Y) (v : V) :
    (2:ℂ)*avg g h v v = ↑(Real.pi * crossGain g h v) := by
  have half (p q : Y) (hp : ∀ v, 0 ≤ phys p v) :
      (2:ℂ)*avg p q v v = ↑(Real.pi * crossGain p q v) := by
    obtain ⟨a,b,ha,hb,rfl⟩ := diff_nonneg q
    rw [avg_swap,avg_sub,mul_sub,avg_polar_pos ha hp,avg_polar_pos hb hp,cross_swap p,cross_sub,
      mul_sub,Complex.ofReal_sub]
  obtain ⟨a,b,ha,hb,rfl⟩ := diff_nonneg g
  rw [avg_sub,mul_sub,half a h ha,half b h hb,cross_sub,mul_sub,Complex.ofReal_sub]
end Shock
