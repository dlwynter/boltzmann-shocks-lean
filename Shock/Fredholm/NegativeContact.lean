import Shock.Fredholm.PathEquation

/-! A negative global minimum at a sufficiently large velocity cannot
have zero collision term near a compact family of active backgrounds. -/
noncomputable section
open HardSpheres (V W E W_pos frequency8 linearPart velocityQ GainV gainTerm_nonneg)
open Set MeasureTheory
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

lemma coord_physical (v : V) (g : Velocity) : coord v g = W v * physical g v :=
  (mul_div_cancel₀ _ (W_pos v).ne').symm

lemma coord_source (v : V) (g : Velocity) : coord v g = load v * source g v :=
  (mul_div_cancel₀ _ (load_pos v).ne').symm

lemma coord_nonneg (v : V) {g : Velocity} (hg : Nonnegative g) : 0 ≤ coord v g := by
  rw [coord_physical]
  exact mul_nonneg (W_pos _).le (hg v)

def deficit (g : Velocity) := (1/2:ℝ) • (modulus g - g)
lemma coord_deficit (v : V) (g : Velocity) : coord v (deficit g) = max 0 (-coord v g) := by
  change 1/2 * (‖coord v g‖ - coord v g) = _
  rw [Real.norm_eq_abs]
  rcases le_total 0 (coord v g) with h|h
  · rw [abs_of_nonneg h,max_eq_left (neg_nonpos.mpr h)]
    ring
  rw [abs_of_nonpos h,max_eq_right (neg_nonneg.mpr h)]
  ring

lemma deficit_norm {v : V} {g : Velocity} (hn : coord v g < 0)
    (hv : ∀ w, coord v g ≤ coord w g) : ‖deficit g‖ ≤ -coord v g := by
  refine coord_norm_le (neg_nonneg.mpr hn.le) fun w => ?_
  rw [coord_deficit,Real.norm_of_nonneg (le_max_left _ _)]
  exact max_le (neg_nonneg.mpr hn.le) (neg_le_neg (hv w))

lemma deficit_sum (g : Velocity) : Nonnegative (g + deficit g) := by
  intro v
  rw [← mul_nonneg_iff_of_pos_left (W_pos v),← coord_physical,map_add (coord v),coord_deficit]
  linarith [le_max_right (0:ℝ) (-coord v g)]

lemma contact_nonneg {v : V} {g : Velocity} (hg : Nonnegative g) (hz : coord v g = 0) :
    0 ≤ coord v (collision g) := by
  have h₁ : physical g v = 0 := (mul_eq_zero.mp ((coord_physical v g).symm.trans hz)).resolve_left
    (W_pos v).ne'
  rw [coord_source,source_collision,velocityQ,h₁,zero_mul,sub_zero]
  exact mul_nonneg (load_pos v).le (integral_nonneg (gainTerm_nonneg hg v))

lemma deficit_contact {v : V} {g : Velocity} (hn : coord v g < 0)
    (hz : coord v (collision g) = 0) :
    0 ≤ coord v (L g (deficit g)) + coord v (collision (deficit g)) := by
  have he : coord v (g + deficit g) = 0 := by
    rw [map_add (coord v),coord_deficit,max_eq_right (neg_nonneg.mpr hn.le),add_neg_cancel]
  have hu := contact_nonneg (deficit_sum g) he
  rw [L_expand,map_sub (coord v),map_sub (coord v),hz]
  linarith

lemma coord_L (f h : Velocity) (v : V) :
    coord v (L f h) = W v * linearPart (physical f) (physical h) v / speed v -
      frequency8 (physical f) v / speed v * coord v h := by
  rw [coord_source,source_L,coord_physical,load]
  ring

lemma contact_dissipation {f h : Velocity} {v : V} {c M : ℝ}
    (hc : 0 < c) (hM : 0 ≤ M) (hv : coord v h = M) (hh : ‖h‖ ≤ M)
    (hf : c * speed v ≤ frequency8 (physical f) v)
    (ht : W v * |linearPart (physical f) (physical h) v| ≤
      31/32 * frequency8 (physical f) v * ‖h‖) :
    coord v (L f h) ≤ -(c/32)*M := by
  have hs := speed_pos v
  have hp := (mul_pos hc hs).le.trans hf
  have h₁ := ht.trans (mul_le_mul_of_nonneg_left hh (by positivity))
  rw [coord_L,hv,div_mul_eq_mul_div,← sub_div,div_le_iff₀ hs]
  linarith only [h₁,mul_le_mul_of_nonneg_right hf hM,
    mul_le_mul_of_nonneg_left (le_abs_self (linearPart (physical f) (physical h) v)) (W_pos v).le]

lemma contact_contradiction {g f : Velocity} {v : V} {c δ : ℝ} (hd : 0 < δ)
    (hn : coord v g < 0) (hz : coord v (collision g) = 0)
    (hv : ∀ w, coord v g ≤ coord w g) (hf : Nonnegative f) (hg : ‖g-f‖ ≤ δ)
    (hs : (6 * collisionConstant + collisionConstant)*δ < c/32)
    (ht : coord v (L f (deficit g)) ≤ -(c/32)*(-coord v g)) : False := by
  let M := -coord v g
  have hM : 0 < M := neg_pos.mpr hn
  have hδ : M ≤ δ := by
    have hh : |coord v (g-f)| ≤ δ := (coord_le _ v).trans hg
    rw [map_sub (coord v)] at hh
    unfold M
    linarith [(abs_le.mp hh).1,coord_nonneg v hf]
  have hh : ‖deficit g‖ ≤ M := deficit_norm hn hv
  have hl : coord v (L (g-f) (deficit g)) ≤ 6 * collisionConstant*δ*M := by
    have := collisionConstant_nn
    refine (le_abs_self _).trans ((coord_le _ _).trans ((mixed_bound _ _).trans ?_))
    gcongr
  have hq : coord v (collision (deficit g)) ≤ δ*(collisionConstant*M) := by
    have := collisionConstant_nn
    refine (le_abs_self _).trans ((coord_le _ _).trans ((collision_bound _).trans ?_))
    exact mul_le_mul (hh.trans hδ) (mul_le_mul_of_nonneg_left hh this)
      (mul_nonneg this (norm_nonneg (deficit g))) hd.le
  rw [map_sub L,sub_apply,map_sub (coord v)] at hl
  change coord v (L f (deficit g)) ≤ -(c/32)*M at ht
  linarith only [ht,hl,hq,deficit_contact hn hz,mul_lt_mul_of_pos_right hs hM]

end Shock.Fredholm
