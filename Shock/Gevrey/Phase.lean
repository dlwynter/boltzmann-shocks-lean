import Shock.Localization.EndControl
import Shock.Localization.Entrance

/-!
# A translated density estimate at small Mach excess

The variable in the graph is the physical coordinate x. A shift s in the
stretched coordinate y = (m-1)x therefore acts by `move transport (s/(m-1))`.
The phase is estimated *before* the singular bound on the source term.
-/

noncomputable section
open Filter Topology Set
open scoped ZeroAtInfty BoundedContinuousFunction
namespace Shock.Fredholm.Gevrey
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Reparametrization in the stretched coordinate. -/
def stretch (m : ℝ) (f : ℝ → Velocity) (y : ℝ) : Velocity := f (y / (m-1))

/-- The witness in `starting_shock` already has the required phase.
Exhaustiveness gives equality of centred functions, with translation zero.
The uniform bound is stated both in path norm and on the stretched line. -/
theorem centred_reference (b : Lifting) (hb : ∀ q, moments (b q) = q) :
    ∃ A > (0:ℝ), ∀ᶠ m in weakMach, ∀ F : BVelocity, shock m F →
      (∃ z : KineticDomain, F = weakReference b m + (position z).toBCF ∧
        ‖position z‖ ≤ A*(m-1)^2) ∧
      ‖F - weakReference b m‖ ≤ A*(m-1)^2 ∧
      ∀ y, ‖stretch m F y - stretch m (weakReference b m) y‖ ≤ A*(m-1)^2 := by
  obtain ⟨A,hA,hs⟩ := starting_shock b hb
  refine ⟨A,hA,?_⟩
  filter_upwards [hs,exhaustive_weak Shock.Assembly.sonic_limit_full b hb]
    with m hstart huniq F hF
  obtain ⟨z,hz,hw,_,_⟩ := hstart
  obtain ⟨_,_,_,_,hu⟩ := huniq
  have he := (hu F hF).trans (hu _ hw).symm
  have hd : ‖F - weakReference b m‖ ≤ A*(m-1)^2 := by
    rw [he,add_sub_cancel_left]
    exact hz
  exact ⟨⟨z,he,hz⟩,hd,fun y =>
    ((F - weakReference b m).norm_coe_le_norm (y/(m-1))).trans hd⟩

private lemma step_lip (k x t : ℝ) :
    ‖step k (x+t) - step k x‖ ≤ ‖k‖ * ‖t‖ := by
  have hd (y : ℝ) : ‖k * step k y * (1 - step k y)‖ ≤ ‖k‖ := by
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (step_pos k y).le,
      Real.norm_of_nonneg (sub_nonneg.mpr (step_lt k y).le)]
    exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (step_pos k y).le)
      (sub_le_self _ (step_pos k y).le)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (step_lt k y).le)
  simpa only [add_sub_cancel_left] using
    (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (step_deriv k y).hasDerivWithinAt) (fun y _ => hd y)
      (mem_univ x) (mem_univ (x+t))

/-- The reference profile is Lipschitz with constant O(m-1) in y. -/
lemma reference_lip (b : Lifting) (hb : ∀ q, moments (b q) = q) :
    ∃ D > (0:ℝ), ∀ᶠ m in weakMach, ∀ x s : ℝ,
      ‖weakReference b m (x+s/(m-1)) - weakReference b m x‖ ≤ D * |s| * (m-1) := by
  obtain ⟨B,hB,hd⟩ := limit_bound (X := Velocity) direction_limit
  obtain ⟨R,hR,hr⟩ := limit_bound (rateFactor_limit b hb)
  refine ⟨R*B,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,hd,hr] with m hm hdir hrate x s
  have hm' : 1 < m := hm
  have hp := sub_pos.mpr hm'
  rw [weakReference,reference_apply,reference_apply,add_sub_add_left_eq_sub,← sub_smul,
    norm_smul,← chord_eq hm',norm_smul,Real.norm_of_nonneg hp.le]
  refine (mul_le_mul (step_lip _ _ _) (mul_le_mul_of_nonneg_left hdir hp.le)
    (by positivity) (by positivity)).trans ?_
  rw [slowRate,norm_mul,norm_div,Real.norm_of_nonneg hp.le,Real.norm_eq_abs s]
  have he : (m-1)*‖rateFactor b m‖*(|s|/(m-1)) = ‖rateFactor b m‖ * |s| := by
    field_simp
  rw [he]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrate (abs_nonneg s))
    (mul_nonneg hp.le hB.le)).trans_eq (by ring)

/-- Keep the phase coefficient independent of the Mach excess. Only the
forcing term is estimated with the singular factor. -/
lemma reference_phase_bound (b : Lifting) (hb : ∀ q, moments (b q) = q) :
    ∃ C > (0:ℝ), ∃ R > (0:ℝ), ∀ᶠ m in weakMach, ∀ z : KineticDomain,
      ‖position z‖ ≤ C * (|density (position z 0)| + R/(m-1) * ‖referenceLine b m z‖) := by
  obtain ⟨C,hC,hsol⟩ := reference_inverse b hb
  obtain ⟨R,hR,hscale⟩ := Localization.scaledConstant b hb
  refine ⟨C,hC,R,hR,?_⟩
  filter_upwards [hsol,hscale] with m hu hs z
  obtain ⟨hk,_,hest⟩ := hu
  have hd := dataSize_bound b hk (referenceLine b m z)
  have h' : dataSize b (slowRate b m) (referenceLine b m z) (phaseOnGraph z) =
      |phaseOnGraph z| + dataSize b (slowRate b m) (referenceLine b m z) 0 := by
    simp only [dataSize,abs_zero,zero_add,add_assoc]
  refine (hest z).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  rw [h']
  exact add_le_add le_rfl (hd.trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _)))


/-- Translation of the test only. No translation of a centred solution is
assumed to satisfy the phase condition. -/
private lemma shifted_line_bound (b : Lifting) (F P : BVelocity) (t : ℝ) {d : ℝ}
    (hd : 0 ≤ d) (hc : ∀ x, ‖F (x+t) - P x‖ ≤ d) (z : KineticDomain) :
    ‖kinetic (shockField b P) (move transport t z)‖ ≤
      ‖kinetic (shockField b F) z‖ + ‖L‖ * d * ‖position z‖ := by
  refine sup_le (by positivity) fun x => ?_
  have he : kinetic (shockField b P) (move transport t z) x =
      kinetic (shockField b F) z (x+t) + L (F (x+t) - P x) (position z (x+t)) := by
    rw [kinetic_apply,kinetic_apply,map_sub L,sub_apply]
    change derivative z (x+t) + (b (flux (position z (x+t))) - L (P x) (position z (x+t))) = _
    abel
  rw [he]
  apply (norm_add_le _ _).trans
  refine add_le_add (point_le _ _) ((L.le_opNorm₂ _ _).trans ?_)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hc x) (norm_nonneg L)) (point_le (position z) (x+t))
    (norm_nonneg _) (by positivity)

private lemma absorb_phase {C R e J H p f : ℝ} (hC : 0 < C) (hR : 0 < R)
    (he : 0 < e) (hh : 0 ≤ H) (hp : 0 ≤ p) (hf : 0 ≤ f)
    (hsmall : C*R*J ≤ 1/2)
    (h : H ≤ C * (p + R/e * (f + J*e*H))) :
    H ≤ 2*C*(1+R) * (p + f/e) := by
  have heq : C * (p + R/e * (f + J*e*H)) = C*p + C*R*(f/e) + C*R*J*H := by
    field_simp
    ring
  rw [heq] at h
  linarith only [h,mul_le_mul_of_nonneg_right hsmall hh,
    show 0 ≤ C*R*p by positivity,show 0 ≤ C*(f/e) by positivity]

/-- The translated phase estimate (7). In stretched variables the last term
is the norm of the stretched line operator divided by ε. The coefficient of
the density evaluation stays bounded as ε tends to zero. -/
theorem translated_phase (b : Lifting) (hb : ∀ q, moments (b q) = q) :
    ∃ ε₀ > (0:ℝ), ∃ r > (0:ℝ), ∃ K > (0:ℝ),
      ∀ m : ℝ, 0 < m-1 → m-1 ≤ ε₀ → ∀ F : BVelocity, shock m F →
      ∀ s ∈ Icc (0:ℝ) r, ∀ z : KineticDomain,
        ‖position z‖ ≤ K * (|density (stretch m (position z) s)| +
          ‖kinetic (shockField b F) z‖ / (m-1)) := by
  obtain ⟨C,hC,R,hR,hbound⟩ := reference_phase_bound b hb
  obtain ⟨A,hA,hclose⟩ := centred_reference b hb
  obtain ⟨D,hD,hlip⟩ := reference_lip b hb
  obtain ⟨r,hr,hsmall⟩ := exists_pos_mul_lt (by norm_num : (0:ℝ) < 1/2) (C*R*‖L‖*(A+D))
  obtain ⟨a,ha,hgood⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hbound.and (hclose.and hlip))
  refine ⟨min r ((a-1)/2),lt_min hr (half_pos (sub_pos.mpr ha)),r,hr,
    2*C*(1+R),by positivity,?_⟩
  intro m he he₀ F hF s hs z
  obtain ⟨her,hea⟩ := le_min_iff.mp he₀
  obtain ⟨hinv,hcl,hl⟩ := hgood (show m ∈ Ioo 1 a from ⟨by linarith,by linarith⟩)
  have hcorr := (hcl F hF).2.1
  let t := s/(m-1)
  let J := ‖L‖*(A+D)*r
  have hdiff (x : ℝ) : ‖F (x+t) - weakReference b m x‖ ≤ (A+D)*r*(m-1) := by
    have hh : ‖F (x+t) - weakReference b m (x+t)‖ ≤ A*(m-1)^2 :=
      ((F - weakReference b m).norm_coe_le_norm _).trans hcorr
    have ht := hl x s
    rw [abs_of_nonneg hs.1] at ht
    refine (Localization.shift_bound (F (x+t)) (weakReference b m (x+t))
      (weakReference b m x)).trans ((add_le_add ht hh).trans ?_)
    linarith only [mul_le_mul_of_nonneg_right hs.2 (mul_nonneg hD.le he.le),
      mul_le_mul_of_nonneg_right her (mul_nonneg hA.le he.le)]
  have hres := shifted_line_bound b F (weakReference b m) t (by positivity :
    0 ≤ (A+D)*r*(m-1)) hdiff z
  rw [show ‖L‖ * ((A+D)*r*(m-1)) = J*(m-1) by unfold J; ring] at hres
  have hz : ‖position z‖ ≤ ‖position (move transport t z)‖ := by
    refine sup_le (norm_nonneg _) fun x => ?_
    have hx := point_le (position (move transport t z)) (x-t)
    change ‖position z (x-t+t)‖ ≤ _ at hx
    rwa [sub_add_cancel] at hx
  have hp : position (move transport t z) 0 = stretch m (position z) s := by
    change position z (0+t) = position z t
    rw [zero_add]
  refine absorb_phase (J := J) hC hR he (norm_nonneg _) (abs_nonneg _) (norm_nonneg _)
    (by unfold J; linarith only [hsmall]) ?_
  have hw := hz.trans (hinv (move transport t z))
  rw [hp] at hw
  exact hw.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hres (by positivity))) hC.le)

end Shock.Fredholm.Gevrey
