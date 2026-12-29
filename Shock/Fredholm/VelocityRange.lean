import Shock.Fredholm.CompactIndex

/-! The exact Maxwellian range and the inverse normalized by physical moments. -/
noncomputable section
open HardSpheres MeasureTheory Filter Topology
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

def embedding : Multiplier where
  φ v := (speed v)⁻¹
  cont := speed_cont.inv₀ fun v => (speed_pos v).ne'
  C := 1
  nn := zero_le_one
  bound := fun v => by
    rw [abs_of_pos (inv_pos.mpr (speed_pos v))]
    exact inv_le_one_of_one_le₀ (one_le_speed v)

lemma source_embedding (f : Velocity) (v : V) : source (embedding.op f) v = physical f v := by
  rw [Multiplier.source_op,source_speed]
  exact inv_mul_cancel_left₀ (speed_pos v).ne' _

def momentsY := moments.comp embedding.op

lemma integral_pairingY (p : Moments) (f : Velocity) :
    Integrable (fun v => polynomial p v * physical f v) ∧
    (∫ v, polynomial p v * physical f v) = pairing p (momentsY f) := by
  have hh := integral_pairing p (embedding.op f)
  simp only [source_embedding] at hh
  exact hh

lemma density_momentsY (f : Velocity) : (momentsY f).1 = density f := by
  rw [density_apply]
  change (∫ v, 1 * source (embedding.op f) v) = _
  simp only [one_mul,source_embedding]

lemma velocity_zero_sub (f : Velocity) : 0 - f = -f := zero_sub f
lemma velocity_neg_zero (f : Velocity) : -f = 0 ↔ f = 0 := (neg_eq_zero (a := f))
lemma velocity_neg_cancel {f g : Velocity} (h : -f = -g) : f = g := neg_injective (G := Velocity) h
lemma velocity_sub_self (f : Velocity) : f - f = 0 := sub_self f

namespace Gas
variable (m : Gas)

lemma physical_moment_injective {p : Moments} (h : momentsY (m.tangent p) = 0) : p = 0 := by
  obtain ⟨hi,hj⟩ := integral_pairingY p (m.tangent p)
  rw [h,show pairing p 0 = 0 by simp [pairing]] at hj
  have he (v : V) : polynomial p v * physical (m.tangent p) v =
      m.μ v * polynomial p v ^ 2 := by rw [tangent_apply]; ring
  have hn (v : V) : 0 ≤ polynomial p v * physical (m.tangent p) v := by
    rw [he]
    exact mul_nonneg (m.positive v).le (sq_nonneg _)
  apply polynomial_faithful
  intro v
  by_contra hx
  have hv : polynomial p v * physical (m.tangent p) v ≠ 0 := by
    rw [he]
    exact mul_ne_zero (m.positive v).ne' (pow_ne_zero _ hx)
  exact (integral_pos_of_integrable_nonneg_nonzero
    ((polynomial_cont p).mul (physical_cont _)) hi hn hv).ne hj.symm

def gauge : VelocityOp := (show VelocityOp from m.liftMoments.comp momentsY) - L m.M

lemma gauge_apply (h : Velocity) : m.gauge h = m.liftMoments (momentsY h) - L m.M h := rfl

lemma gauge_moments (h : Velocity) : moments (m.gauge h) = momentsY h := by
  rw [gauge_apply,moments_sub,lift_apply,moments_L,sub_zero]

theorem gauge_inv : m.gauge.IsInvertible := by
  have hc : IsCompactOperator (m.gauge + L m.M) := by
    unfold gauge
    rw [sub_add_cancel]
    exact compact_via_moments (Y := Velocity) m.liftMoments momentsY
  apply (velocity_alternative m.active _ hc).2.2
  intro h hh
  have he := m.gauge_moments h
  rw [hh,map_zero] at he
  rw [gauge_apply,he.symm,map_zero,velocity_zero_sub,velocity_neg_zero] at hh
  obtain ⟨p,rfl⟩ := (m.kernel_tangent h).mp hh
  rw [m.physical_moment_injective he.symm]
  exact map_zero m.tangentMap

/-- A bounded extension of the inverse of −L from moment-free sources.
It imposes the zero physical moment normalization on that subspace. -/
def micro : VelocityOp := m.gauge.inverse

theorem micro_spec (g : Velocity) (hg : moments g = 0) :
    momentsY (m.micro g) = 0 ∧ - L m.M (m.micro g) = g := by
  have he : m.gauge (m.micro g) = g := m.gauge_inv.self_apply_inverse g
  have hh := m.gauge_moments (m.micro g)
  rw [he,hg] at hh
  rw [gauge_apply,hh.symm,map_zero,velocity_zero_sub] at he
  exact ⟨hh.symm,he⟩

theorem micro_unique (f : Velocity) (hf : momentsY f = 0) :
    m.micro (-L m.M f) = f := by
  have he : m.gauge f = -L m.M f := by rw [gauge_apply,hf,map_zero,velocity_zero_sub]
  rw [← he]
  exact m.gauge_inv.inverse_apply_self _

theorem range_L : (L m.M).range = moments.ker := by
  ext g
  constructor
  · rintro ⟨h,rfl⟩
    exact moments_L m.M h
  intro hg
  refine ⟨-m.micro g,?_⟩
  change L m.M (-m.micro g) = g
  rw [map_neg (L m.M)]
  exact (m.micro_spec g hg).2

theorem micro_mod_tangent (f : Velocity) :
    ∃ p, m.micro (-L m.M f) - f = m.tangent p := by
  apply (m.kernel_tangent _).mp
  have hg : moments (-L m.M f) = 0 := by rw [map_neg moments,moments_L,neg_zero]
  have he := velocity_neg_cancel (m.micro_spec _ hg).2
  rw [map_sub (L m.M),he,velocity_sub_self]

end Gas
end Shock.Fredholm
