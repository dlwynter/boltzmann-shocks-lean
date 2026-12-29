import Shock.Fredholm.Expect

/-! Second and fourth Gaussian moments with the physical temperature T. -/
noncomputable section
open MeasureTheory HardSpheres
namespace Shock.Fredholm.Gas

variable (m : Gas)

lemma coord2_avg (i : Fin 3) : m.Average (fun v => v i ^ 2) m.T := by
  have hi : m.Integrates (fun v => v i) := by simpa using m.monomial_int i 1 0
  have hj : m.Integrates (fun v => v i * v i) := by simpa [sq] using m.monomial_int i 2 0
  have hx : m.Average (fun v => v i * v i) m.T := by
    refine ⟨hj,?_⟩
    rw [m.gaussian_ibp i hi m.one_avg.int hj (fun v => coord_line v i),m.one_avg.eq,one_mul]
  exact hx.congr (by intro v; ring) rfl

lemma radial2_avg : m.Average (fun v => ‖v‖ ^ 2) (3*m.T) := by
  apply (((m.coord2_avg 0).add (m.coord2_avg 1)).add (m.coord2_avg 2)).congr
  · intro v
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  ring

lemma coord2_radial2_avg (i : Fin 3) :
    m.Average (fun v => v i ^ 2 * ‖v‖ ^ 2) (5*m.T^2) := by
  have hi : m.Integrates (fun v => v i * ‖v‖^2) := by simpa using m.monomial_int i 1 1
  have hj : m.Integrates (fun v => v i * (v i * ‖v‖^2)) := by
    simpa [sq,mul_assoc] using m.monomial_int i 2 1
  have hd := m.radial2_avg.add ((m.coord2_avg i).scale 2)
  have hl (v : V) : HasDerivAt (fun t : ℝ => (v+t • axis8 i) i * ‖v+t • axis8 i‖^2)
      (‖v‖^2 + 2*(v i)^2) 0 := by
    have ht : HasDerivAt (fun t : ℝ => v+t • axis8 i) (axis8 i) 0 := by
      simpa using! (((hasDerivAt_id' (0:ℝ)).smul_const (axis8 i)).const_add v)
    have he := (coord_line v i).mul ht.norm_sq
    simp only [zero_smul,add_zero,real_inner_comm (axis8 i),axis8_inner] at he
    convert he using 1
    ring
  have hk := m.gaussian_ibp i hi hd.int hj hl
  rw [hd.eq] at hk
  have hr : m.Average (fun v => v i * (v i * ‖v‖^2)) (5*m.T^2) :=
    ⟨hj, hk.trans (by ring)⟩
  exact hr.congr (by intro v; ring) rfl

lemma radial4_avg : m.Average (fun v => ‖v‖ ^ 2 * ‖v‖ ^ 2) (15*m.T^2) := by
  apply (((m.coord2_radial2_avg 0).add (m.coord2_radial2_avg 1)).add
    (m.coord2_radial2_avg 2)).congr
  · intro v
    rw [← add_mul,← add_mul,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  ring

lemma axial_avg : m.Average axial 0 := by
  apply odd_avg
  · simpa [axial] using! m.monomial_int (Fin.last 2) 1 0
  intro v
  simp [axial]

lemma axial3_avg : m.Average (fun v => axial v ^ 3) 0 := by
  apply odd_avg
  · simpa [axial] using m.monomial_int (Fin.last 2) 3 0
  intro v
  simp [axial]
  ring

lemma axial_radial2_avg : m.Average (fun v => axial v * ‖v‖^2) 0 := by
  apply odd_avg
  · simpa [axial] using m.monomial_int (Fin.last 2) 1 1
  intro v
  simp [axial]

lemma axial_radial4_avg : m.Average (fun v => axial v * (‖v‖^2 * ‖v‖^2)) 0 := by
  apply odd_avg
  · simpa [axial,sq] using m.monomial_int (Fin.last 2) 1 2
  intro v
  simp [axial]

lemma coord_avg (i : Fin 3) : m.Average (fun v => v i) 0 := by
  apply odd_avg
  · simpa using m.monomial_int i 1 0
  intro v
  simp

lemma coord_radial_avg (i : Fin 3) : m.Average (fun v => v i * ‖v‖^2) 0 := by
  apply odd_avg
  · simpa using m.monomial_int i 1 1
  intro v
  simp

lemma pair_le (v : V) (i j : Fin 3) : |v i| * |v j| ≤ ‖v‖^2 := by
  rw [sq]
  exact mul_le_mul (coord_bound8 _ _) (coord_bound8 _ _) (abs_nonneg _) (norm_nonneg _)

lemma pair_avg (i j : Fin 3) (hij : i ≠ j) : m.Average (fun v => v i * v j) 0 := by
  have hi : m.Integrates (fun v => v i * v j) := by
    have hh := m.radial2_avg.int
    unfold Integrates at hh ⊢
    apply hh.mono'
      (show Continuous (fun v : V => v i * v j * m.base v) by fun_prop).aestronglyMeasurable
    filter_upwards [] with v
    simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (m.base_pos _)]
    exact mul_le_mul_of_nonneg_right (pair_le _ _ _) (m.base_pos v).le
  have hz : m.Integrates (fun _ => 0) := by simp [Integrates]
  have ht (v : V) : HasDerivAt (fun t : ℝ => (v+t • axis8 i) j) 0 0 := by
    simpa [axis8,hij.symm] using! hasDerivAt_const (0:ℝ) (v j)
  refine ⟨hi,?_⟩
  rw [m.gaussian_ibp i (m.coord_avg j).int hz hi ht]
  simp

lemma triple_avg (i j k : Fin 3) : m.Average (fun v => v i * v j * v k) 0 := by
  apply odd_avg
  · have hi := (m.one_avg.add m.radial4_avg).int
    unfold Integrates at hi ⊢
    apply hi.mono' (show Continuous (fun v : V => v i * v j * v k * m.base v)
      by fun_prop).aestronglyMeasurable
    filter_upwards [] with v
    simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (m.base_pos _)]
    apply mul_le_mul_of_nonneg_right _ (m.base_pos v).le
    have hx := mul_le_mul (pair_le v i j) (coord_bound8 v k) (abs_nonneg _) (sq_nonneg _)
    rcases le_total ‖v‖ 1 with h|h
    · linarith only [hx,pow_le_one₀ (norm_nonneg v) h (n := 3),sq_nonneg (‖v‖^2)]
    linarith only [hx,pow_le_pow_right₀ h (by decide : 3 ≤ 4)]
  intro v
  simp

lemma pair_radial_avg (i j : Fin 3) (hij : i ≠ j) :
    m.Average (fun v => v i * (v j * ‖v‖^2)) 0 := by
  have hi : m.Integrates (fun v => v i * (v j * ‖v‖^2)) := by
    have hh := m.radial4_avg.int
    unfold Integrates at hh ⊢
    apply hh.mono'
      (show Continuous (fun v : V => v i * (v j * ‖v‖^2) * m.base v)
        by fun_prop).aestronglyMeasurable
    filter_upwards [] with v
    simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (m.base_pos _),abs_of_nonneg (sq_nonneg ‖v‖),
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pair_le v i j)
      (sq_nonneg _)) (m.base_pos v).le
  have hd := (m.pair_avg i j hij).scale 2
  have hl (v : V) : HasDerivAt (fun t : ℝ => (v+t • axis8 i) j * ‖v+t • axis8 i‖^2)
      (2*(v i*v j)) 0 := by
    have ht : HasDerivAt (fun t : ℝ => v+t • axis8 i) (axis8 i) 0 := by
      simpa using! (((hasDerivAt_id' (0:ℝ)).smul_const (axis8 i)).const_add v)
    have hx : HasDerivAt (fun t : ℝ => (v+t • axis8 i) j) 0 0 := by
      simpa [axis8,hij.symm] using! hasDerivAt_const (0:ℝ) (v j)
    have he := hx.mul ht.norm_sq
    simp only [zero_smul,add_zero,real_inner_comm (axis8 i),axis8_inner] at he
    convert he using 1
    ring
  refine ⟨hi,?_⟩
  rw [m.gaussian_ibp i (m.coord_radial_avg j).int hd.int hi hl,hd.eq]
  ring

lemma average_polynomial (p : Moments) :
    m.Average (polynomial p) (p.1 + 3*m.T*p.2.2.1) := by
  apply (((((m.one_avg.scale p.1).add (m.axial_avg.scale p.2.1)).add
    (m.radial2_avg.scale p.2.2.1)).add ((m.coord_avg 0).scale p.2.2.2.1)).add
    ((m.coord_avg 1).scale p.2.2.2.2)).congr
  · intro v
    simp only [polynomial,axial,show Fin.last 2 = 2 by rfl]
    ring
  ring

lemma average_axial (p : Moments) :
    m.Average (fun v => axial v * polynomial p v) (m.T*p.2.1) := by
  apply (((((m.axial_avg.scale p.1).add ((m.coord2_avg 2).scale p.2.1)).add
    (m.axial_radial2_avg.scale p.2.2.1)).add ((m.pair_avg 2 0 (by decide)).scale p.2.2.2.1)).add
    ((m.pair_avg 2 1 (by decide)).scale p.2.2.2.2)).congr
  · intro v
    simp only [polynomial,axial,show Fin.last 2 = 2 by rfl]
    ring
  ring

lemma average_radial (p : Moments) :
    m.Average (fun v => ‖v‖^2 * polynomial p v) (3*m.T*p.1 + 15*m.T^2*p.2.2.1) := by
  apply (((((m.radial2_avg.scale p.1).add (m.axial_radial2_avg.scale p.2.1)).add
    (m.radial4_avg.scale p.2.2.1)).add ((m.coord_radial_avg 0).scale p.2.2.2.1)).add
    ((m.coord_radial_avg 1).scale p.2.2.2.2)).congr
  · intro v
    simp only [polynomial,axial,show Fin.last 2 = 2 by rfl]
    ring
  ring

lemma average_axial2 (p : Moments) :
    m.Average (fun v => axial v ^ 2 * polynomial p v) (m.T*p.1 + 5*m.T^2*p.2.2.1) := by
  apply ((((((m.coord2_avg 2).scale p.1).add (m.axial3_avg.scale p.2.1)).add
    ((m.coord2_radial2_avg 2).scale p.2.2.1)).add ((m.triple_avg 2 2 0).scale p.2.2.2.1)).add
    ((m.triple_avg 2 2 1).scale p.2.2.2.2)).congr
  · intro v
    simp only [polynomial,axial,show Fin.last 2 = 2 by rfl]
    ring
  ring

lemma average_mixed (p : Moments) :
    m.Average (fun v => ‖v‖^2 * axial v * polynomial p v) (5*m.T^2*p.2.1) := by
  apply (((((m.axial_radial2_avg.scale p.1).add ((m.coord2_radial2_avg 2).scale p.2.1)).add
    (m.axial_radial4_avg.scale p.2.2.1)).add ((m.pair_radial_avg 2 0 (by decide)).scale p.2.2.2.1)).add
    ((m.pair_radial_avg 2 1 (by decide)).scale p.2.2.2.2)).congr
  · intro v
    simp only [polynomial,axial,show Fin.last 2 = 2 by rfl]
    ring
  ring

lemma average_transverse0 (p : Moments) :
    m.Average (fun v => v 0 * polynomial p v) (m.T*p.2.2.2.1) := by
  apply ((((((m.coord_avg 0).scale p.1).add ((m.pair_avg 0 2 (by decide)).scale p.2.1)).add
    ((m.coord_radial_avg 0).scale p.2.2.1)).add ((m.coord2_avg 0).scale p.2.2.2.1)).add
    ((m.pair_avg 0 1 (by decide)).scale p.2.2.2.2)).congr
  · intro v
    simp only [polynomial,axial,show Fin.last 2 = 2 by rfl]
    ring
  ring

lemma average_shear0 (p : Moments) :
    m.Average (fun v => v 0 * axial v * polynomial p v) (0) := by
  apply ((((((m.pair_avg 0 2 (by decide)).scale p.1).add ((m.triple_avg 0 2 2).scale p.2.1)).add
    ((m.pair_radial_avg 0 2 (by decide)).scale p.2.2.1)).add ((m.triple_avg 0 2 0).scale p.2.2.2.1)).add
    ((m.triple_avg 0 2 1).scale p.2.2.2.2)).congr
  · intro v
    simp only [polynomial,axial,show Fin.last 2 = 2 by rfl]
    ring
  ring

lemma average_transverse1 (p : Moments) :
    m.Average (fun v => v 1 * polynomial p v) (m.T*p.2.2.2.2) := by
  apply ((((((m.coord_avg 1).scale p.1).add ((m.pair_avg 1 2 (by decide)).scale p.2.1)).add
    ((m.coord_radial_avg 1).scale p.2.2.1)).add ((m.pair_avg 1 0 (by decide)).scale p.2.2.2.1)).add
    ((m.coord2_avg 1).scale p.2.2.2.2)).congr
  · intro v
    simp only [polynomial,axial,show Fin.last 2 = 2 by rfl]
    ring
  ring

lemma average_shear1 (p : Moments) :
    m.Average (fun v => v 1 * axial v * polynomial p v) (0) := by
  apply ((((((m.pair_avg 1 2 (by decide)).scale p.1).add ((m.triple_avg 1 2 2).scale p.2.1)).add
    ((m.pair_radial_avg 1 2 (by decide)).scale p.2.2.1)).add ((m.triple_avg 1 2 0).scale p.2.2.2.1)).add
    ((m.triple_avg 1 2 1).scale p.2.2.2.2)).congr
  · intro v
    simp only [polynomial,axial,show Fin.last 2 = 2 by rfl]
    ring
  ring

end Shock.Fredholm.Gas
