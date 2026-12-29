import Shock.Fredholm.ReferenceInverse

/-! Index on the entire connected family of admissible physical paths. -/
noncomputable section
open Set Filter Topology
namespace Shock.Fredholm
set_option backward.isDefEq.respectTransparency false

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
def segmentPath (F G : BPath X) (t : ℝ) : BPath X := (1-t) • F + t • G

lemma segment_cont (F G : BPath X) : Continuous (segmentPath F G) := by
  unfold segmentPath; fun_prop
lemma segment_zero (F G : BPath X) : segmentPath F G 0 = F := by simp [segmentPath]
lemma segment_one (F G : BPath X) : segmentPath F G 1 = G := by simp [segmentPath]

lemma segment_end {F G : BPath X} {u : X} {l : Filter ℝ}
    (hf : Tendsto F l (𝓝 u)) (hg : Tendsto G l (𝓝 u)) (t : ℝ) :
    Tendsto (segmentPath F G t) l (𝓝 u) := by
  have he := (hf.const_smul (1-t)).add (hg.const_smul t)
  rw [← add_smul,sub_add_cancel,one_smul] at he
  exact he
end

theorem admissible_segment {F G : BVelocity} {f g : Velocity}
    (hf : Admissible F f g) (hg : Admissible G f g) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Admissible (segmentPath F G t) f g :=
  ⟨segment_end (X := Velocity) hf.1 hg.1 t,segment_end (X := Velocity) hf.2.1 hg.2.1 t,
    fun x => positive_mix ht (hf.2.2 x) (hg.2.2 x)⟩

private def graphIndex {S : Set ℝ} := constant_index (X := KineticDomain) (Y := KineticPath) (I := ℝ) (S := S)

variable (b : Lifting) (hb : ∀ q, moments (b q) = q)
include hb

theorem index_interpolation {m : ℝ} (hm : 1 < m) {F G : BVelocity}
    (hf : Admissible F (upstream m).M (downstream m hm.le).M)
    (hg : Admissible G (upstream m).M (downstream m hm.le).M) :
    (kinetic (shockField b F)).index = (kinetic (shockField b G)).index := by
  have he := graphIndex (isPreconnected_Icc (a := (0:ℝ)) (b := 1))
    (fun t => kinetic (shockField b (segmentPath F G t)))
    ((kinetic_cont b).comp (segment_cont (X := Velocity) F G)).continuousOn
    (fun t ht => full_line_fredholm m hm b hb _ (admissible_segment hf hg ht))
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rw [segment_zero,segment_one] at he
  exact he

theorem index_mach {k : ℝ} (hk : 0 < k) {m n : ℝ} (hm : 1 < m) (hn : 1 < n) :
    (kinetic (shockField b (reference k m))).index =
      (kinetic (shockField b (reference k n))).index := by
  refine graphIndex (isPreconnected_Ioi (a := (1:ℝ)))
    (fun t => kinetic (shockField b (reference k t)))
    ((kinetic_cont b).comp (reference_cont k)).continuousOn ?_ hm hn
  intro t ht
  apply full_line_fredholm t ht b hb
  rw [← rightGas_eq]
  exact reference_admissible hk t

theorem full_line_index (m : ℝ) (hm : 1 < m) (F : BVelocity)
    (hF : Admissible F (upstream m).M (downstream m hm.le).M) :
    (kinetic (shockField b F)).index = 1 := by
  obtain ⟨n,hn,hk,hi,_⟩ := ((show ∀ᶠ t in weakMach, 1 < t from self_mem_nhdsWithin).and
    (reference_index b hb)).exists
  have ha := reference_admissible hk m
  rw [rightGas_eq hm.le] at ha
  exact (index_interpolation b hb hm hF ha).trans ((index_mach b hb hk hm hn).trans hi)

theorem physical_index (m : ℝ) (hm : 1 < m) (F : BVelocity)
    (hF : Admissible F (upstream m).M (downstream m hm.le).M) :
    (kinetic (shockField b F)).IsFredholm ∧ (kinetic (shockField b F)).index = 1 ∧
    (boundedOperator (shockField b F)).IsFredholm ∧ (boundedOperator (shockField b F)).index = 1 ∧
    ((kinetic (shockField b F)).prod phaseOnGraph).IsFredholm ∧
    ((kinetic (shockField b F)).prod phaseOnGraph).index = 0 ∧
    ((boundedOperator (shockField b F)).prod phase).IsFredholm ∧
    ((boundedOperator (shockField b F)).prod phase).index = 0 := by
  obtain ⟨hg,ht,he,h₁,h₂,h₃,h₄⟩ := physical_fredholm m hm b hb F hF
  have hi := full_line_index b hb m hm F hF
  rw [hi,sub_self] at h₃ h₄
  exact ⟨hg,hi,ht,he.trans hi,h₁,h₄,h₂,h₃⟩

end Shock.Fredholm
