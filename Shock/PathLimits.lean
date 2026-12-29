import Shock.Ends

/-! Locally uniform convergence of full velocity paths. -/
noncomputable section
open Filter Topology HardSpheres
namespace Shock

variable {F : ℕ → Path} {G : Path}

abbrev LocalLimit (F : ℕ → Path) (G : Path) :=
  TendstoLocallyUniformly (fun n => ⇑(F n)) G atTop

theorem LocalLimit.subseq (h : LocalLimit F G) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop) :
    LocalLimit (F ∘ i) G := by
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  intro K hK u hu
  exact hi.eventually ((tendstoLocallyUniformly_iff_forall_isCompact.mp h K hK) u hu)

theorem LocalLimit.point (h : LocalLimit F G) (x : ℝ) :
    Tendsto (fun n => F n x) atTop (𝓝 (G x)) :=
  h.tendsto_comp G.continuous.continuousAt tendsto_const_nhds

theorem norm_le_bracket (v : V) : ‖v‖ ≤ bracket v :=
  Real.le_sqrt_of_sq_le (by unfold E; linarith)

theorem one_le_bracket (v : V) : 1 ≤ bracket v :=
  Real.le_sqrt_of_sq_le (by simpa using one_le_E v)

theorem bracket_sq (v : V) : bracket v ^ 2 = E v := Real.sq_sqrt (E_pos _).le

end Shock
