import QG.Scalar.Dynamics.Einstein.MarkedWords.HighSeed
import QG.Scalar.Dynamics.Einstein.MarkedWords.MissHigh
import QG.Scalar.Dynamics.Einstein.MarkedWords.ReturnHigh
import QG.Scalar.Dynamics.Einstein.MarkedWords.BlockMotion

/-! Fixed shell motion on a single retained row. -/

noncomputable section

open Filter
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Canonical.BodyPlacement QG.Scalar.Fields
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation.ShiftRows

set_option autoImplicit false

/-- At fixed dyadic ratios, every sufficiently large retained row has a rapidly
accurate approximation that clears the low faces and keeps both prices. -/
theorem Enclosed.fixed_row {c : Constants} {R : ShiftRows c} (hr : R.Enclosed)
    {U : ProbeFamily} (h : ShellFamily c U)
    {N : ℝ} (hN : 0 ≤ N) :
    ∃ K ≥ (1 : ℝ), ∃ D ≥ (1:ℝ), ∃ θ ∈ Set.Ioo (0:ℝ) (1/10000),
      ∃ d₀ ≥ (1 : ℝ), ∀ a : ProbePoint, ∀ (v : completedHilbert.E) (i : ResponseRetainedRow),
      let d : ℝ := 2^i.2.2
      d₀ ≤ d → R.col v i ≠ 0 → ∃ z, R.Clear (K * r i.2.1) z ∧ ShiftCap c (K*d) z ∧
        ‖U a (R.col v i) - z‖ ≤ d^(-N) * ‖R.col v i‖ ∧
        ShiftShellColumn c D R.C d 0 θ z ∧ ‖z‖ ≤ 2*‖R.col v i‖ := by
  let θ := (1:ℝ)/40000
  have hθ : 0 < θ := by norm_num [θ]
  have hSmall : θ < 1/10000 := by norm_num [θ]
  obtain ⟨D,hD,dShell,hdShell,step⟩ := h.seed R.hC hθ (by norm_num [θ]) hN
  obtain ⟨dMiss,_,miss⟩ := hr.miss_high hD hθ hSmall
  obtain ⟨K,hK,dCap,_,price⟩ := R.return_high hD hθ hSmall
  obtain ⟨s,hs⟩ := eventually_atTop.mp hr.2
  refine ⟨K,hK,D,R.hC.trans hD,θ,⟨hθ,hSmall⟩,max (max dShell dMiss) (max dCap s),
    hdShell.trans ((le_max_left ..).trans (le_max_left ..)),?_⟩
  intro a v i d hd hi
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := (max_le_iff.mp hd).imp max_le_iff.mp max_le_iff.mp
  obtain ⟨z,hzN,he,hz,hTT⟩ := step R.R₀ R.patch R.top R.order v i h₁ (hs d h₄ i rfl) a
  have hzShell : ShiftShellColumn c D R.C d 0 θ z :=
    fun n => (hz n).mono fun _ hk σ hσ => (hk σ hσ).imp_right And.left
  obtain ⟨hc,hp⟩ := price v z i h₃ hi hzShell hTT
  exact ⟨z,⟨miss v z i h₂ hz hTT,hp⟩,hc,he,hzShell,hzN⟩

end QG.Scalar.Dynamics.Radiation.ShiftRows
