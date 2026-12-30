import QG.Scalar.Fields.Newton.Readings.HighReadHessian

/-! The symmetric quadratic reading coefficient and its two form bounds. -/

noncomputable section

open MeasureTheory
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral QG.Scalar.Dynamics.Radiation
open private broad_real_smul_symmetric from QG.Scalar.Dynamics.Radiation.SoftModes.SharpBroadSymmetry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

private theorem high_read_layer_one_symmetric {H : Hilbert} {J : Spectrum H} {d : ℕ}
    (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (A : Fin d → Module.End ℂ (movingEnergyCore J))
    (hA : ∀ j, LinearMap.IsSymmetric (A j)) :
    LinearMap.IsSymmetric (newtonReadLayer g x A 1) := by
  rw [newton_read_layer_one]
  intro v z
  simp only [LinearMap.sum_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact broad_real_smul_symmetric (fderiv ℝ g x (Pi.single j 1)) (hA j) v z

/-- The additive first layer is symmetric when its coordinates have the
exact sharp additive graphs on the common core. -/
theorem high_read_additive_layer_symmetric {H : Hilbert} {J : Spectrum H} {d : ℕ}
    (S : Sectors H) (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ)
    (w : Fin d → Space3 → ℝ) (hw : ∀ j, Measurable (w j))
    (A : Fin d → Module.End ℂ (movingEnergyCore J))
    (hGraph : ∀ j v, Graph (Spectrum.operator ((sharpAdditiveObservable (w j) (hw j)).spectral S))
      v.val (A j v).val) :
    LinearMap.IsSymmetric (newtonReadLayer g x A 1) :=
  high_read_layer_one_symmetric g x A fun j => broad_graph_symmetric (hGraph j)

/-- The additive part makes no imaginary-form contribution on either
energy spectrum, so the Hessian's price also bounds the full quadratic. -/
theorem high_read_quadratic (c : Constants) (p : ℕ) :
    let J := completedSectors.jointEnergy c.hbar 1
    let E := (completedSectors.fock c.hbar).energy
    ∃ C ≥ (0 : ℝ), ∀ {d : ℕ} (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ),
      ContDiff ℝ ∞ g → ∀ {D M : ℝ}, 0 ≤ D → 0 ≤ M → ‖iteratedFDeriv ℝ 2 g x‖ ≤ M →
      ∀ (u : Fin d → Amp) (A B : Fin d → Module.End ℂ (movingEnergyCore J)),
        (∀ j, BroadLine c (u j) (B j)) →
        (∀ j, normAmp (weightAmp (labelWeight (p+1)) (u j)) ≤ D) →
        (∀ j, LinearMap.IsSymmetric (A j)) →
        (∀ j (G : Spectrum completedHilbert), G = J ∨ G = E → BroadImaginary J G p (A j) 0) →
        LinearMap.IsSymmetric (newtonReadLayer g x A 1 + newtonReadLayer g x B 2) ∧
        ∀ G : Spectrum completedHilbert, G = J ∨ G = E →
          BroadImaginary J G p (newtonReadLayer g x A 1 + newtonReadLayer g x B 2)
            ((d : ℝ)^2 * M * C * D^2) := by
  intro J E
  obtain ⟨C, hC, hHessian⟩ := high_read_hessian c p
  refine ⟨C, hC, ?_⟩
  intro d g x hg D M hD hM hJet u A B hLine hLabel hA hForm
  obtain ⟨hSym, hPair⟩ := hHessian g x hg hD hM hJet u B hLine hLabel
  refine ⟨(high_read_layer_one_symmetric g x A hA).add hSym, ?_⟩
  intro G hG
  have hTerm (j : Fin d) :
      BroadImaginary J G p ((fderiv ℝ g x (Pi.single j 1) : ℂ) • A j) 0 := by
    simpa only [mul_zero] using (hForm j G hG).smul (fderiv ℝ g x (Pi.single j 1))
  have hAdd : BroadImaginary J G p (newtonReadLayer g x A 1) 0 := by
    rw [newton_read_layer_one]
    simpa only [Finset.sum_const_zero] using BroadImaginary.sum Finset.univ (fun j _ => hTerm j)
  simpa only [zero_add] using hAdd.add (hPair G hG)

end QG.Scalar.Fields
