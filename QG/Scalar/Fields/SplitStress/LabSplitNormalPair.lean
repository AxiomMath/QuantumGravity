import QG.Scalar.Fields.SplitStress.LabSplitNormalPairCore

/-! The two ordinary pure rows on the energy graphs. -/

noncomputable section

open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab Boson

set_option autoImplicit false

variable {H : Hilbert}

/-- The actual two-creation row converges in operator norm after one inverse
graph power on either energy scale. The stage and limit have the indicated
uniform bounds and the exact normal form. -/
theorem labSplitNormalPair_creation_tendsto (S : Sectors H) (c : Constants) (R : Smoothing)
    (h : Mat3) (j j' : Index) (i i' : Component) {ρ : ℝ} (hρ : 0 < ρ) (r : Space3)
    (hh : h.PosDef) (hclose : ∀ a b, |h a b - (1 : Mat3) a b| ≤ 3 / 16) :
    let Ln := labSplitOrdinaryCreation c R h j j' i i' ρ r
    let L := (labSplitFourierNormalization : ℂ) ^ 2 •
      labSplitTimePureKernel c R h j j' i i' ρ 1 (labSplitPureMultiplierLimit R ρ r)
    LabSplitPairNormalConvergence S (S.jointEnergy c.hbar 1) (rfl : 2 + 0 = 2) i i' Ln L
      (3 * (labSplitFourierNormalization ^ 2 * (labSplitTimePureConstant c R / ρ ^ 4))) ∧
    LabSplitPairNormalConvergence S (S.fock c.hbar).energy (rfl : 2 + 0 = 2) i i' Ln L
      ((3 / (min 1 (Real.sqrt c.hbar)) ^ 2) * labSplitPureRemovalConstant c R ρ) := by
  obtain ⟨hn, hf, ht, hBn, hBf⟩ := labSplitOrdinaryCreation_tendsto c R h j j' i i' hρ r hh hclose
  obtain ⟨hwₙ, hw, htw, hBwₙ, hBw⟩ :=
    labSplitOrdinaryCreation_weightedPlane_tendsto c R h j j' i i' hρ r hh hclose
  exact ⟨labSplitNormalPair_jointEnergy_tendsto S c.quantum (rfl : 2 + 0 = 2) i i' hn hf ht hBn hBf,
    labSplitNormalPair_energy_tendsto S c.quantum (rfl : 2 + 0 = 2) i i' hwₙ hw htw hBwₙ hBw⟩

/-- The actual two-annihilation row uses the negative time frequency and
the conjugate multiplier on both energy scales. -/
theorem labSplitNormalPair_annihilation_tendsto (S : Sectors H) (c : Constants) (R : Smoothing)
    (h : Mat3) (j j' : Index) (i i' : Component) {ρ : ℝ} (hρ : 0 < ρ) (r : Space3)
    (hh : h.PosDef) (hclose : ∀ a b, |h a b - (1 : Mat3) a b| ≤ 3 / 16) :
    let Ln := labSplitOrdinaryAnnihilation c R h j j' i i' ρ r
    let L := (labSplitFourierNormalization : ℂ) ^ 2 •
      labSplitTimePureKernel c R h j j' i i' ρ (-1) (fun k l => conj (labSplitPureMultiplierLimit R ρ r k l))
    LabSplitPairNormalConvergence S (S.jointEnergy c.hbar 1) (rfl : 0 + 2 = 2) i i' Ln L
      (3 * (labSplitFourierNormalization ^ 2 * (labSplitTimePureConstant c R / ρ ^ 4))) ∧
    LabSplitPairNormalConvergence S (S.fock c.hbar).energy (rfl : 0 + 2 = 2) i i' Ln L
      ((3 / (min 1 (Real.sqrt c.hbar)) ^ 2) * labSplitPureRemovalConstant c R ρ) := by
  obtain ⟨hn, hf, ht, hBn, hBf⟩ := labSplitOrdinaryAnnihilation_tendsto c R h j j' i i' hρ r hh hclose
  obtain ⟨hwₙ, hw, htw, hBwₙ, hBw⟩ :=
    labSplitOrdinaryAnnihilation_weightedPlane_tendsto c R h j j' i i' hρ r hh hclose
  exact ⟨labSplitNormalPair_jointEnergy_tendsto S c.quantum (rfl : 0 + 2 = 2) i i' hn hf ht hBn hBf,
    labSplitNormalPair_energy_tendsto S c.quantum (rfl : 0 + 2 = 2) i i' hwₙ hw htw hBwₙ hBw⟩

end QG.Scalar.Fields
