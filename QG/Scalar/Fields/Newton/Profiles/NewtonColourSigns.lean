import QG.Scalar.Fields.Newton.Profiles.NewtonColourSymmetric
import QG.Scalar.Fields.Newton.Profiles.NewtonColourWeights

/-! Read both signed energy weights from the positive exponential commutator. -/

noncomputable section

open Set
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- For the negative sign use the crossed pairing of the original
vector with the twice weighted vector, both on the same energy band. -/
theorem newton_colour_signs {c : Constants} (s : Schedule) {visible first : ℕ}
    {stage : ℕ → ℕ} {K : ℕ → ℕ → Op completedHilbert} {near T : ℕ → Op completedHilbert}
    {C d D : ℝ} (hK : Hidden c visible K C) (hNear : Position c first near)
    (hT : Difference c visible first stage T C) (hd : 0 < d) (hD : 4*d ≤ D) :
    let E : Spectrum completedHilbert := (base c).F.energy
    let G := E.bounded (closingColourExpSymbol D 1)
    let P := E.P (Icc (d/4) (4*d))
    (∀ n, let Y := QG.Scalar.Laboratory.newtonColourSeries c s visible first stage K near T n
      ∀ x y : completedHilbert.E, finiteCount (base c) n x → finiteCount (base c) n y →
        P x = x → P y = y →
        ‖⟪x, G (Y y) - Y (G y)⟫_ℂ‖ ≤ c.hbar*d/2000 * (‖x‖ * ‖G y‖)) →
    QG.Scalar.Laboratory.NewtonColourRows c s visible first stage K near T d := by
  intro E G P hComm σ hσ W n v hv hvP
  let Y := QG.Scalar.Laboratory.newtonColourSeries c s visible first stage K near T n
  let u := W v
  have hu : finiteCount (base c) n u := newton_colour_weight_finiteCount c hd σ hv
  have huP : P u = u := newton_colour_weight_support c hd σ hvP
  have hSym := newton_colour_symmetric s hK hNear hT d n
  have hDiag : (⟪u, Y u⟫_ℂ).im = 0 := by
    have hConj : conj ⟪u, Y u⟫_ℂ = ⟪u, Y u⟫_ℂ :=
      (inner_conj_symm (𝕜 := ℂ) (Y u) u).trans (hSym u u hu hu huP huP)
    have h := congrArg Complex.im hConj
    rw [Complex.conj_im] at h
    linarith only [h]
  have hExp : ∀ x y : completedHilbert.E, ⟪G x, y⟫_ℂ = ⟪x, G y⟫_ℂ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (newton_colour_exp_selfAdjoint c D)
  have hWeight : ∀ x y : completedHilbert.E, ⟪W x, y⟫_ℂ = ⟪x, W y⟫_ℂ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (newton_colour_weight_selfAdjoint c hd σ)
  have hPrice (y : completedHilbert.E) (hy : finiteCount (base c) n y)
      (hyP : P y = y) (hGy : G y = u) :
      |(⟪u, G (Y y)⟫_ℂ).im| ≤ c.hbar*d/2000 * ‖u‖^2 := by
    have h : |(⟪u, G (Y y) - Y (G y)⟫_ℂ).im| ≤ c.hbar*d/2000 * (‖u‖ * ‖G y‖) :=
      (Complex.abs_im_le_norm _).trans (hComm n u y hu hy huP hyP)
    rwa [inner_sub_right, Complex.sub_im, hGy, hDiag, sub_zero, ← pow_two] at h
  change |(⟪u, W (Y v)⟫_ℂ).im| ≤ c.hbar*d/2000 * ‖u‖^2
  rcases hσ with hσ | hσ
  · have hEq (z : completedHilbert.E) (hz : P z = z) : G z = W z := by
      dsimp only [W]
      rw [hσ]
      exact (newton_colour_exp_on_band c hd hD hz).1
    rw [← hWeight, ← hEq u huP, hExp]
    exact hPrice v hv hvP (hEq v hvP)
  · have hInv (z : completedHilbert.E) (hz : P z = z) : G (W z) = z := by
      dsimp only [W]
      rw [hσ]
      exact (newton_colour_exp_on_band c hd hD hz).2
    have hw : finiteCount (base c) n (W u) := newton_colour_weight_finiteCount c hd σ hu
    have hwP : P (W u) = W u := newton_colour_weight_support c hd σ huP
    have hCross : ⟪u, G (Y (W u))⟫_ℂ = conj ⟪u, W (Y v)⟫_ℂ := by
      have hGu : G u = v := hInv v hvP
      have hs : ⟪Y v, W u⟫_ℂ = ⟪v, Y (W u)⟫_ℂ := hSym v (W u) hv hw hvP hwP
      rw [← hExp, hGu, ← hs, ← hWeight, inner_conj_symm]
    have h := hPrice (W u) hw hwP (hInv u huP)
    rwa [hCross, Complex.conj_im, abs_neg] at h

end QG.Scalar.Fields
