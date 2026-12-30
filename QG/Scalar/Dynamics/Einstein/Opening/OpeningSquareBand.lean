import QG.Scalar.Dynamics.Einstein.Opening.OpeningSquareClip
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSquareFlow
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourRows

/-! The weighted commutator on the finite-count band suffices for the
imaginary form of the closed interval generator. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Recognition Scattering Fields QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)
open QG.Scalar.Laboratory

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
open scoped ComplexConjugate
open private closingColourExpSymbol_borel from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourExpSpectral
open private outer_energy_project_finiteCount from QG.Scalar.Fields.Returns.Closing.RareReturnOuterLowCount
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K : ℕ → ℕ → Op completedHilbert} {near T : ℕ → Op completedHilbert}
    {C d R : ℝ} {A : Set ℝ}

set_option quotPrecheck false in
local notation "Sq" => (relativeEntry_countSquareEnergy c.hbar).spectral completedSectors

theorem opening_square_energy {θ : ℝ} (hθ : 0 ≤ θ) (hA : MeasurableSet A)
    (v : completedHilbert.E) :
    let E : Spectrum completedHilbert := (base c).F.energy
    let G := (Sq).bounded (closingColourExpSymbol R θ)
    E.P A (G v) = G (E.P A v) := by
  intro E G
  rw [← boundedInd E hA]
  exact (wickVertexDyadic_energyShell_commute completedSectors c.hbar
    (relativeEntry_countSquareEnergy c.hbar) (closingColourExpSymbol_borel R hθ)
    (indBB hA) v).symm

/-- On each compressed interval the unweighted diagonal at Gv is real.
Its subtraction leaves one commutator on the incident band. -/
theorem opening_square_band (hd : 0 < d) (hR : 0 ≤ R)
    (D : Interval c s visible first stage K near T C A)
    (hA : MeasurableSet A) (hSub : A ⊆ Icc (d/4) (4*d)) :
    let E : Spectrum completedHilbert := (base c).F.energy
    let θ := d^(1/4:ℝ)
    let G := (Sq).bounded (closingColourExpSymbol R θ)
    (∀ n (u : completedHilbert.E), finiteCount (base c) n u →
      E.P (Icc (d/4) (4*d)) u = u →
      let Y := newtonColourSeries c s visible first stage K near T n
      ‖⟪G u, G (Y u) - Y (G u)⟫_ℂ‖ ≤ c.hbar * (θ * R) / 64 * ‖G u‖^2) →
    OpeningSquareForm c D.generator d R := by
  intro E θ G hComm v hv y hy
  obtain ⟨n,e,hEnergy,hCount⟩ := hv
  let Y := newtonColourSeries c s visible first stage K near T n
  let u := E.P A v
  have hθ : 0 ≤ θ := Real.rpow_nonneg hd.le _
  have hu : finiteCount (base c) n u := outer_energy_project_finiteCount hA hCount
  have hBand : E.P (Icc (d/4) (4*d)) u = u :=
    outer_projection_of_subset E hA measurableSet_Icc hSub v
  have hMove (x : completedHilbert.E) : E.P A (G x) = G (E.P A x) :=
    opening_square_energy hθ hA x
  have hGE : boundedEnergy (base c) e (G v) :=
    (opening_square_energy hθ measurableSet_Iic v).trans (congrArg G hEnergy)
  have hGraph : Graph D.generator.operator v (E.P A (Y u)) :=
    D.series ⌈e⌉₊ n v (boundedEnergy_mono (Nat.le_ceil e) hEnergy) hCount
  have hGraphG : Graph D.generator.operator (G v) (E.P A (Y (G u))) := by
    change Graph _ _ (E.P A (Y (G (E.P A v))))
    rw [← hMove v]
    exact D.series ⌈e⌉₊ n (G v) (boundedEnergy_mono (Nat.le_ceil e) hGE)
      (opening_square_count hθ hCount)
  have hReal : (⟪G v,E.P A (Y (G u))⟫_ℂ).im = 0 := by
    have h : conj ⟪G v,E.P A (Y (G u))⟫_ℂ = ⟪G v,E.P A (Y (G u))⟫_ℂ :=
      (inner_conj_symm (𝕜 := ℂ) _ _).trans
        (symmetricPair (symmetricOfSelfAdjoint (D.generator.real id measurable_id)) hGraphG hGraphG)
    have him := congrArg Complex.im h
    rw [Complex.conj_im] at him
    linarith only [him]
  have hPair : ⟪G u,G (Y u) - Y (G u)⟫_ℂ =
      ⟪G v,G y⟫_ℂ - ⟪G v,E.P A (Y (G u))⟫_ℂ := by
    have h : G u = E.P A (G v) := (hMove v).symm
    rw [graphUnique hy hGraph,← hMove,← inner_sub_right,← map_sub,
      ← ContinuousLinearMap.adjoint_inner_left (E.P A),(E.symm A hA).adjoint_eq,← h]
  have hBound := (Complex.abs_im_le_norm _).trans (hComm n u hu hBand)
  rw [hPair,Complex.sub_im,hReal,sub_zero] at hBound
  have hNorm : ‖G u‖ ≤ ‖G v‖ :=
    (congrArg norm (hMove v).symm).trans_le ((fromSpectral E).toEvents.contract hA _)
  have hℏ := c.quantum
  exact hBound.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hNorm 2)
    (by positivity))

end QG.Scalar.Dynamics.Einstein
