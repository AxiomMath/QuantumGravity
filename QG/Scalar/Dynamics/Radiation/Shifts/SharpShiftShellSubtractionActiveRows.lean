import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionActiveWick
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionActiveSeries
import QG.Scalar.Fields.Newton.Profiles.NewtonHiddenSeries
import QG.Scalar.Integration.Experiments.RegisteredNewtonRows

/-! The local and globally masked Newton operators inherit the exterior
event from the exact energy-window series at every input count. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows nearTest)
open QG.Canonical.RadialDelay (Bump Windows)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

open private conversion_spin_diagonal_commutes
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftConversionHard

open private shell_subtraction_newton_row_event from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionActiveSeries

theorem shell_subtraction_newton_rows_event
    {c : Constants} {N j₀ visible first : ℕ} {ε Ec δ a : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 ε j₀ W}
    (Y₀ : NewtonRows Z visible Ec δ a)
    (g : Bump) (dist : ℕ → ℝ) (t : Bool)
    {X : Type} [MeasurableSpace X] (O : SpinShellObservable X) (hOrth : colourOrthogonalSpecies O)
    (hHidden : ∀ j ≥ visible, O.ignoresActive {p | frequency c p < (r j ^ 4)⁻¹})
    (hK : ∀ j ≥ visible, ∀ b n, ActsOnHidden c (outerHiddenBand_measurable c j) n (Y₀.K b n j))
    (hNear : ∀ j ≥ first, O.ignoresActive (nearBand c j))
    (hRaw : ∀ j ≥ first, ∀ b i, newtonRawKeep Z.window.d b j i →
      O.ignoresActive {k | ‖k‖ ∈ Icc
        (1 / (24 * r (Z.window.d+i) * wickVertexDyadicStageLength (Z.window.J i)))
        (6 / r (Z.window.d+i))}) :
    ShellSubtractionRowEvents c visible first (fun j => W.stage (r j))
      Y₀.K (Y₀.A t) (nearTest c g dist) O := by
  refine ⟨?_, ?_, ?_⟩
  · intro F hF b j hj n v hv
    exact shell_subtraction_hidden_commutes (outerHiddenBand_measurable c j) (hK j hj b n)
      O (hHidden j hj) hF v hv
  · intro F hF b j hj n v _
    let w := QG.Scalar.Integration.RegisteredSubtraction.middle c visible (fun j => W.stage (r j)) j v
    have hShell i (hi : newtonRawKeep Z.window.d b j i) D (hD : 0 ≤ D) :=
      shell_subtraction_dated_event
        (measurableSet_Icc.preimage continuous_norm.measurable) O (hRaw j hj b i hi)
        hOrth hF Y₀.windows (profile_spec c).1 (profile_edges c).1 (profile_edges c).2
        i D hD Subset.rfl
    cases t
    · exact DFunLike.congr_fun
        (shell_subtraction_newton_row_event O hF (Y₀.unmasked b j)
          (fun _ => Commute.one_right _) hShell n).eq w
    · have hMask (i : ℕ) : Commute ((O.spectral completedSectors).P F) (Y₀.mask j i) :=
        conversion_spin_diagonal_commutes O hF (Y₀.mask j i)
          (fun n k => ((newtonColourGlobal c W Ec δ a (r j) (r (Z.window.d+i))
            (Z.window.J i)).value n k : ℂ))
          (fun v n => Y₀.profiles j i n v)
      exact DFunLike.congr_fun
        (shell_subtraction_newton_row_event O hF (Y₀.masked b j) hMask hShell n).eq w
  · intro F hF j hj
    exact shell_subtraction_near_event g dist j O (hNear j hj) hF

end QG.Scalar.Dynamics.Radiation
