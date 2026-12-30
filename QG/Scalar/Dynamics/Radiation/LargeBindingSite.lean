import QG.Scalar.Dynamics.Radiation.ClosingListRadiationReady
import QG.Scalar.Dynamics.Radiation.Shifts.ShiftBanks
import QG.Scalar.Dynamics.Radiation.Counting.SharpMarkedPrefix
import QG.Scalar.Integration.Operations.RegisteredBaseClock
import QG.Scalar.Integration.Experiments.RegisteredSquareRows
import QG.Scalar.Integration.Splitting.RegisteredOuterGraphs
import QG.Scalar.Integration.Experiments.RegisteredTableBounds
import QG.Scalar.Integration.Calibration.RegisteredSelectedWaves
import QG.Scalar.Laboratory.NewtonBindingTail
import QG.Scalar.Laboratory.Newton.Flow.NewtonWordFrame

/-! Choose a marked binding and a radiation word on one local site. -/

noncomputable section

open Filter Set
open scoped NNReal

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Witness Boson Fields QG.Scalar.Integration QG.Scalar.Laboratory Scattering Scattering.ParticleCalibration
open Scattering.AnnularFrame (PrecompactUnitaryFamily)
open Scattering.RadialRegistration (base)
open RegisteredSplitting RegisteredSplitting.ColourSeries RegisteredNearby RegisteredContinuation

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

theorem exists_binding_site {c : Constants} {A : CollisionData}
    (S : RadialRegistration.Selection c A) {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart 1 S.blocks.trialPower
      (einsteinTable c ℓ hℓ)) (onsets : TrialOnsets S.design.windows)
    {n j₀ visible : ℕ} {cube : WickVertexCubeFamily n}
    {Z : RegisteredSplitting.Choice c cube 25 (1/2) j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart (1/2) S.blocks.a}
    {motion : Bool → NewtonLocalGroup c} {shell : ℕ → Op completedHilbert}
    (hWord : ∀ s : Schedule, ∀ᶠ first : ℕ in atTop, ∃ (d d' : ℕ → ℝ)
        (word : PhysicalWord S Y motion s first d d' shell), RadiationWordPrices S word onsets)
    (hm : S.mesh.B < 1) (hh : S.mesh.B < S.design.windows.high)
    (hLayer : (2:ℝ)^(1+1 : ℕ) ≤ S.design.windows.high)
    {R : ℝ} (hR : 0 ≤ R)
    (hRows : ∀ᶠ N : ℕ in atTop, ∀ {τ : ℝ}
      {sched : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
      (T : QG.Scalar.Binding.PrivateBinding.Table sched N), ∃ rows : ShiftRows c, rows.Enclosed ∧
      rows.Both (LinearIsometryEquiv.refl ℂ completedHilbert.E) (QG.Scalar.Binding.PrivateBinding.bind T).map) :
    ∃ (N : ℕ) (τ : ℝ)
      (sched : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ)
      (T : QG.Scalar.Binding.PrivateBinding.Table sched N) (s : Schedule) (first : ℕ) (d d' : ℕ → ℝ)
      (word : PhysicalWord S Y motion s first d d' shell)
      (I : FactorMap (elementaryBoundary c))
      (U : Canonical.UpperClock.Data S.design
        (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve))
      (hU : U.fit = S.fit),
    let Q := outerWord word.U₀ word.Ug word.Sa word.Ss word.R
    let P := calibratedPrincipal S cal (S.bounds U hU) (Z.regular Q) I
    let F := P.extend (QG.Scalar.Binding.PrivateBinding.bind T) I I I
    I.map = LinearIsometryEquiv.refl ℂ completedHilbert.E ∧ RadiationWordPrices S word onsets ∧
    RegisteredHead.OnStrips (base c) N (Z.regular Q).map ∧ LowSectorIdentities F ∧
    RareReturnPrefixSquareFixation F R ∧
    ∃ rows : ShiftRows c, rows.Enclosed ∧ rows.Both I.map F.binding.map := by
  let τ : ℝ := 1/2048
  have hτ : τ ∈ Ioc (0 : ℝ) (1/2048) := ⟨by norm_num [τ], le_rfl⟩
  obtain ⟨sched, _⟩ := QG.Scalar.Binding.PrivateSchedule.exists_schedule (elementaryInputs c).witness
    QG.Scalar.Binding.radiusCalibration hτ.1 hτ.2 Nat.succ
  obtain ⟨_, _, _, _, tables⟩ := Marked.eventually_tables c hτ sched
  obtain ⟨N, ⟨T, _⟩, strips, square, rowsAt⟩ :=
    (tables.and (Z.outer_strips.and ((SquareCap.eventually_markedRows c R hR).and hRows))).exists
  let s := registeredBaseClock N registeredClockGrowth registeredClockGrowth
    registeredClockGrowth_slow registeredClockGrowth_slow registeredClockGrowth_aperture
  obtain ⟨first, d, d', word, prices⟩ := (hWord s).exists
  let Q := outerWord word.U₀ word.Ug word.Sa word.Ss word.R
  obtain ⟨I, hI, tail⟩ := newton_binding_tail word T
  have compact : ∀ _ : ℕ, PrecompactUnitaryFamily (∅ : Set (Unitary completedHilbert completedHilbert)) := by
    intro _ v
    rw [image_empty]
    exact isCompact_empty.totallyBounded
  obtain ⟨U, hU, _⟩ := newton_word_frame S cal (Z.regular Q) I (QG.Scalar.Binding.PrivateBinding.bind T) I I I
    (fun j => j+1) (fun _ => ∅) Nat.succ Nat.succ Nat.succ compact hm hh 1 Nat.one_pos hLayer
  refine ⟨N, τ, sched, T, s, first, d, d', word, I, U, hU, hI, prices, strips Q word.bands, tail.low, ?_, ?_⟩
  · intro v hv
    change I.map ((QG.Scalar.Binding.PrivateBinding.bind T).map (I.map.symm (I.map (I.map v)))) = v
    rw [hI]
    exact (square T hv).2.2.2
  · change ∃ rows : ShiftRows c, rows.Enclosed ∧ rows.Both I.map (QG.Scalar.Binding.PrivateBinding.bind T).map
    rw [hI]
    exact rowsAt T

end QG.Scalar.Dynamics.Radiation
