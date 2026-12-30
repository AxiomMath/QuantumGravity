import QG.Scalar.Measurements.Survey.Apparatus.PilotLiteralGrazingArm
import QG.Scalar.Measurements.Survey.Apparatus.PilotNumberCutSample

/-! The literal arms on their closed occupation cuts with one shared sample. -/

noncomputable section

open Set

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel ScalarModel.Null Canonical Canonical.Stations Canonical.StationSources PilotSettings Recognition
open ScalarModel.Stations (armPair frequency gridScale levels)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {L : ℝ}

/-- The grazing flight on the original endpoint tensors and coefficients
after installing the closed number cuts. The same smooth sample is used
at every arm and every retained level count. -/
theorem exists_pilotRegisteredGrazingArm (hL : 0 < L) {N : ℕ} {B : ℝ}
    (hN : max 2 ⌈2 * B⌉₊ ≤ N) (D : Design) (i : Fin 6) (hi : 2 ≤ i.val)
    {C K start stop : ℝ} (hC : 0 ≤ C) (hK : 0 < K) (hScale : K ≤ B * frequency N i)
    (hforward : start < stop) (E : Bool → BumpFrame w) (date : Bool → ℝ)
    (horder : date false < date true)
    (hDates : ∀ side, bumpDates (D.endBump N i) (date side) ⊆ Icc start stop)
    (hDisjoint : Disjoint (bumpDates (D.endBump N i) (date false))
      (bumpDates (D.endBump N i) (date true)))
    (coefficients : (side : Bool) → ℝ → Fin (E side).n → Bool → ℝ)
    (hMatch : ∀ side t, t ∈ bumpDates (D.endBump N i) (date side) →
      (E side).coefficients t = coefficients side t)
    (hRegular : ∀ side t, t ∈ bumpDates (D.endBump N i) (date side) →
      ContDiffAt ℝ 1 (coefficients side) t)
    (hOffset : ∀ side t, t ∈ bumpDates (D.endBump N i) (date side) →
      2 * ‖grazingQuadratureVector ((E side).coefficients t)‖ * Real.sqrt C ≤ D.offset i) :
    ∃ a : Arm w L,
      a.start = start ∧ a.stop = stop ∧ a.P = levels N i K ∧ a.P = ⌊(N : ℝ)^(7/4:ℝ)⌋₊ ∧
      armPair (D.endBump N i) (date false) (date true) a.h ∧
      (∀ t, a.offset t = c.hbar / L * D.offset i * a.P * |a.h (t / L)|) ∧
      (∀ side t, t ∈ bumpDates (D.endBump N i) (date side) →
        a.cut t = pilotFrameNumberCut (E side).frame (C * levels N i K) ∧
        a.axis t ∈ Submodule.span ℝ (range ((E side).q K) ∪ range ((E side).p K)) ∧
        a.axis t = synthesis ((E side).q K) ((E side).p K) ((E side).coefficients t) ∧
        linearCut (E side).frame ((E side).coefficients t) (C * a.P) (a.cut t)
          (a.cut t * a.generator t * a.cut t)) ∧
      (∀ j, ContDiff ℝ 1 (a.H j)) ∧
      a.sample = pilotRegisterSample ∧ (∀ j : Fin a.P,
        a.weights j = pilotRegisterSample ((j.val : ℝ) / a.P) /
          Real.sqrt (∑ k : Fin a.P, pilotRegisterSample ((k.val : ℝ) / a.P)^2)) := by
  have hNp : 0 < N := by omega
  let F := fun side => pilotEndpointNumberCut (E side) (C * levels N i K)
  obtain ⟨hProjection, hNumber⟩ := pilotGrazing_numberCut_inputs E N i C K
  obtain ⟨hsmooth, hsupport, hsampled⟩ := pilotRegisterSample_inputs hN i hK hScale
  obtain ⟨a, haStart, haStop, haP, hLevels, hPair, hOff, hPowered, hHamiltonian, hSample, hWeights⟩ :=
    exists_pilotLiteralGrazingArm hL hNp D i hi hC hforward F date horder hDates hDisjoint
      hProjection hNumber coefficients hMatch hRegular hOffset
      pilotRegisterSample hsmooth hsupport hsampled
  refine ⟨a, haStart, haStop, haP, hLevels, hPair, hOff, ?_, hHamiltonian, hSample, hWeights⟩
  intro side t ht
  obtain ⟨hc, hs, ha, hcut⟩ := hPowered side t ht
  refine ⟨hc, hs, ha, ?_⟩
  rw [hc]
  exact hcut

/-- The stationary rim flight uses the same registered sample as the
grazing flights on its own rounded grid. -/
theorem exists_pilotRegisteredRimArm (hL : 0 < L) {N : ℕ} {M : ℝ}
    (hN : max 2 ⌈2 * M⌉₊ ≤ N)
    (D : PilotSettings.Design) (i : Fin 6) (hi : i.val < 2) (f : TT)
    {K : ℝ} (hK : 0 < K) (start : ℝ) {h₀ : ℝ → ℝ} (shape : ScalarModel.Stations.probeShape h₀)
    (train : RimBumpTrain h₀) (hScale : K ≤ M * frequency N i)
    {B : ℝ} (hB : ∀ s, |D.saturation s| ≤ B)
    (hOffset : ∀ j, B * |train.weight j| ≤ D.offset i) :
    ∃ a : Arm w L,
      a.start = start ∧ a.P = levels N i K ∧ a.P = ⌊(N : ℝ)^4 * gridScale N / K⌋₊ ∧
      K * (a.stop - a.start) = D.rimX (decide (i ≠ 0)) * gridScale N ∧
      a.h = (fun t => h₀ ((t-a.start)/(a.stop-a.start))/(a.stop-a.start)) ∧
      (∀ t, a.axis t = if i = 0 then Real.sqrt (c.hbar/K) • amplitude c.hbar ((f,0),0)
        else Real.sqrt (c.hbar*K) • amplitude c.hbar (0,f,0)) ∧
      (∀ t, a.cut t = 1) ∧
      (∀ t, a.generator t = (w.Φ (dilate L (a.axis t))).bounded
        (fun r => ↑(Real.sqrt a.P * D.saturation (r/Real.sqrt a.P)))) ∧
      RimLiteralOffset a train (D.offset i) ∧
      a.sample = pilotRegisterSample ∧ (∀ j : Fin a.P,
        a.weights j = pilotRegisterSample ((j.val : ℝ) / a.P) /
          Real.sqrt (∑ k : Fin a.P, pilotRegisterSample ((k.val : ℝ) / a.P)^2)) ∧
      (∀ j v, Continuous (fun t => a.U j t v)) ∧
      (∀ r < a.P, a.branch r =
        ∑ j, ((a.weights j / Real.sqrt a.P : ℝ) * cis (-2*Real.pi*r*j.val/a.P)) •
          unitaryOp (a.U j (L*a.stop))) := by
  have hNp : 0 < N := by omega
  obtain ⟨hsmooth, hsupport, hsampled⟩ := pilotRegisterSample_inputs hN i hK hScale
  exact exists_pilotStationaryRimArm hL hNp D i hi f hK start shape train pilotRegisterSample
    hsmooth hsupport hsampled hB hOffset

end QG.Scalar.Laboratory.NativePilotAdmission
