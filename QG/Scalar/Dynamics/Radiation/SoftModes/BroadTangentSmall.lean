import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadShellTangent
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadTangentStages
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadTangentUniform
import QG.Scalar.Dynamics.Radiation.SoftModes.SharpBroadSumPrice
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadCentreGain

/-! Uniform tangent and velocity estimates from the entrance amplitude on the signed path. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N} {w : SplittingWindows N c}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "Ec" => (completedSectors.fock c.hbar).energy
set_option quotPrecheck false in
local notation "CoreJ" => movingEnergyCore Jc
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ CoreJ
set_option quotPrecheck false in
local notation "CoreE" => movingEnergyCore Ec
set_option quotPrecheck false in
local notation "EndE" => Module.End ℂ CoreE


open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Einstein (JointColumn)
open scoped Classical

set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

variable {j₀ visible : ℕ} {η E₀ δ a : ℝ} {W : Windows}
    {Z : Choice c C 25 η j₀ W} {L : ℕ → ℝ} {i j : ℕ → ℕ} {y : ℕ → Amp}

variable {b : Bool} {t : ℝ} {p g : ℕ → ℝ → Amp} {α : ℕ → ℝ → ℝ}

/-- Uniformly on a bounded set of amplitude and second energy norm,
the same estimate controls the signed velocity and its differential. -/
theorem broad_tangent_small (C : WickVertexCubeFamily N)
    (hw : QG.Scalar.Integration.RegisteredSplitting.Scheduled W j₀ w)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (W.stage l) ≤ l)
    (hL : Tendsto L atTop atTop) (hj : Tendsto j atTop atTop)
    (hm : ∀ᶠ n in atTop, (r (j n))^(2/3:ℝ) ≤ (L n)^(98/100:ℝ))
    (hδ : 0 < δ) (ha : 0 < a) (H : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {y : Amp}, SmoothEnergy y → xNorm 2 y ≤ H → normAmp (toAmp c y) ≤ H →
      ∀ {b : Bool} {g : Amp} {α : ℝ} {hl : 1 ≤ L n} {hf : Amplitude (toAmp c y)},
        BroadSymbol C w δ a (j n) b hl hf α g →
        c.hbar/L n * normAmp g ≤ ε ∧ ∀ I : Finset ℕ,
          (∀ i, i ∈ I ↔ newtonRawKeep w.d b (j n) i ∧ r (w.d+i) ≤ (L n)^32) →
          BroadTangentBound (broadSumHessian C w δ a (j n) I hl hf) ε := by
  obtain ⟨K,hK⟩ := broad_shell_tangent C w hδ ha H
  have hε' : 0 < ε/16 := by positivity
  filter_upwards [broad_tangent_stages hw hL hPay K hε',
    broad_tangent_meeting (c := c) hL hj hm] with n hStage hScale
  intro y hy hY hN b G A hl hf hS
  have hPrice (I : Finset ℕ)
      (hI : ∀ i, i ∈ I ↔ newtonRawKeep w.d b (j n) i ∧ r (w.d+i) ≤ (L n)^32) :=
    broad_tangent_sum_price hε'.le hS hI fun i hlo hhi =>
      hK hl hε'.le hy hf hY hN (j n) i (hScale _ hlo)
        (hStage i hlo hhi).1 (hStage i hlo hhi).2
  have he : 16*(ε/16) = ε := by ring
  obtain ⟨I,hI,_⟩ := hS
  exact ⟨(hPrice I hI).2.trans_eq he,fun J hJ => (hPrice J hJ).1.mono he.le⟩

/-- The centre can start anywhere in a fixed amplitude ball. The
eventual estimate applies also to signed and zero durations. -/
theorem broad_tangent_path (hw : QG.Scalar.Integration.RegisteredSplitting.Scheduled W j₀ w)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (W.stage l) ≤ l)
    (hL : Tendsto L atTop atTop) (hj : Tendsto j atTop atTop)
    (hm : ∀ᶠ n in atTop, (r (j n))^(2/3:ℝ) ≤ (L n)^(98/100:ℝ))
    (hδ : 0 < δ) (ha : 0 < a) (hy : BroadColourLabels c W L t p)
    (hc : ∀ᶠ n in atTop, BroadColourCentre C w δ a (j n) b (L n) t (p n) (g n) (α n))
    {H : ℝ} (hi : ∀ᶠ n in atTop, normAmp (toAmp c (p n 0)) ≤ H) :
    ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ uIcc 0 t,
      normAmp (toAmp c (p n s)) ≤ H+1 ∧
      normAmp (toAmp c (p n s) - toAmp c (p n 0)) ≤ ε ∧
      ∀ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (p n s))) (I : Finset ℕ),
        (∀ i, i ∈ I ↔ newtonRawKeep w.d b (j n) i ∧ r (w.d+i) ≤ (L n)^32) →
        BroadTangentBound (broadSumHessian C w δ a (j n) I hl hf) ε := by
  intro ε hε
  obtain ⟨B,_,hB⟩ := hy.uniformBound 2
  let P := min ε (min ε 1 * c.hbar / (|t| + 1))
  have hP : 0 < P := by dsimp only [P]; positivity [c.quantum]
  have ht : P * |t| < min ε 1 * c.hbar :=
    (mul_lt_mul_of_pos_left (lt_add_of_pos_right |t| zero_lt_one) hP).trans_le
      ((le_div_iff₀ (by positivity : 0 < |t| + 1)).mp (min_le_right ..))
  have ht' : P * |t| < c.hbar := ht.trans_le
    (mul_le_of_le_one_left c.quantum.le (min_le_right ..))
  have hε' : P * |t| / c.hbar ≤ ε :=
    (div_le_iff₀ c.quantum).mpr (ht.le.trans (mul_le_mul_of_nonneg_right
      (min_le_left ..) c.quantum.le))
  filter_upwards [hc,hi,hB,hL.eventually_ge_atTop 1,
    broad_tangent_small C hw hPay hL hj hm hδ ha (max B (H+1)) hP]
      with n hC hI hB hl hSmall
  have hGain := hC.gain hl hI hP ht' (fun s hs hN => by
    obtain ⟨hY,_,hS⟩ := hC.symbol s hs
    exact (hSmall hY ((hB s hs).trans (le_max_left ..))
      (hN.trans (le_max_right ..)) hS).1)
  intro s hs
  obtain ⟨hN,hChange⟩ := hGain s hs
  refine ⟨hN,hChange.trans hε',?_⟩
  intro hl' hf I hI
  obtain ⟨hY,_,hS⟩ := hC.symbol s hs
  exact ((hSmall hY ((hB s hs).trans (le_max_left ..))
    (hN.trans (le_max_right ..)) hS).2 I hI).mono (min_le_left ..)

end QG.Scalar.Dynamics.Radiation
