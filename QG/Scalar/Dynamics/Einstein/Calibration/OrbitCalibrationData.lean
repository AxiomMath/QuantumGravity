import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationCurve
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationReadExpansion

/-! Choose the raw coefficients and the two reading families once at
each scale. All later tests, dates and precision orders use this choice. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredContinuation (WindowTests)
open QG.Scalar.Laboratory (newtonWindowCost)
open scoped Classical ContDiff
set_option maxRecDepth 8192

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {W : Windows} {start D : ℝ} {first i : ℕ} {F : Table c}
    {L s : ℕ → ℝ} {d : ℕ → ℕ} {I : Set ℝ} {y : ℕ → ℝ → Amp}
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {power : ℕ}

local notation "Jc" => completedSectors.jointEnergy c.hbar 1
local notation "Core" => movingEnergyCore Jc
local notation "EndJ" => Module.End ℂ Core

/-- The data carried from one physical dyad into the summation over
the retained colour. T is the auxiliary compression and Z is the
bounded row in the actual gated operator. -/
structure OrbitCalibrationTerms (c : Constants) where
  T : Op completedHilbert
  Z : Op completedHilbert
  A : ℕ → ℝ → Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1))
  addend : Fin 2 → Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1))
  line : Fin 2 → ℝ → Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1))
  cost : ℕ → ℝ
  deriving Inhabited

def OrbitCalibrationData (W : Windows) (start D : ℝ) (first : ℕ) (F : Table c)
    (I : Set ℝ) (l : ℝ) (d : ℕ) (y : ℝ → Amp) (K : OrbitCalibrationTerms c) : Prop :=
  let j := W.stage (2^d)
  let f s := toAmp c (y s)
  let G : Op completedHilbert := gate (base c) W start D d
  let w := orbitCalibrationLeg c d j
  OrbitRawJet c 1 l (orbitCalibrationRadius c j d) f K.T (orbitCalibrationValues (F j) l (2^d))
      (orbitCalibrationRawPrice F j) K.A ∧
    ‖K.Z‖ ≤ orbitCalibrationRawPrice F j 0 ∧
    dyad (base c) W start D first F d = ((2:ℝ)^d)^2 • (G * K.Z * G) ∧
    (∀ s, let V := (completedSectors.displacement (l • f s)).trans (completedSectors.scaling l)
      ∀ v : Core, G (K.Z (V v.val)) =
        G (V ((∑ q ∈ Finset.range 8, ((l⁻¹:ℝ):ℂ)^q • K.A q s) v).val)) ∧
    (∀ p, 1 ≤ K.cost p) ∧
    (∃ hw, HighReadCurve c l (2^d) w hw I f ((j:ℝ)^34) K.addend K.line) ∧
    (∀ s ∈ I, ∀ p, HighReadCost c (orbitCalibrationSymbol j) l (2^d) w (f s)
      K.addend (fun q => K.line q s) p ((j:ℝ)^128) (K.cost p)) ∧
    ∀ p, (∀ s ∈ I, normAmp (weightAmp (labelWeight (2*p+324)) (f s)) ≤ j) →
      K.cost p ≤ orbitCalibrationReadPrice c j p

theorem orbit_calibration_data (cal : Calibration c W start D first F)
    (hI : IsCompact I) {l : ℝ} (hl : 1 ≤ l) {d : ℕ}
    (hd : d ∈ orbitCalibrationBank W first i l) {z : ℝ → Amp}
    (h : OrbitCalibrationCurve c I z) :
    ∃ K, OrbitCalibrationData W start D first F I l d z K := by
  let j := W.stage ((2:ℝ)^d)
  have he (s) := (h.energy s).2.1
  obtain ⟨T,Z,A,hRow,hZ,hDyad,hAct⟩ := orbit_calibration_dyad cal hl hd h.valid h.weighted
    h.continuous (fun s => (h.energy s).1)
    (fun s => pow_le_one₀ (Real.sqrt_nonneg _) (he s))
  have hRatio := ((orbitCalibrationBank.mem cal).mp hd).2.2.2
  obtain ⟨U,V,B,hB,hC,hCost,hPay,_⟩ := orbit_calibration_cost c j d hI hl hRatio
    h.valid h.weighted h.continuous.continuousOn h.moments (fun s _ => he s)
  exact ⟨⟨T,Z,A,U,V,B⟩,hRow,hZ,hDyad,hAct,hB,hC,hCost,hPay⟩

theorem OrbitCalibrationTrack.select (h : OrbitCalibrationTrack c I L y)
    (cal : Calibration c W start D first F) (hI : IsCompact I) (hL : Tendsto L atTop atTop)
    (i : ℕ) :
    ∃ K : ℕ → ℕ → OrbitCalibrationTerms c, ∀ᶠ n in atTop,
      ∀ d ∈ orbitCalibrationBank W first i (L n),
        OrbitCalibrationData W start D first F I (L n) d (y n) (K n d) := by
  choose! K hK using fun n d (hl : 1 ≤ L n) (hd : d ∈ orbitCalibrationBank W first i (L n))
    (hc : OrbitCalibrationCurve c I (y n)) => orbit_calibration_data cal hI hl hd hc
  refine ⟨K,?_⟩
  filter_upwards [h.curve,hL.eventually_ge_atTop 1] with n hc hl d hd
  exact hK n d hl hd hc

end QG.Scalar.Dynamics.Einstein
