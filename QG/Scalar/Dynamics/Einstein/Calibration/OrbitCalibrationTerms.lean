import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationData
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationProduct

/-! The same physical symbol supplies the scalar and the first two
coefficients, independently of the Taylor truncation at the gates. -/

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

variable {c : Constants}

local notation "Jc" => completedSectors.jointEnergy c.hbar 1
local notation "Core" => movingEnergyCore Jc
local notation "EndJ" => Module.End ℂ Core

def orbitCalibrationReading (c : Constants) (j a : ℕ) (l : ℝ) (f : Amp) : Fin 2 → ℝ :=
  fun u => newtonReading f l (2^a) (orbitCalibrationLeg c a j u)

def orbitCalibrationScalar (F : Table c) (j a : ℕ) (l : ℝ) (f : Amp) : ℝ :=
  (orbitCalibrationSymbol j (orbitCalibrationReading c j a l f))^2 *
    orbitCalibrationValues (F j) l (2^a) f

namespace OrbitCalibrationTerms

variable (K : OrbitCalibrationTerms c)

def readFirst (j a : ℕ) (l : ℝ) (z : ℝ → Amp) (s : ℝ) : EndJ :=
  newtonReadLayer (orbitCalibrationSymbol j) (orbitCalibrationReading c j a l (toAmp c (z s)))
    (fun u => K.line u s) 1

def readSecond (j a : ℕ) (l : ℝ) (z : ℝ → Amp) (s : ℝ) : EndJ :=
  let x := orbitCalibrationReading c j a l (toAmp c (z s))
  newtonReadLayer (orbitCalibrationSymbol j) x K.addend 1 +
    newtonReadLayer (orbitCalibrationSymbol j) x (fun u => K.line u s) 2

def readPoly (j a : ℕ) (l : ℝ) (z : ℝ → Amp) (k : ℕ) (s : ℝ) : EndJ :=
  let e : ℂ := (l⁻¹:ℝ)
  newtonReadPolynomial (orbitCalibrationSymbol j) (orbitCalibrationReading c j a l (toAmp c (z s)))
    (fun u => e • K.line u s + e^2 • K.addend u) k

def rawPoly (l : ℝ) (s : ℝ) : EndJ :=
  ∑ q ∈ Finset.range 8, ((l⁻¹:ℝ):ℂ)^q • K.A q s

def first (F : Table c) (j a : ℕ) (l : ℝ) (z : ℝ → Amp) (s : ℝ) : EndJ :=
  let f := toAmp c (z s)
  newtonCubicFirst (orbitCalibrationSymbol j (orbitCalibrationReading c j a l f))
    (orbitCalibrationValues (F j) l (2^a) f) (K.readFirst j a l z s) (K.A 1 s)

def second (F : Table c) (j a : ℕ) (l : ℝ) (z : ℝ → Amp) (s : ℝ) : EndJ :=
  let f := toAmp c (z s)
  newtonCubicSecond (orbitCalibrationSymbol j (orbitCalibrationReading c j a l f))
    (orbitCalibrationValues (F j) l (2^a) f) (K.readFirst j a l z s) (K.readSecond j a l z s)
    (K.A 1 s) (K.A 2 s)

def polynomial (j a : ℕ) (l : ℝ) (z : ℝ → Amp) (k : ℕ) (s : ℝ) : EndJ :=
  let P := K.readPoly j a l z k s
  P * K.rawPoly l s * P

end OrbitCalibrationTerms

end QG.Scalar.Dynamics.Einstein
