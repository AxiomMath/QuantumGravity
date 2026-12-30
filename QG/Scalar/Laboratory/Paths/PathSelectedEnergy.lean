import QG.Scalar.Integration.Placement.RegisteredLatePowers
import QG.Scalar.Laboratory.Paths.PathHalfSelected
import QG.Scalar.Laboratory.Paths.PathPlacedInverse

/-! The three ordinary graph estimates used in the path and Newton experiments. -/

noncomputable section

open Set

namespace QG.Scalar.Laboratory

open ScalarModel Witness Boson QG.Approximation Scattering Fields
open Scattering.RadialRegistration (base Selection factor)
open Scattering.ParticleCalibration (Calibration Table)
open private powerOrder_trans from QG.Scalar.Integration.Placement.RelativeOrders

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {c : Constants} {A : CollisionData} (S : Selection c A) {σ : ℝ} {T : Table c}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower T)
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (b : PhysicalRadialBounds S.low U)
    {N q j₀ : ℕ} {ε : ℝ} {cube : WickVertexCubeFamily N}
    (Z : QG.Scalar.Integration.RegisteredSplitting.Choice c cube q ε j₀ S.design.windows)
    (Q : FactorMap (elementaryBoundary c))
    (F : FactorFamily (elementaryBoundary c)) {P : WeightedAxes} {m k : ℕ → ℕ}
    (p : CutPlan F.finalLaws P m) (s : CutPlan F.stopLaws P k)
    (o : OperatingData completedHilbert)

set_option quotPrecheck false in
local notation "E" => (elementaryBoundary c).boundary.fock.energy

include s in
/-- A single inverse placement loss of one sixth fits before the late inverse.
In the forward direction placement is used at one half. The regular and radial
factor after it also carry the sixteenth graph on the protected columns. -/
theorem path_selected_energy (hq : 1 ≤ q) (he : 0 ≤ ε)
    (hP : F.particle = cal.particle) (hR : F.radial = factor S.core b)
    (hZ : F.regular = Z.regular Q) (g : QG.Scalar.Integration.RegisteredLateGrowth F)
    {J₀ : ℝ} (hJ : 0 < J₀)
    (low : NewtonLowSquare (QG.Scalar.Integration.registeredFactors F p o) completedSectors J₀)
    {K δ : ℝ} (hK : 1 ≤ K)
    (forward : ∀ t ≥ (0:ℝ), ∀ v, boundedEnergy (base c) t v →
      boundedEnergy (base c) (K * (1+t)) (Q.map v))
    (hδ : 0 < δ) (fixed : ∀ v, boundedEnergy (base c) δ v → Q.map v = v)
    (inverse : QG.Scalar.Integration.PowerOrderOn E Q.map.symm univ 1 1)
    (place : QG.Scalar.Integration.PowerOrderOn E F.placement.map univ (1/2) (1/2))
    (reverse : QG.Scalar.Integration.PowerOrderOn E F.placement.map.symm univ 1 (5/6)) :
    PathFirstInverse (QG.Scalar.Integration.finalCut F p o) ∧ PathUpperCore (QG.Scalar.Integration.finalCut F p o) ∧
      QG.Scalar.Integration.PowerOrderOn E (F.regular.map.trans F.radial.map) univ 16 16 := by
  let ops := RadialRegistration.operating S.core o
  obtain ⟨R, _, _, _, ends, _⟩ := S.registeredLowerGain b F hR p o
  have radial {t : ℝ} (ht : 0 ≤ t) := QG.Scalar.Integration.registeredRadialProduct_power F p ops R (ends false) ht
  have regular {t : ℝ} (ht : 0 ≤ t) : QG.Scalar.Integration.PowerOrderOn E F.regular.map univ t t := by
    rw [hZ]
    exact powerOrder_trans (Z.orders ht).1
      (QG.Scalar.Integration.RegisteredSplitting.affine (x := base c) (U := Q.map) hK forward ht)
  have hz : QG.Scalar.Integration.PowerOrderOn E F.regular.map.symm univ 1 1 := by
    rw [hZ]
    exact Z.reverse Q zero_le_one inverse
  have half : (0 : ℝ) ≤ 1/2 := by norm_num
  have high : (0 : ℝ) ≤ 16 := by norm_num
  have cut := (g.forward p s o o half (radial half).1 (regular half) place).1
  exact ⟨pathFirstInverse_of_late p o g (radial zero_le_one).2 hz reverse,
    pathUpperCore_selected_forward Q hK forward hδ fixed S cal b Z hq he F p o hP hR hZ cut hJ low,
    powerOrder_trans (regular high) (radial high).1⟩

end QG.Scalar.Laboratory
