import QG.Scalar.Laboratory.Paths.PathHalfInner
import QG.Scalar.Laboratory.Paths.PathHalfPlacement
import QG.Scalar.Laboratory.Paths.PathHalfRadial
import QG.Scalar.Laboratory.Paths.PathMomentumNewton

/-! The reset and the Newton bill on the registered eight maps. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Witness Boson QG.Approximation Scattering Fields
open Scattering.RadialRegistration (base Selection factor)
open Scattering.ParticleCalibration (Calibration Table)

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N q j₀ : ℕ} {ε : ℝ} {cube : WickVertexCubeFamily N}
    (Q : FactorMap (elementaryBoundary c))
    {K d : ℝ} (hK : 1 ≤ K)
    (forward : ∀ a ≥ (0:ℝ), ∀ v, boundedEnergy (base c) a v →
      boundedEnergy (base c) (K * (1+a)) (Q.map v))
    (hd : 0 < d) (fixed : ∀ v, boundedEnergy (base c) d v → Q.map v = v)

include hK forward hd fixed

/-- The two colour flows and the actual outer map in chronological order.
Above the fixed window the affine sublevel bound suffices. -/
theorem pathHalfEnergy_regular {W : Canonical.RadialDelay.Windows}
    (Z : QG.Scalar.Integration.RegisteredSplitting.Choice c cube q ε j₀ W) (hq : 1 ≤ q) (he : 0 ≤ ε) :
    PathHalfEnergy (completedSectors.fock c.hbar).energy (Z.regular Q).map := by
  have shift := QG.Scalar.Integration.RegisteredSplitting.affine (x := base c) (U := Q.map) hK forward
    (by norm_num : 0 ≤ (1/2 : ℝ))
  apply (pathHalfEnergy_of_accurate hq he Z.forward).trans (V := Q.map)
  apply pathHalfEnergy_of_low (elementaryBoundary c).free.positive hd shift
  refine ⟨1, zero_le_one, ?_⟩
  intro v y hv hy
  rw [fixed v hv, one_mul]
  exact ⟨y, hy, le_rfl⟩

variable {A : CollisionData} (S : Selection c A) {σ : ℝ} {T : Table c}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower T)
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (b : PhysicalRadialBounds S.low U)
    (Z : QG.Scalar.Integration.RegisteredSplitting.Choice c cube q ε j₀ S.design.windows) (hq : 1 ≤ q) (he : 0 ≤ ε)
    (F : FactorFamily (elementaryBoundary c)) {P : WeightedAxes} {m : ℕ → ℕ}
    (p : CutPlan F.finalLaws P m) (o : OperatingData completedHilbert)
    (hP : F.particle = cal.particle) (hR : F.radial = factor S.core b)
    (hZ : F.regular = Z.regular Q)

include hq he hP hR hZ

/-- The mass-normalized operator-domain price at these maps. Apply
`PathUpperCore.form` to price all vectors, including the reset blank. -/
theorem pathUpperCore_selected_forward
    (cut : PathForward (QG.Scalar.Integration.finalCut F p o) (1/2)) {J₀ : ℝ} (hJ : 0 < J₀)
    (low : Fields.NewtonLowSquare (QG.Scalar.Integration.registeredFactors F p o) completedSectors J₀) :
    PathUpperCore (QG.Scalar.Integration.finalCut F p o) := by
  have h := (F.finalLaws.registeredAssignment p o (QG.Scalar.Integration.registeredFactors F p o) rfl rfl).1.2.2
  have regular : PathHalfEnergy (completedSectors.fock c.hbar).energy F.regular.map := by
    rw [hZ]
    exact pathHalfEnergy_regular Q hK forward hd fixed Z hq he
  have radial := pathHalfEnergy_selected_radial F p o S cal b hP hR
  exact pathUpperCore_of_low_square_forward h cut regular radial rfl hJ low

variable (orders : QG.Scalar.Integration.RegisteredCutOrders (QG.Scalar.Integration.finalCut F p o))

include orders

/-- Specialize the selected price to the registered cut orders. -/
theorem pathUpperCore_selected {J₀ : ℝ} (hJ : 0 < J₀)
    (low : Fields.NewtonLowSquare (QG.Scalar.Integration.registeredFactors F p o) completedSectors J₀) :
    PathUpperCore (QG.Scalar.Integration.finalCut F p o) :=
  pathUpperCore_selected_forward Q hK forward hd fixed S cal b Z hq he F p o hP hR hZ
    (orders.forward (1/2) (by norm_num)) hJ low

/-- The calibrated radial comparison, outer transfer, registered orders and the Newton
placement margin pay the true energy throughout Theorem 7. All generator and timing tests
refer to this very same sourced slab. -/
theorem entanglement_selected {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)
    (low : Fields.NewtonLowSquare (QG.Scalar.Integration.registeredFactors F p o) completedSectors
      (Barriers.threshold c (D.e.bound * D.e.small)))
    (value : MomentumValue (D.field F p o) completedSectors)
    (fit : NewtonTrialFits (D.background F p o) D.S D.δ
      (NewtonLowEnergyFit (D.field F p o) (D.background F p o) completedSectors)) :
    Canonical.Entanglement (D.field F p o) c.G := by
  have upper := pathUpperCore_selected Q hK forward hd fixed S cal b Z hq he F p o hP hR hZ
    orders (Barriers.threshold_pos c _) low
  exact entanglement_momentum_registered D F p o upper fit
    (orders.inverse (1/2) (by norm_num)) value

end QG.Scalar.Laboratory
