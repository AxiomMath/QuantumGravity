import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingWeakCorrections
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingMarchWeak
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingMarchState

/-! Install the normalized velocities on the same signed chart and ordered frame. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology ContDiff Matrix

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet Fields QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient
open QG.Geometry QG.Geometry.Hamiltonian

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192

attribute [local instance] flightFrameTopology

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param} {B : SeedBox e hχ b τ center}

local notation "Time" => Param × ℝ
local notation "Slots" => Component → FourierLp
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)

/-- Both normalized remainders use the same inverse tangent and the same
unphased carrier. Each compact test may include a larger time interval. -/
def PilotGrazingMarchCorrections (F : EinsteinFlow c) (J : SeedPilotAnnulus B)
    (ρ ε : ℝ) (U : Out) (V : In) : Prop :=
  PilotGrazingCorrectionsOn F B ρ ε fun I a _ G p =>
    let y := fun t : Time => F.flow (energyData c (seedLabel c χ t.1)) t.2
    let H := fun t => baseDensityValues c (y t) (F.base.lift (y t))
    let z := fun t => flightFrameBase c (y t) (F.base.lift (y t))
    let v := pilotGrazingMarchState F χ a V G p
    let R := fun t => flightFrameNormalized c (z t) (H t) 159
    let test := fun (Z : Set Param) (n : ℕ) =>
      ∃ K : Set (Time), IsCompact K ∧ K ⊆ I ∧ Z ×ˢ Icc (0:ℝ) J.T ⊆ K ∧
        FlightFrameMarch K U R n v
    test (cthickening ρ (closedBall center B.r)) 25 ∧ test (closedBall center B.r) 41

/-- The threshold precedes the projection and both normalized tests.
The lower powers 20 and 36 after restoration give exactly the two
weak loads of the frozen and moving experiments. -/
theorem pilotGrazingMarchCorrections (F : EinsteinFlow c) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ > (0:ℝ), ∀ V : In,
    (∀ v : Slots, ∀ᵐ k ∂volume, frameRep (V v).val k =
      radialMeshFibreProjection k (fun a => v a k)) →
    ∃ U : Out, (∀ (u : amplitudeSpace) (i : Component), ⇑(U u i) =ᵐ[volume] fun k => frameRep u.val k i) ∧
    (∀ u : amplitudeSpace, V (U u) = u) ∧
    ∀ {x : Realized c} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param} {B : SeedBox e hχ b τ center}
      {ρ : ℝ} {J : SeedPilotAnnulus B},
      PilotGrazingMarchCorrections F J ρ ε U V → PilotGrazingWeakCorrections F J ρ κ V := by
  obtain ⟨d,hd,project⟩ := pilotGrazingMarchWeak F
  refine ⟨min ε d,lt_min hε hd,?_⟩
  intro V hV
  obtain ⟨U,hU,hVU,weak⟩ := project V hV
  refine ⟨U,hU,hVU,?_⟩
  intro x e χ hχ b τ center B ρ J tests O hO inside cover I K y H ψ A M p hI hK hKI
    hy hc hFreq hMetric hRoot hInv hSpeed hLog hJet hMatrix hN hRead
  have small (t : Time) (ht : t ∈ I) : SmoothEnergy (y t) ∧ xNorm 6 (y t) < ε :=
    ⟨(hy t ht).1,(lt_min_iff.mp (hy t ht).2).1⟩
  obtain ⟨n,C,g,N,G,hRot,hg,hG,hZero,⟨K₀,hK₀,hI₀,hZ₀,h₀⟩,⟨K₁,hK₁,hI₁,hZ₁,h₁⟩⟩ :=
    tests O hO inside cover hI hK hKI small hc hFreq hMetric hRoot hInv hSpeed hLog
      hJet hMatrix hN hRead
  have smooth (t : Time) (ht : t ∈ I) : SmoothEnergy (y t) ∧ xNorm 6 (y t) < d :=
    ⟨(hy t ht).1,(lt_min_iff.mp (hy t ht).2).2⟩
  have metric (t : Time) (ht : t ∈ I) (z : Space3) :
      ∃ s > (0:ℝ), (H t z).metric = s^4 • (1:Mat3) :=
    ⟨_,(hMetric t ht z).1,(hMetric t ht z).2.1⟩
  let v := pilotGrazingMarchState F χ (pilotGrazingCorrections g) V G p
  refine ⟨n,C,g,N,G,hRot,hg,hG,hZero,?_,?_⟩
  · apply pilotGrazingMarchState_load hI hLog hI₀ hZ₀
    exact weak hI hK₀ hI₀ smooth hc metric hJet hN 0 (by decide) v h₀
  · apply pilotGrazingMarchState_load hI hLog hI₁ hZ₁
    exact weak hI hK₁ hI₁ smooth hc metric hJet hN 8 (by decide) v h₁

end QG.Scalar.Measurements.Stations
