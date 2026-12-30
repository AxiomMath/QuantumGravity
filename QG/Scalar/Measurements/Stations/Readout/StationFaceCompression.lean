import QG.Scalar.Measurements.Stations.Readout.StationMarkLimits
import QG.Scalar.Measurements.Stations.StationNativeLimits
import QG.Scalar.Measurements.Stations.Readout.StationOrdinaryAccess

/-! Transfer from one ordinary register to the native and marked algebras
uniformly over the prescribed set of dates. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Boson QG.Scalar.Laboratory
open scoped Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b C : ℝ} {z : Label} {D : Diamond e b z} {H : Harmonics} {positive : Bool}

/-- A scalar character may be removed separately for each incident
amplitude. The vector convergence is uniform on the full date set. -/
def StationFlightLimit (w : Field x) (S : History → Tangent) (z : Label)
    (K : Set ℝ) : Prop :=
  ∀ g : Amp, Amplitude g → ∃ φ : ℝ × ℝ → ℂ, (∀ a, ‖φ a‖ = 1) ∧
    ∀ v, Tendsto (fun a : ℝ × ℝ => (φ a • (faceFlight w z a.1 a.2).pull
      (unitaryOp (w.W (dilate a.1 ((S [(z,a.2)]).direct g))))) v)
        ((atTop : Filter ℝ) ×ˢ 𝓟 K) (𝓝 (x.F.D g v))

/-- The finite matrix test on the commutant of the exterior is sufficient
for both complete simulations. The two approximating channels can be
chosen before all bounded tests at the indicated mark. -/
theorem stationFaceCompression (w : Field x) (V : Inverse H D positive C)
    (S : History → Tangent) (A : Set Profile) (hA : realClosed D.B A)
    (B : Shear c) (T : Sectors x.H) (white : WhiteBasis)
    (hx : x.θ.boundary = B.boundary T white)
    (hCP : ∀ (n : ℕ) (I : Iso (Dits n) x.H) (ε : ℝ), 0 < ε →
      StationFiniteCP I (generated (unitaryOp '' (x.F.D '' (V.f '' A))))
        (commutant (unitaryOp '' (x.F.D '' stationExterior (V.f '' A)))) ε)
    (K : Set ℝ) (hRet : StationFlightLimit w S z K) :
    FaceCompressionComparison w V S A K := by
  let M := commutant (unitaryOp '' (x.F.D '' stationExterior (V.f '' A)))
  refine faceCompressionComparison_of_common_algebra w V S A K M ?_
  intro n I δ hδ
  have hReg := hCP n I (δ / 2) (half_pos hδ)
  have hValid : ∀ F ∈ A, Amplitude (V.f F) := fun F hF => (V.norm F (hA.1 _ hF)).1
  obtain ⟨hN,hIn,hOut⟩ := stationNativeLimits w V A hA.1 B T white hx
  have hNative := stationOrdinaryAccess atTop x.F V.f A hValid
    (fun L => nativeAlgebra w V L A) hN hIn hOut I (half_lt_self hδ) hReg
  let l := (atTop : Filter ℝ) ×ˢ 𝓟 K
  have hL : ∀ᶠ a in l, 0 < a.1 := tendsto_fst.eventually (eventually_gt_atTop 0)
  obtain ⟨hM,hIn',hOut'⟩ := stationMarkLimits w V S A hA.1 l Prod.fst Prod.snd hL hRet
  have hMark := stationOrdinaryAccess l x.F V.f A hValid
    (fun a => (faceFlight w z a.1 a.2).pull '' atMark w V S a.1 a.2 A)
    hM hIn' hOut' I (half_lt_self hδ) hReg
  filter_upwards [hNative, eventually_prod_principal_iff.mp hMark] with L hN' hM' t ht
  exact ⟨hN'.2,hN'.1,(hM' t ht).2,(hM' t ht).1⟩

end QG.Scalar.Measurements.Stations
