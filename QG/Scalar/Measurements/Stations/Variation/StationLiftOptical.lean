import QG.Scalar.Measurements.Stations.Variation.StationLiftFixed
import QG.Scalar.Measurements.Stations.Variation.StationLiftJacobian
import QG.Scalar.Measurements.Stations.Variation.StationLiftRadius
import QG.Scalar.Measurements.Stations.Optics.StationOpticalGraph
import QG.Scalar.Measurements.Stations.Readout.StationSeedDates

/-! Uniform fixed-probe variation over the closed box of marked diamonds. -/

noncomputable section

open Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory

namespace QG.Scalar.Measurements.Stations

open Canonical.Stations Canonical.Null
open Geometry.Dirichlet (StationaryEnergy)

set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b d τ ε : ℝ} {p : Param}
  {B : SeedBox e hχ b τ p} {C cap : ℝ} {O : Set Param} {F : Param × QuotientPoint → QuotientPoint}

private theorem stationLift_ray (A : StationOpticalDomain e χ τ ε O F)
    (B : SeedBox e hχ b τ p) (covers : closedBall p B.r ⊆ O) (hb : b < ε) (θ : Param)
    (hθ : θ ∈ closedBall p B.r) :
    let R := fun s => stationOpticalRadius e (B.z θ) (fun a => F (θ,a)) (b-s,s)
    R 0 = 0 ∧ R b = (B.D θ).rim ∧ ∀ s ∈ Icc 0 b, 0 < deriv R s := by
  have hSlice := A.slice θ (covers hθ)
  rw [← B.label θ (B.covers hθ)] at hSlice
  obtain ⟨S⟩ := hSlice
  obtain ⟨P,hSeed,hP⟩ := B.raw θ (B.covers hθ)
  obtain ⟨_,_,_,hSub,_,hDer,hZero,hEnd⟩ := S.incomingRadius hχ hSeed P hb
  rw [← hP]
  exact ⟨hZero,hEnd,fun s hs => hDer s (hSub hs)⟩

/-- Uniform affine Jacobians for any of the covered seed boxes, including
the outer face used for the time readings. -/
theorem StationOpticalDomain.jacobians (A : StationOpticalDomain e χ τ ε O F)
    (B : SeedBox e hχ b τ p) (covers : closedBall p B.r ⊆ O) (hb : b < ε)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    (hτ : 0 < τ) {H : Harmonics}
    (V : ∀ θ ∈ closedBall p B.r, Inverse H (B.D θ) true C)
    (I : Band) (hI : I.B ≤ 7*b/8) :
    ∃ K > (0:ℝ), ∀ θ ∈ closedBall p B.r, ∀ {X : ℝ → ℝ} {u v : QuotientPoint → ℝ},
      StationWaveCone 0 b (B.D θ).B X u v →
      (∀ s ∈ Icc 0 b, X ((B.D θ).affine
        (stationOpticalRadius e (B.z θ) (fun a => F (θ,a)) (b-s,s))) = s) →
      ∀ s ∈ Ioo 0 (B.D θ).B, K⁻¹ ≤ deriv X s ∧ deriv X s ≤ K := by
  obtain ⟨_,_,_,_,K,hK,hSec⟩ := B.station_secants E hLift hRadius hτ V I hI
  have ray := stationLift_ray A B covers hb
  obtain ⟨l,hl,Z,hZ,hRad⟩ := A.radialBounds B covers hb fun θ hθ => (ray θ hθ).2.2
  refine ⟨max (K*Z) l⁻¹, (mul_pos hK hZ).trans_le (le_max_left ..), ?_⟩
  intro θ hθ X u v cone back
  obtain ⟨h₀,h₁,_⟩ := ray θ hθ
  exact cone.jacobian (B.D θ) B.spans.1 hK hl hZ
    (fun hr hs hrs => (hSec ⟨θ,hθ⟩ hr hs hrs).2.2) h₀ h₁ (hRad θ hθ) back

private theorem stationLift_control {R : ℝ} {u v : QuotientPoint → ℝ}
    (hb : 0 < b) (h : StationWaveControl b (-b) R 9 u v) : StationWaveControl b 0 R 0 u v := by
  have ht : -b ≤ 0 := neg_nonpos.mpr hb.le
  constructor
  · intro q hq hs hx
    obtain ⟨hu,hv⟩ := h.regular q (ht.trans hq) hs hx
    exact ⟨hu.of_le (by norm_num),hv.of_le (by norm_num)⟩
  · intro q hq hs hx
    obtain ⟨ha,hl,hr,hJet⟩ := h.bounds q (ht.trans hq) hs hx
    exact ⟨ha,hl,hr,fun i hi => hJet i (by omega)⟩

/-- The full affine inverse on the same cone bounds the first term of
`stationVary_split` on every synthesis of either physical list. -/
theorem StationOpticalPair.fixed (A : StationOpticalPair B d ε cap O F)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    (hτ : 0 < τ) {H : Harmonics}
    (V : ∀ θ ∈ closedBall p B.r, Inverse H (B.D θ) true C)
    (I : Band) (hI : I.B ≤ 7*b/8) {R : ℝ} (hR : 1 ≤ R)
    (u v : Param × QuotientPoint → ℝ) :
    let P := B.prior hτ V I hI
    ∀ W : P.box → Label → ModeIndex → QuotientPoint → ℝ,
      (∀ θ : P.box, let u₀ := fun s => u (θ.val,s)
        let v₀ := fun s => v (θ.val,s)
        StationWaveControl b (-b) R 9 u₀ v₀ ∧ StationWaveWard d (-b) u₀ v₀ (W θ) ∧
        StationOpticalFace (V θ.val θ.property) (fun a => F (θ.val,a)) u₀ v₀ (W θ)) →
      ∀ L > (0:ℝ), ∃ M₁ > (0:ℝ),
        ∀ {N : ℕ} {Q : ℝ} {a : P.box → Amp} {J : P.box → ModeIndex → QuotientPoint → ℝ},
        0 < N → 0 ≤ Q → StationVarySynthesis c b W N L Q a J →
        ∀ θ φ : P.box, ∀ w, ∀ S : Finset ModeIndex,
          |∑ m ∈ S, stationVaryPair b (W θ) (J θ-J φ) w m| ≤
            M₁ * N * ‖θ.val-φ.val‖ * Real.sqrt Q * normAmp (amplitude c.hbar w) := by
  intro P W hW L hL
  have hb : 0 < b := B.spans.1
  obtain ⟨K₀,hK₀,hJac⟩ := A.patch.jacobians B A.covers
    (by linarith only [hb,A.lengths.1,A.lengths.2]) E hLift hRadius hτ V I hI
  have hC : 0 < C := zero_lt_one.trans_le (V p (mem_closedBall_self B.positive.1.le)).strict.1
  obtain ⟨M,hM,hFixed⟩ := stationLift_fixed hR
  refine ⟨4*C*Real.sqrt (K₀*M*L),by positivity,?_⟩
  intro N Q a J hN hQ h θ φ
  obtain ⟨hControl,hWard,X,hCone,hRead,hBack⟩ := hW θ
  exact hFixed (V θ.val θ.property) θ φ hb (stationLift_control hb hControl) hCone
    (hWard.restrict A.lengths.1.le (neg_nonpos.mpr hb.le)) hRead hK₀
    (hJac θ.val θ.property hCone hBack) hN hL.le hQ h

end QG.Scalar.Measurements.Stations
