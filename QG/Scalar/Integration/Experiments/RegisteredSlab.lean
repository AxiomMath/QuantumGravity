import QG.Witness.Elementary
import QG.Scalar.Integration.Charts.CommonEinsteinSlab
import QG.Scalar.Geometry.Flow.SourcedEntrance
import QG.Scalar.Fields.Peierls.WaitCausalPhase
import QG.Scalar.Fields.Peierls.WaitRestoredTransport
import QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointHamiltonian
import QG.Scalar.Measurements.Survey.Apparatus.PilotSingletonTangent

/-! Choose all signed wait, pilot and source margins before the two
registrations. The Einstein gradient and its linearization are those
of the original stationary solve. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Interval Matrix.Norms.Frobenius

namespace QG.Scalar.Integration

open ScalarModel Boson Witness QG.Approximation Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Geometry.DifferenceProof Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2200000

variable {c : Constants}

/-- The full signed conclusion of wait_causalDifference_stationary_transport.
One transport works for every source, date and tangent on the same wait. -/
def SignedGreen (F : Geometry.EinsteinFlow c) {x : Realized c} (e : Canonical.Background x)
    (K : ℝ) : Prop :=
    ∀ {d : History} {i : ℕ}, Canonical.Regular e d → i < d.length →
    let I := interior d i
    let g := Canonical.waitMetric e d i
    let φ := Canonical.waitScalar e d i
    let y := Canonical.segment e d i
    ∃ R : ℝ → Tangent,
      (∀ t ∈ uIcc 0 (waitTime d i), TangentBound K (R t)) ∧
      (∀ a, Amplitude a → ContinuousOn (fun t => ampLp ((R t).inverse a))
        (uIcc 0 (waitTime d i))) ∧
      (∀ (S : History → Tangent), Canonical.Linearizes e S →
        ∀ t ∈ uIcc 0 (waitTime d i), ∀ f, Amplitude f →
          (S (atDate d i t)).inverse f =ᵐ[volume]
            (S (d.take i)).inverse ((R t).inverse f)) ∧
      ∀ J, CompleteSource g φ I J →
        ∃ ret adv, Green c g φ I J ret true ∧ Green c g φ I J adv false ∧
          WaitSpatialCarrier d i ret ∧ WaitSpatialCarrier d i adv ∧
          ∃ u : ℝ → Potential 2, ContDiffOn ℝ ∞ u I ∧
            ContDiffOn ℝ ∞ (fun p : Four => auxShift p.2 ((0,u p.1) : Auxiliary 2))
              (I ×ˢ univ) ∧
            let W := Null.movePoints g φ (ret - adv) (wait_flatGaugeCorrectionVector e d i u)
            let Z (t : ℝ) (z : Space3) := boundaryLegendreDirection c g φ W (t,z)
            (∀ p : Four, p.1 ∈ I → HasDerivAt
              (fun s : ℝ => fieldEq c (g + s • W.1) (φ + s • W.2) p) 0 0) ∧
            ∃ f : ℝ → Amp, Canonical.SliceDual e d i J f ∧ (∀ t, Probe c (f t)) ∧
              (∀ m, ContDiff ℝ ∞ (fun t => ampLp (probeWeight c m (f t)))) ∧
              (∀ t ∉ Prod.fst '' locus J, f t = 0) ∧
              let J₀ := ∫ s in min 0 (waitTime d i)..max 0 (waitTime d i),
                ampLp ((R s).inverse (f s))
              J₀ ∈ screenSpace ∧
              ∀ t ∈ I, ∃ (hZ : CanonicalDirectionL2 (Z t)) (v : Amp)
                (a : Space3 → ℂ) (Y : Axis → Space3 → ℂ),
                AmpCore c v ∧
                canonicalConfigFourier hZ =ᵐ[volume] boundaryMetricSpectrum c
                  (boundaryPositionSpectrum v) a ∧
                canonicalMomentumFourier hZ =ᵐ[volume] boundaryADMMomentumSpectrum c
                  (boundaryMomentumSpectrum v) Y ∧
                J₀ = -ampLp ((R t).inverse (toAmp c v)) ∧
                let P : FieldInput := (coordinates 2 (y t), F.base.w (coordinates 2 (y t)))
                let V := stationarySliceChartDirection F.base (y t) v
                (∀ z : Space3, Z t z = candidateRayVelocity c v V.2 z ∧
                  W.1 (t,z) = sliceChartMetricTangent c P V z ∧
                  W.2 (t,z) = sliceChartScalarTangent V z) ∧
                ∀ {Q : Source} {h : ℝ → Amp}, CompleteSource g φ I Q →
                  Canonical.SliceDual e d i Q h →
                  sourcePairAt g Q W t = 2 * c.hbar * (pairAmp (toAmp c v) (h t)).im

/-- The singleton tangent is the one selected for the histories. The
Hessian radius precedes the choice of every order-three bound M. -/
structure PilotBounds (F : Geometry.EinsteinFlow c) {C : Chart c}
    (e : Canonical.Evolution C) (S : History → Tangent) : Prop where
  size : e.small ≤ F.size
  time : e.time ≤ F.time
  singletons : ∃ K ≥ 1,
    ∀ {z : Label} {T : ℝ}, Canonical.Regular e [(z, T)] →
    ∃ R : ℝ → Tangent,
      (∀ t ∈ uIcc (0 : ℝ) T, TangentBound K (R t) ∧
        (∀ a, Amplitude a → (S [(z, t)]).direct a =ᵐ[volume] (R t).direct a) ∧
        (∀ v, AmpCore c v → (S [(z, t)]).direct (toAmp c v) =ᵐ[volume]
          toAmp c (F.tangent (energyData c z) v t))) ∧
      ∀ a, Amplitude a → ContinuousOn (fun t => ampLp ((S [(z, t)]).direct a)) (uIcc 0 T)
  intervals : ∃ K ≥ 1, ∀ {δ : ℝ} {x : Amp},
    δ ∈ Ioc 0 e.small → SmoothEnergy x → xNorm 6 x ≤ δ →
      F.TangentInterval K x (F.time / δ)
  hessian : ∃ r > 0, r ≤ F.gradient.radius ∧ e.small ≤ r / (2 * F.growth) ∧
    ∀ M ≥ 0, ∃ A > 0, ∀ {y v : Amp}, inBall r y → SmoothEnergy y →
      xNorm 3 y ≤ M → SmoothEnergy v →
      normAmp (F.gradient.linearization y v) ≤ A * normAmp v ∧
        xNorm 1 (F.gradient.linearization y v) ≤ (4 * A) * xNorm 1 v

/-- The selected branch A supplies the actual dependent source lift.
The prescribed caps are independent of the cut plans, clocks and tests. -/
structure RegisteredSlab (c : Constants) (r₀ cap horizon : ℝ) where
  A : Geometry.EinsteinFlow c
  e : Canonical.Evolution (QG.Geometry.einsteinChart c)
  S : History → Tangent
  P : PhysicalSourcedLift A.base e.stationaryBranch.auxRadius
  flow : e.flow = (solveEinsteinFlow c).flow
  base : A.base = (solveEinsteinFlow c).base
  lift : e.lift = A.base.lift
  gradient : e.grad = A.gradient.grad
  grad : e.grad = (solveEinsteinFlow c).gradient.grad
  linearization : A.gradient.linearization = (solveEinsteinFlow c).gradient.linearization
  radius : e.radius = A.radius
  radius_le : e.radius ≤ r₀
  size_le : e.small ≤ cap
  time_le : e.time ≤ horizon
  branch : e.flow = A.flow ∧ e.small ≤ A.size ∧ e.time ≤ A.time
  linearizes : Canonical.Linearizes e S
  bounded : ∀ D, Canonical.GoodFamily e D → ∃ B ≥ 1, ∀ h ∈ D, TangentBound B (S h)
  finite : Canonical.FiniteDependence (x := (elementaryInputs c).witness) e
  interior : e.bound * e.small < min e.radius (P.radius / 2)
  δ : ℝ
  entranceSize : δ ∈ Ioo 0 e.small
  s : ℝ
  positive : 0 < s
  chart : s ≤ (QG.Geometry.einsteinChart c).radius
  entrance : ∀ z, smallData s z → X 6 (energyData c z) ∧ xNorm 6 (energyData c z) ≤ δ ∧
    inBall e.radius (energyData c z) ∧
    |e.E (energyData c z) - QG.Geometry.freeEnergy z| ≤ (1/2 : ℝ) * QG.Geometry.freeEnergy z
  pilot : PilotBounds (solveEinsteinFlow c) e S
  greenBound : ℝ
  greenPos : 1 ≤ greenBound
  green : ∀ {x : Realized c} (b : Canonical.Background x),
    b.flow = e.flow → b.lift = e.lift → b.radius ≤ e.radius → b.small ≤ e.small →
    b.time ≤ e.time → SignedGreen (solveEinsteinFlow c) b greenBound
  causal : ∀ {x : Realized c} (w : Field x) (b : Canonical.Background x),
    b.flow = e.flow → b.lift = e.lift → b.radius ≤ e.radius → b.small ≤ e.small →
    b.time ≤ e.time → Canonical.Linearizes b S → MarkedCharacteristics w b S →
    Canonical.FiniteDependence b → Canonical.CausalPhase w b

variable {r₀ cap horizon : ℝ}

theorem exists_registeredSlab (c : Constants) (hr₀ : 0 < r₀)
    (hcap : 0 < cap) (hhorizon : 0 < horizon) :
    Nonempty (RegisteredSlab c r₀ cap horizon) := by
  let E := solveEinsteinFlow c
  obtain ⟨r, hr, _, d, hd, _, τ, hτ, _, hPhase⟩ :=
    Fields.EinsteinFlow.causalPhase_of_characteristics E
  obtain ⟨r', hr', _, d', hd', _, τ', hτ', _, K, hK, hGreen⟩ :=
    Fields.EinsteinFlow.wait_causalDifference_stationary_transport E
  obtain ⟨d₁, hd₁, h₁, T, hT, hTE, B, hB, hPilot⟩ :=
    QG.Scalar.Laboratory.NativePilotAdmission.matchedEinstein_singleton_direct E
  obtain ⟨d₂, hd₂, _, D, hD, hIntervals⟩ := E.tangent_intervals
  obtain ⟨ρ, hρ, hρE, hHessian⟩ := QG.Scalar.Laboratory.NativePilotAdmission.pilotHessian_orderOne E.gradient
  have hgrowth : 0 < E.growth := zero_lt_one.trans_le (E.bound_ge_one.trans E.sizes.2.2.1)
  have hρ' : 0 < ρ / (2 * E.growth) := div_pos hρ (by positivity)
  obtain ⟨A, hFlowA, hBaseA, hGradA, hLinA, hRA, hDA, hTA⟩ :=
    exists_einsteinFlow_with_gradient E (lt_min hr₀ (lt_min hr hr'))
      (lt_min hcap (lt_min hd (lt_min hd' (lt_min hd₁ (lt_min hd₂ hρ')))))
      (lt_min hhorizon (lt_min hτ (lt_min hτ' hT)))
  obtain ⟨e, S, P, hf, hl, hg, hR, hSize, hTime, hS, hBound, hFinite, hSource,
    δ, hδ, s, hs, hsC, hEntrance⟩ :=
    A.sourcedWeightedEntrance (elementaryInputs c).witness rfl A.sizes.1 A.sizes.2.1
  have hFlow := hf.trans hFlowA
  have hLift : e.lift = E.base.lift := by simpa only [hBaseA] using hl
  have hRadius := hR.le.trans hRA
  have hSmall := hSize.trans hDA
  have hWait := hTime.trans hTA
  simp only [le_min_iff] at hRadius hSmall hWait
  obtain ⟨hr₀e, hre, hr'e⟩ := hRadius
  obtain ⟨hc, hde, hd'e, h₁e, h₂e, hρe⟩ := hSmall
  obtain ⟨ht, hτe, hτ'e, hTe⟩ := hWait
  refine ⟨⟨A, e, S, P, hFlow, hBaseA, hl, hg, hg.trans hGradA, hLinA, hR, hr₀e, hc, ht,
    ⟨hf, hSize, hTime⟩, hS, hBound, hFinite, lt_min e.positive.2.2.2.2 hSource,
    δ, hδ, s, hs, hsC, hEntrance, ?_, K, hK, ?_, ?_⟩⟩
  · exact ⟨h₁e.trans h₁, hTe.trans hTE,
      ⟨B, hB, hPilot e hFlow h₁e hTe S hS⟩,
      ⟨D, hD, fun h => hIntervals ⟨h.1, h.2.trans h₂e⟩⟩, ⟨ρ, hρ, hρE, hρe, hHessian⟩⟩
  · intro x b hbf hbl hbr hbd hbt
    exact hGreen b (hbr.trans hr'e) (hbf.trans hFlow) (hbl.trans hLift)
      (hbd.trans hd'e) (hbt.trans hτ'e)
  · intro x w b hbf hbl hbr hbd hbt
    exact hPhase w b (hbf.trans hFlow) (hbl.trans hLift) (hbr.trans hre) (hbd.trans hde)
      (hbt.trans hτe) S

namespace RegisteredSlab
variable (D : RegisteredSlab c r₀ cap horizon)

theorem lift_eq : D.e.lift = (solveEinsteinFlow c).base.lift := by
  rw [D.lift, D.base]

/-- The very source used for the stress reading, on either signed wait. -/
theorem sourced {y : Amp} {a t : ℝ} (hy : SmoothEnergy y) (hSize : xNorm 6 y ≤ a)
    (ha : a ∈ Ioc 0 D.e.small) (ht : |t| ≤ D.e.time / a) :
    let u := D.e.flow y t
    SmoothEnergy u ∧ inBall (min D.e.radius (D.P.radius / 2)) u ∧
      realizeAux (D.P.lift (coordinates 2 u, 0)) = D.e.lift u :=
  sourcedFlow_interior D.e D.P D.lift (lt_min_iff.mp D.interior).2 hy hSize ha ht

end RegisteredSlab
end QG.Scalar.Integration
