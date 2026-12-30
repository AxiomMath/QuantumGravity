import QG.Scalar.Integration.Experiments.RegisteredCommonChart
import QG.Scalar.Geometry.Spacetime.ShortSignedEntrance
import QG.Scalar.Laboratory.NewtonOpening
import QG.Spectral.Powers

/-! Theorem 7 on the registered slab. The signed box precedes the choice of measurement
accuracy and laboratory scale. The only quantum inputs are the opening residual and the
marked readings on the seven Newton rays. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Integration.RegisteredSlab

open ScalarModel Boson Witness QG.Approximation QG.Scalar.Geometry
open QG.Canonical.BH.RegularFlow QG.Scalar.Geometry.Dirichlet
open private openingLabels from QG.Scalar.Laboratory.NewtonOpeningBills

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {c : Constants} {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)

/-- Short signed motion with the selected source and a uniform restart
margin. The opening-only pulse uses the same box as all terminal rays. -/
theorem newtonBox (p q f : Test) :
    ∃ a₀ > (0 : ℝ), ∃ T > (0 : ℝ), ∃ η > (0 : ℝ),
      ∀ i j z, z ∈ [momentumPulse p, configPulse f, fairSign j • momentumPulse q,
        fairSign i • momentumPulse p + fairSign j • momentumPulse q] → ∀ a, |a| ≤ a₀ →
        smallData D.s (a • z) ∧ ShortSignedEntrance D.e D.S (a • z) D.δ T ∧
        ∀ t, |t| ≤ T →
          let u := D.e.flow (energyData c (a • z)) t
          Canonical.validStarts D.e [(a • z,t)] η ∧
          inBall (min D.e.radius (D.P.radius / 2)) u ∧
          realizeAux (D.P.lift (coordinates 2 u, 0)) = D.e.lift u := by
  let Z (k : Bool × Bool × Fin 4) : Label := (openingLabels p q f k.1 k.2.1).get k.2.2
  obtain ⟨a₀, ha, T, hT, η, hη, hBox⟩ := shortSignedEntrance_finiteRays D.e D.linearizes
    D.positive D.chart D.entranceSize (fun z hz => (D.entrance z hz).2.1) Z
  refine ⟨a₀, ha, T, hT, η, hη, fun i j z hz a ha' => ?_⟩
  obtain ⟨k, rfl⟩ := List.mem_iff_get.mp (show z ∈ openingLabels p q f i j from hz)
  obtain ⟨hs, h, hv⟩ := hBox (i,j,k) a ha'
  exact ⟨hs, h, fun t ht => ⟨hv t ht, (D.sourced (Canonical.CarrierLabels.smoothLabels c _)
    h.entrance h.size (ht.trans h.horizon.2.le)).2⟩⟩

variable {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)

/-- The opening estimate on the actual graph. The small interval is chosen before the
tolerance. Domain, entrance and chart matching are supplied by the registration. -/
def OpeningResidual : Prop :=
  ∀ z, smallData D.s z → ∀ a : Label, ∃ d > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ L in atTop,
    ∀ u ∈ Icc (-d) d,
      let v := z + u • a
      smallData D.s v → ShortSignedEntrance D.e D.S v D.δ 0 →
      ∀ y, Graph (D.final F p o).D.energy.operator (launch (D.field F p o) v L) y →
        ‖y - (L * D.e.E (energyData c v)) • launch (D.field F p o) v L‖ < L * ε

theorem kicks (h : D.OpeningResidual F p o) :
    QG.Scalar.Laboratory.NewtonKicks (D.field F p o) (D.background F p o) := by
  intro z hz _ a
  obtain ⟨d, hd, hd₀⟩ := shortSignedEntrance_affineLabels D.e D.linearizes D.chart
    D.entranceSize (fun v hv => (D.entrance v hv).2.1) (le_refl (0 : ℝ))
    (by rw [zero_mul]; exact D.e.positive.2.2.1) hz a
  obtain ⟨r, hr, hres⟩ := h z hz a
  refine ⟨min d r, lt_min hd hr, fun ε hε => ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hres ε hε] with L hL hR u hu
  have hmin := le_min_iff.mp (abs_le.mpr hu)
  obtain ⟨hv, hs⟩ := hd₀ u (abs_le.mp hmin.1)
  have hdom := D.launch_domain F p o hL zero_le_one (z + u • a)
  rw [QG.Spectral.powerOneDomain] at hdom
  refine ⟨_, ⟨hdom, rfl⟩, ?_⟩
  have h₀ := hR u (abs_le.mp hmin.2) hv hs _ ⟨hdom, rfl⟩
  rw [hs.chartEnergy] at h₀
  exact h₀

/-- A single terminal probe, only for the four sums, two references or
the tensor test specified below. Both signs of every shortened wait lie
inside the same source chart. -/
def MarkedRay (z v : Label) : Prop :=
  ∀ᶠ y : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝[>] 0),
    ∀ T > (0 : ℝ), |y.2| ≤ T → smallData D.s (y.1 • z) →
      ShortSignedEntrance D.e D.S (y.1 • z) D.δ T →
      (∀ t, |t| ≤ T →
        let u := D.e.flow (energyData c (y.1 • z)) t
        inBall (min D.e.radius (D.P.radius / 2)) u ∧
        realizeAux (D.P.lift (coordinates 2 u, 0)) = D.e.lift u) →
      ∀ ε > (0 : ℝ), ∀ᶠ L in atTop, Fields.MarkedFieldRms (D.field F p o)
        (D.background F p o) L ε [(y.1 • z, y.2)] (amplitude c.hbar v)

theorem terminal (b q f : Test) (E : TT)
    (hsum : ∀ i j : Bool, D.MarkedRay F p o
      (fairSign i • momentumPulse b + fairSign j • momentumPulse q) (momentumPulse q))
    (href : ∀ j : Bool, D.MarkedRay F p o (fairSign j • momentumPulse q) (momentumPulse q))
    (htensor : D.MarkedRay F p o (configPulse f) ((-E,0),0)) :
    QG.Scalar.Laboratory.NewtonCalibrationTerminalRMS (D.field F p o) (D.background F p o) b q f E := by
  obtain ⟨a₀, ha, T, hT, _, _, hBox⟩ := D.newtonBox b q f
  have ha' : ∀ᶠ a : ℝ in 𝓝[>] 0, |a| ≤ a₀ :=
    ((continuous_abs.continuousAt (x := (0 : ℝ))).continuousWithinAt.eventually_lt_const
      (by simpa using ha : |(0 : ℝ)| < a₀)).mono fun _ h => h.le
  have ht' : ∀ᶠ t : ℝ in 𝓝[>] 0, |t| ≤ T :=
    ((continuous_abs.continuousAt (x := (0 : ℝ))).continuousWithinAt.eventually_lt_const
      (by simpa using hT : |(0 : ℝ)| < T)).mono fun _ h => h.le
  have ray (i j : Bool) {z v : Label} (hz : z ∈ openingLabels b q f i j)
      (h : D.MarkedRay F p o z v) :
      QG.Scalar.Laboratory.NewtonTerminalRMS (D.field F p o) (D.background F p o) z v := by
    apply QG.Scalar.Laboratory.newton_terminal_rms_of_marked
    filter_upwards [ha'.prod_mk ht', h] with y hy hR
    obtain ⟨hs, hSeg, hLift⟩ := hBox i j z hz y.1 hy.1
    exact hR T hT hy.2 hs hSeg (fun t ht => (hLift t ht).2)
  exact ⟨fun i j => ray i j (by simp [openingLabels]) (hsum i j),
    fun j => ray false j (by simp [openingLabels]) (href j),
    ray false false (by simp [openingLabels]) htensor⟩

/-- Theorem 7 at the restricted field chosen with the two physical registrations. -/
theorem newton (h : D.OpeningResidual F p o)
    (hRays : ∀ b q f E, calibrationData b q f E →
      (∀ i j : Bool, D.MarkedRay F p o
        (fairSign i • momentumPulse b + fairSign j • momentumPulse q) (momentumPulse q)) ∧
      (∀ j : Bool, D.MarkedRay F p o (fairSign j • momentumPulse q) (momentumPulse q)) ∧
      D.MarkedRay F p o (configPulse f) ((-E,0),0)) :
    MeasuredG (D.field F p o) c.G ∧ Canonical.signedTensor (D.field F p o) := by
  apply QG.Scalar.Laboratory.newton_calibration_of_kicks_and_terminal_rms _ (D.background F p o) (D.kicks F p o h)
  intro b q f E hc
  obtain ⟨hs, hr, ht⟩ := hRays b q f E hc
  exact D.terminal F p o b q f E hs hr ht

end QG.Scalar.Integration.RegisteredSlab
