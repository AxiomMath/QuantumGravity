import QG.Scalar.Measurements.Stations.Optics.StationEntranceBlank
import QG.Scalar.Measurements.Stations.Optics.StationEntranceSeed
import QG.Scalar.Measurements.Stations.Optics.PrescribedSeed
import QG.Scalar.Measurements.NullFaces.Operators.FaceEntrancePrice

/-! One energy constant for both physical faces and every writer on the closed prior. -/

noncomputable section
open Filter Set MeasureTheory
open scoped ENNReal Topology

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Boson Witness Canonical.Null QG.Scalar.Laboratory
open QG.Scalar.Laboratory.PilotGrazingAmbient (seedLabel)
open private pathMeanBound_mono from QG.Scalar.Laboratory.Paths.PathLoadPrices

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {u : Param}

/-- The writer blank implements the vacuum restriction in the entrance test. -/
theorem stationEntranceBlank_restriction (w : Field x) (z : Label) (L : ℝ) :
    VacuumRestriction x (pullOp (entrance w z L)) (stationEntranceBlank w z L) := by
  intro T
  rw [stationEntranceBlank, pureRead, ev, ← rotationPull, rotationInner]

/-- Choose the price and the common writer threshold before choosing the
right inverses. The same threshold works for any larger station cap. -/
structure SeedBox.EntrancePrices (B : SeedBox e hχ b τ u) (w : Field x) (A : ℝ) : Prop where
  positive : 0 < A
  vacuum : ∀ L > 0, (stationEntranceBlank w 0 L).mean x.D.energy = 0
  writer : ∀ᶠ L in atTop, ∀ θ ∈ Metric.closedBall u B.r, ∀ C ≥ A,
    let blank := stationEntranceBlank w (B.z θ) L
    blank.mean x.D.energy ≠ ⊤ ∧ L/C ≤ stateMean blank x.D.energy ∧
      stateMean blank x.D.energy ≤ C*L
  zero : ∀ {H : Harmonics} {C : ℝ} {d : Diamond e b 0} (V : Inverse H d false C),
    ∀ W > 0, ∀ K, FaceEnergyBounds w V W K A
  face : ∀ θ ∈ Metric.closedBall u B.r, ∀ {H : Harmonics} {C : ℝ}
    (V : Inverse H (B.D θ) true C), ∀ W > 0, ∀ K, FaceEnergyBounds w V W K A

/-- The compact opening and the upper energy form pay for the actual
entrance at all marks, including the blank on the zero-strength member. -/
theorem SeedBox.entrance_prices (B : SeedBox e hχ b τ u)
    {f : Factors x} (hf : Assigned x f) (w : Field x) (S : Sectors x.H)
    (a : Shear c) (i : WhiteBasis) (hc : x.θ.boundary = a.boundary S i)
    (hS : x.F = S.fock c.hbar) (ho : x.o = S.vac)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (form : ∀ v : x.H.E, (∫⁻ q, ENNReal.ofReal q ∂x.D.energy.law (x.J v)) ≤
      ENNReal.ofReal C₀ * (∫⁻ q, ENNReal.ofReal q ∂x.F.energy.law v))
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hSeeds : ∀ θ ∈ Metric.closedBall u B.r,
      let z := seedLabel c χ θ
      commutingShift z = 0 ∧ m ≤ x.Q.cutoff.chart.energy z ∧ normAmp (energyData c z) ≤ M)
    (hRms : ∀ ε > (0 : ℝ), ∀ᶠ L in atTop, ∀ z ∈ seedLabel c χ '' Metric.closedBall u B.r,
      rms x.D.energy (launch w z L) (L * x.Q.cutoff.chart.energy z) (L * ε)) :
    ∃ A, B.EntrancePrices w A := by
  let K := seedLabel c χ '' Metric.closedBall u B.r
  have hK : ∀ z ∈ K, commutingShift z = 0 ∧ m ≤ x.Q.cutoff.chart.energy z ∧
      normAmp (energyData c z) ≤ M := by
    rintro _ ⟨θ,hθ,rfl⟩
    exact hSeeds θ hθ
  have hz (θ : Param) (hθ : θ ∈ Metric.closedBall u B.r) : B.z θ ∈ K :=
    ⟨θ,hθ,(B.label θ (B.covers hθ)).symm⟩
  obtain ⟨A₁,hA₁,hBlank⟩ := stationEntranceBlank_mean_bounds hf w S a i hc hS ho hC₀ form hm hK hRms
  obtain ⟨A₂,_,hUpper⟩ := stationEntrance_upper_of_promise w S a i hc hS hC₀ form M
  let A := max A₁ A₂
  have hA : 0 < A := hA₁.trans_le (le_max_left _ _)
  have hBound {z : Label} {d : Diamond e b z} {H : Harmonics} {C : ℝ} {positive : Bool}
      (V : Inverse H d positive C) (hComm : commutingShift z = 0)
      (hSize : normAmp (energyData c z) ≤ M) {W L : ℝ} (hW : 0 < W) (hL : 0 < L) :
      ∀ ρ ∈ Promise w V L W, ∃ σ, Reduced (pullOp (entrance w z L)) ρ σ ∧
        MeanBound σ x.D.energy (A * (L + c.hbar*W/(L*b))) := by
    intro ρ hρ
    have hb := B.spans.1
    obtain ⟨σ,hσ,hMean⟩ := hUpper z hComm hSize hb hW hL V ρ hρ
    have hCost : 0 ≤ L + c.hbar*W/(L*b) :=
      add_nonneg hL.le (div_nonneg (mul_nonneg c.quantum.le hW.le) (mul_nonneg hL.le hb.le))
    exact ⟨σ,hσ,pathMeanBound_mono hMean (mul_le_mul_of_nonneg_right (le_max_right _ _) hCost)⟩
  have hWriter : ∀ᶠ L in atTop, ∀ θ ∈ Metric.closedBall u B.r, ∀ C ≥ A,
      let blank := stationEntranceBlank w (B.z θ) L
      blank.mean x.D.energy ≠ ⊤ ∧ L/C ≤ stateMean blank x.D.energy ∧
        stateMean blank x.D.energy ≤ C*L := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),hBlank] with L hL hPrice θ hθ C hC
    have h := hPrice _ (hz θ hθ)
    have hAC : A₁ ≤ C := (le_max_left _ _).trans hC
    exact ⟨h.1,(div_le_div_of_nonneg_left hL.le hA₁ hAC).trans h.2.1,
      h.2.2.trans (mul_le_mul_of_nonneg_right hAC hL.le)⟩
  refine ⟨A,hA,?_,hWriter,?_,?_⟩
  · intro L hL
    have h := (stationEntranceBlank_upper w S a i hc hS ho hC₀ form commutingShift_zero_label hL).1
    simpa using h
  · intro H C d V W hW K'
    apply faceEnergyBounds_of_entrance
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    exact ⟨hBound V commutingShift_zero_label (by simpa using hM.le) hW hL,fun h => by cases h⟩
  · intro θ hθ H C V W hW K'
    apply faceEnergyBounds_of_entrance
    have h := hK _ (hz θ hθ)
    filter_upwards [eventually_gt_atTop (0 : ℝ),hWriter] with L hL hP
    exact ⟨hBound V h.1 h.2.2 hW hL,fun _ =>
      ⟨_,stationEntranceBlank_restriction w (B.z θ) L,(hP θ hθ A le_rfl).2.1⟩⟩

end QG.Scalar.Measurements.Stations
