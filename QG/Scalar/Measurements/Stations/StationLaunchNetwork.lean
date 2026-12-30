import QG.Scalar.Measurements.Survey.Estimation.SeedSurvey
import QG.Scalar.Measurements.Survey.Rim.PilotChosenPulse
import QG.Scalar.Measurements.Survey.Apparatus.PilotNumberCutSample

/-! Pass to one register tail for every dilation, mask, price and survey. -/

noncomputable section

open Filter Metric QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open Canonical.Stations Geometry.Dirichlet
open QG.Scalar.Laboratory.NativePilotAdmission (pilotRegisterSample)
open ScalarModel.Stations (frequency)

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
    {e : Canonical.Background x} {χ : Test} {hχ : Completion χ} {H : Harmonics}
    {b τ C₀ C : ℝ} {center : Param}

/-- Select once per register and dilation, keeping the data attached
to each physical installation through the choice of a common tail. -/
theorem SeedBox.launchNetworkWith (B : SeedBox e hχ b τ center)
    (F : StationaryEnergy c) (hLift : e.lift = F.lift) (hRadius : e.radius ≤ F.radius)
    {hτ : 0 < τ} {V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse H (B.D θ) true C₀}
    {I : Band} {hI : I.B ≤ 7*b/8} {C₅ : Encoder} (hFive : FiveCode C₅)
    (hC : 1 ≤ C) {N : ℕ → ℕ} (k : ∀ j, Scale (N j)) (E : ∀ j, Code (k j) C₅)
    (hN : Tendsto N atTop atTop) (hs : Tendsto (fun j => (k j).s) atTop atTop)
    (count : ∀ j, Adequate (k j) C ∧ (N j:ℝ)^3/C ≤ ((k j).qubits:ℝ) ∧
      ((k j).qubits:ℝ) ≤ C*(N j:ℝ)^3)
    {n : ℕ} (level : ∀ j, (k j).level = n) {δ ε : ℕ → ℝ}
    (hδ : ∀ j, 0 ≤ δ j) (hr : rapid atTop (fun j => N j) δ) (hε : Tendsto ε atTop (𝓝 0))
    (design : Canonical.PilotSettings.Design) (κ : Fin 6 → ℝ)
    (keep : ∀ {m : ℕ} {q : Scale m} {f : Encoder} {D : Code q f} {l c' : ℝ},
      Installation w S (B.prior hτ V I hI) q D l c' → Type*) :
    let P := B.prior hτ V I hI
    (∀ᶠ j in atTop, ∀ᶠ L in atTop,
      ∃ A : Installation w S P (k j) (E j) L C,
        Nonempty (keep A) ∧
        (∀ β, (A.write β).approximationError ≤ δ j) ∧
        (∀ d, (A.get d).approximationError ≤ δ j ∧ (A.pilot d).localizationError ≤ δ j) ∧
        Sound A (δ j) ∧ ∀ d, let T := A.pilot d
          T.h₀ = pilotChosenPulse ∧ T.design = design ∧ Calibrated S T (ε (N j)) ∧
          (∀ i, T.K i = κ i * frequency (N j) i ∧ (T.arms i 0).sample = pilotRegisterSample) ∧
          ∀ β ρ, ∃ σ, Reduced (atPilot T (A.write β)) ρ σ ∧ Accuracy T β σ ∧
            ∀ M, T.disk ∈ M → (A.get d).placementLoss β M σ ≤ δ j) →
    ∃ U : Network w S P, U.C = C ∧ U.C₅ = C₅ ∧ (∀ j, (U.k j).level = n) ∧
      Survey U ∧ Nonempty (∀ i L l, keep (U.system i L l)) := by
  intro P hTail
  obtain ⟨j₀,tail⟩ := eventually_atTop.1 hTail
  let j (i : ℕ) := max j₀ i
  have hj : Tendsto j atTop atTop :=
    tendsto_atTop_mono (fun i => le_max_right j₀ i) tendsto_id
  have ready (i : ℕ) := eventually_atTop.1 ((eventually_gt_atTop (0:ℝ)).and
    (tail (j i) (le_max_left _ _)))
  choose scale large using ready
  let system (i : ℕ) (L : ℝ) (hL : scale i ≤ L) := (large i L hL).2.choose
  have valid (i : ℕ) (L : ℝ) (hL : scale i ≤ L) := (large i L hL).2.choose_spec.2
  let U : Network w S P := {
    C := C
    N := N ∘ j
    k := fun i => k (j i)
    C₅ := C₅
    fiveSites := hFive
    large := ⟨hC,hN.comp hj,hs.comp hj⟩
    count := fun i => count (j i)
    level := fun i => (level (j i)).trans (level (j 0)).symm
    E := fun i => E (j i)
    scale := scale
    threshold := fun i => (large i _ le_rfl).1
    system := system
    δ := δ ∘ j
    errors := ⟨fun p hp => by
      obtain ⟨A,hA,hBound⟩ := hr p hp
      exact ⟨A,hA,hj.eventually hBound⟩,fun i => hδ (j i)⟩
    approximations := Eventually.of_forall fun i L hL =>
      ⟨(valid i L hL).1,(valid i L hL).2.1⟩
    delivery := Eventually.of_forall fun i L hL => (valid i L hL).2.2.1 }
  refine ⟨U,rfl,rfl,fun i => level (j i),?_,
    ⟨fun i L l => Classical.choice (large i L l).2.choose_spec.1⟩⟩
  refine ⟨⟨ε ∘ N ∘ j,hε.comp (hN.comp hj),pilotChosenPulse,
    fun _ => pilotRegisterSample,κ,design,Eventually.of_forall fun i L hL =>
      (valid i L hL).2.2.2⟩,B.survey_interior F hLift hRadius U ?_⟩
  refine Eventually.of_forall fun i L hL d β ρ => ?_
  obtain ⟨σ,hReduced,hAcc,_⟩ := ((valid i L hL).2.2.2 d).2.2.2.2 β ρ
  exact ⟨σ,hReduced,hAcc⟩

/-- Project the surveyed network when the caller needs only the
installation. The same occupied state also proves the interior tests. -/
theorem SeedBox.launchNetwork (B : SeedBox e hχ b τ center)
    (F : StationaryEnergy c) (hLift : e.lift = F.lift) (hRadius : e.radius ≤ F.radius)
    {hτ : 0 < τ} {V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse H (B.D θ) true C₀}
    {I : Band} {hI : I.B ≤ 7*b/8} {C₅ : Encoder} (hFive : FiveCode C₅)
    (hC : 1 ≤ C) {N : ℕ → ℕ} (k : ∀ j, Scale (N j)) (E : ∀ j, Code (k j) C₅)
    (hN : Tendsto N atTop atTop) (hs : Tendsto (fun j => (k j).s) atTop atTop)
    (count : ∀ j, Adequate (k j) C ∧ (N j:ℝ)^3/C ≤ ((k j).qubits:ℝ) ∧
      ((k j).qubits:ℝ) ≤ C*(N j:ℝ)^3)
    {n : ℕ} (level : ∀ j, (k j).level = n) {δ ε : ℕ → ℝ}
    (hδ : ∀ j, 0 ≤ δ j) (hr : rapid atTop (fun j => N j) δ) (hε : Tendsto ε atTop (𝓝 0))
    (design : Canonical.PilotSettings.Design) (κ : Fin 6 → ℝ) :
    let P := B.prior hτ V I hI
    (∀ᶠ j in atTop, ∀ᶠ L in atTop,
      ∃ A : Installation w S P (k j) (E j) L C,
        (∀ β, (A.write β).approximationError ≤ δ j) ∧
        (∀ d, (A.get d).approximationError ≤ δ j ∧ (A.pilot d).localizationError ≤ δ j) ∧
        Sound A (δ j) ∧ ∀ d, let T := A.pilot d
          T.h₀ = pilotChosenPulse ∧ T.design = design ∧ Calibrated S T (ε (N j)) ∧
          (∀ i, T.K i = κ i * frequency (N j) i ∧ (T.arms i 0).sample = pilotRegisterSample) ∧
          ∀ β ρ, ∃ σ, Reduced (atPilot T (A.write β)) ρ σ ∧ Accuracy T β σ ∧
            ∀ M, T.disk ∈ M → (A.get d).placementLoss β M σ ≤ δ j) →
    ∃ U : Network w S P, U.C = C ∧ U.C₅ = C₅ ∧ (∀ j, (U.k j).level = n) ∧ Survey U := by
  intro P hTail
  obtain ⟨U,cap,five,levels,survey,_⟩ := B.launchNetworkWith (w := w) (S := S)
    (hτ := hτ) (V := V) (I := I) (hI := hI) F hLift hRadius hFive hC k E hN hs count level
    hδ hr hε design κ (fun _ => Unit)
    (hTail.mono fun _ hj => hj.mono fun _ hL => hL.imp fun _ h => ⟨⟨()⟩,h⟩)
  exact ⟨U,cap,five,levels,survey⟩

end QG.Scalar.Measurements.Stations
