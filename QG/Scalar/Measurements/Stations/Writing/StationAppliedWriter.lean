import QG.Scalar.Measurements.Stations.Pulses.StationPulseWriter
import QG.Scalar.Measurements.Stations.Writing.StationAppliedPulse
import QG.Scalar.Measurements.Stations.Writing.StationAppliedCut
import QG.Scalar.Measurements.Stations.Writing.StationAppliedFlag

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.ScalarModel.Shares QG.Boson QG.Recognition QG.Witness
open QG.Canonical QG.Canonical.StationFlags
open scoped Classical InnerProductSpace Interval

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The calibrated ordinary writer has a common endpoint phase and a uniformly small applied deviation. -/
theorem stationAppliedWriter {n : ℕ} (hn : 14 ≤ n) {m : ℝ} (hm : 0 ≤ m) {M₀ : ℝ} (hM₀ : 1 ≤ M₀)
    (hM : 1 ≤ Real.sqrt 2*m) :
    let M := Real.sqrt 2*m
    ∃ L ≥ M, ∃ K ≥ (1:ℝ), ∀ {c : Constants} {x : Realized c} {w : Field x}
      {N : ℕ} {k : Scale N}, k.level = n →
    ∀ {τ Key' Group' Slot' : Type} [Fintype τ] [Fintype Key'] [Fintype Group'] [Fintype Slot']
      {Z I V H Y : Hilbert} {l : ℝ} (hL : 0 < l) (sh : Shear c) (sectors : Sectors x.H)
      (basis : WhiteBasis), x.θ.boundary = sh.boundary sectors basis →
    ∀ (D : StationBatteryData (Fin k.s) Unit) (D' : StationBatteryData Group' Slot'),
    let key := stationWriterFlagKey k
    let lab := stationBatteryApparatus (ι := k.Ports) x D key hL
    ∀ (X : Split lab.equipment (StationEquipment τ Key' Group' Slot') Z)
      (U : Split Z I V) (R : Split x.H V Y) (J : Split lab.H H Y),
    (∀ A, R.left.pull A = J.left.pull (lab.split.left.pull A)) →
    (∀ A, R.right.pull (U.left.pull (X.left.pull A)) = J.left.pull (lab.split.right.pull A)) →
    ∀ {T : OscFrame w k.Ports} {p : Finset k.Ports} {g : ℝ → AxisIndex ↥p → Amp}
      {i : Fin k.s} {cap : ℕ} (A : StationBatteryExchange x D key hL T p i cap)
      (a t : ℝ) (S : Return lab T p g) (S' : ∀ s, Return lab T p (fun _ => g s))
      {ref : Apparatus x} (Q : Central (w := w) ref g),
    D.level i true (D.nominal i) - D.level i false (D.nominal i) =
      stationBeforeMean Q - stationAfterMean Q →
    ∀ {d σ ω ε : ℝ}, 1 ≤ d → 0 < σ → 0 ≤ ω → 0 ≤ ε → ε ≤ 1 → 1 ≤ d*ε^2 →
      σ*ω*d ≤ M → L*(ω*σ) ≤ 1 → 8*L^3*(L*(ω*σ)) ≤ 1/2 →
      (p.card:ℝ) ≤ M*d → L*d ≤ (cap:ℝ) → StationPulseTaylor g σ ω m →
    let F := stationWaitedExchange J S A.sharp l a t
    let B := fun s => stationWaitedCut J (S' s) A.cut l a (t+s)
    let P := J.left.pull (stationLevelIndicator (ι := k.Ports) x D key hL i (true,()))
    let inputs := stationBareInput x X U R D.nominal D'.nominal n
    let Δ := D.level i true (D.nominal i) - D.level i false (D.nominal i)
    ∀ {h : ℝ → ℝ}, pulse h σ → StationPulseBounds h σ M₀ → σ*|Δ| ≤ M₀ →
    (∀ v, ContinuousOn (fun s => pullOp (S' s).identify A.cut v) (Icc (-σ) σ)) →
    ∀ U₁ : ℝ → Unitary Y Y, (∀ v, U₁ (-σ) v = v) →
    (∀ s ∈ Icc (-σ) σ, ∀ v, HasDerivAt (fun b => U₁ b v)
      ((-Complex.I*(h s:ℂ)) • (U₁ s v + B s (U₁ s v))) s) →
    let W := fun v => ∫ s in -σ..σ, deriv h s • (U₁ s).symm (B s (U₁ s v))
    let X₀ := fun v => W v - Δ • (U₁ σ).symm (P (U₁ σ v))
    ∃ q : ℂ, ‖q‖ = 1 ∧ ∀ v ∈ inputs, ‖U₁ σ v - q • F v‖ ≤ K*ε^3 ∧
      σ*‖X₀ v‖ ≤ K*ε ∧ ∀ u ∈ inputs, σ*‖⟪u,X₀ v⟫_ℂ‖ ≤ K*ε^2 := by
  intro M
  obtain ⟨L,hLM,C,hC,hWriter⟩ := stationPulseWriter hn hm hM
  obtain ⟨K,hK,hPulse⟩ := stationAppliedPulse hC hM₀
  refine ⟨L,hLM,K,hK,?_⟩
  intro c x w N k hn₀ τ Key' Group' Slot' _ _ _ _ Z I V H Y l hL sh sectors basis hx
    D D' key lab X U R J hField hEquipment T p g i cap A a t S S' ref Q hGap
    d σ ω ε hd hσ hω hε hSmall hSize hScale hρ hClose hCard hCap hTaylor
    F B P inputs Δ h hp hBounds hPrice hCont U₁ hInitial hDerivative
  obtain ⟨hFlip,hTests⟩ := hWriter hn₀ hL sh sectors basis hx D D' X U R J hField hEquipment
    A a t S S' Q hGap hd hσ hω hε hSmall hSize hScale hρ hClose hCard hCap hTaylor
  obtain ⟨hCut,hStrong⟩ := stationAppliedCut J S' A.cut l a t σ A.cutSelf A.cutBound hCont
  obtain ⟨hP,hFlag⟩ := stationAppliedFlag (k := k) hL D D' X U R J hEquipment A a t S
  have hInput (v : Y.E) (hv : v ∈ inputs) : ‖v‖ ≤ 1 ∧ P (F v) = 0 := by
    have hv' : v ∈ stationBareInput x X U R D.nominal D'.nominal k.level := by
      rw [hn₀]
      exact hv
    exact ⟨hv.1, (hFlag v hv').2⟩
  exact hPulse hp hBounds hε hSmall hPrice F B U₁ P inputs hFlip
    (fun s _ => hCut s) hStrong hInitial hDerivative hP hInput hTests

end QG.Scalar.Measurements.Stations
