import QG.Scalar.Measurements.Stations.Writing.StationAppliedWriter
import QG.Scalar.Measurements.Stations.Writing.StationAppliedCommand
import QG.Scalar.Measurements.Stations.Writing.StationCopySharp

/-! The endpoint deviation for the calibrated isolated ordinary writer. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Boson QG.Recognition QG.Witness
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open scoped Classical InnerProductSpace Interval

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem stationAppliedWriterCommand {n : ℕ} (hn : 14 ≤ n) {m : ℝ} (hm : 0 ≤ m) {M₀ : ℝ} (hM₀ : 1 ≤ M₀)
    (hM : 1 ≤ Real.sqrt 2*m) :
    let M := Real.sqrt 2*m
    ∃ L ≥ M, ∃ K ≥ (1:ℝ), ∀ {c : Constants} {x : Realized c} {w : Field x}
      {e : Canonical.Background x} {b : ℝ} {χ : Test} {H₀ : Harmonics}
      {Q₀ : Prior e χ b H₀} {S₀ : History → Tangent} {Φ : Geometry.EinsteinFlow c},
    QG.Scalar.Integration.PilotBounds Φ e S₀ → ∀ (β : Q₀.box) {N : ℕ} {k : Scale N}, k.level = n →
    ∀ {τ Key' Group' Slot' : Type} [Fintype τ] [Fintype Key'] [Fintype Group'] [Fintype Slot']
      {Z I V H Y : Hilbert} {l : ℝ} (hL : 0 < l) (sh : Shear c) (sectors : Sectors x.H)
      (basis : WhiteBasis) (hx : x.θ.boundary = sh.boundary sectors basis),
    ∀ (D : StationBatteryData (Fin k.s) Unit) (D' : StationBatteryData Group' Slot'),
    let key := stationWriterFlagKey k
    let lab := stationBatteryApparatus (ι := k.Ports) x D key hL
    ∀ (X : Split lab.equipment (StationEquipment τ Key' Group' Slot') Z)
      (U : Split Z I V) (R : Split x.H V Y) (J : Split lab.H H Y),
    (∀ A, R.left.pull A = J.left.pull (lab.split.left.pull A)) →
    (∀ A, R.right.pull (U.left.pull (X.left.pull A)) = J.left.pull (lab.split.right.pull A)) →
    ∀ {T : OscFrame w k.Ports} {p : Finset k.Ports}
      {i : Fin k.s} {cap : ℕ} (A : StationBatteryExchange x D key hL T p i cap)
      {σ : ℝ} {h : ℝ → ℝ}, pulse h σ → 3*σ < Q₀.time →
    let g := returnedGroup w S₀ (Q₀.z β.val) l (2*σ) T p
    let V := stationDateReturn sh sectors basis hx lab S₀ (Q₀.z β.val) hL (2*σ) T p
    ∀ (S : Return lab T p g) {ref : Apparatus x} (Q : Central (w := w) ref g),
    D.level i true (D.nominal i) - D.level i false (D.nominal i) =
      stationBeforeMean Q - stationAfterMean Q →
    ∀ {d ω ε : ℝ}, 1 ≤ d → 0 ≤ ω → 0 ≤ ε → ε ≤ 1 → 1 ≤ d*ε^2 →
      σ*ω*d ≤ M → L*(ω*σ) ≤ 1 → 8*L^3*(L*(ω*σ)) ≤ 1/2 →
      (p.card:ℝ) ≤ M*d → L*d ≤ (cap:ℝ) → StationPulseTaylor g σ ω m →
    let F := stationWaitedExchange J S A.sharp l 0 (2*σ)
    let B := fun s => stationWaitedCut J (V (2*σ+s)) A.cut l 0 (2*σ+s)
    let P := J.left.pull (stationLevelIndicator (ι := k.Ports) x D key hL i (true,()))
    let inputs := stationBareInput x X U R D.nominal D'.nominal n
    let Δ := D.level i true (D.nominal i) - D.level i false (D.nominal i)
    StationPulseBounds h σ M₀ → σ*|Δ| ≤ M₀ →
    ∀ U₀ : ℝ → Unitary Y Y, StationSolution (fun s => J.left.pull
      (stationOrdinaryCommand lab l 0 (2*σ) h A.cut (fun t => (V t).identify) True s)) 0 U₀ →
    let U₁ := fun s => U₀ (2*σ+s)
    let W := fun v => ∫ s in -σ..σ, deriv h s • (U₁ s).symm (B s (U₁ s v))
    let X₀ := fun v => W v - Δ • (U₀ (3*σ)).symm (P (U₀ (3*σ) v))
    ∃ q : ℂ, ‖q‖ = 1 ∧ ∀ v ∈ inputs, ‖U₀ (3*σ) v - q • F v‖ ≤ K*ε^3 ∧
      σ*‖X₀ v‖ ≤ K*ε ∧ ∀ u ∈ inputs, σ*‖⟪u,X₀ v⟫_ℂ‖ ≤ K*ε^2 := by
  intro M
  obtain ⟨L, hLM, K, hK, hWriter⟩ := stationAppliedWriter hn hm hM₀ hM
  refine ⟨L, hLM, K, hK, ?_⟩
  intro c x w e b χ H₀ Q₀ S₀ Φ hΦ β N k hLevel τ Key' Group' Slot' _ _ _ _
    Z I V H Y l hL sh sectors basis hx D D' key lab X U R J hField hEquipment
    T p i cap A σ h hp hTime g V₀ S ref Q hGap
    d ω ε hd hω hε hSmall hSize hScale hρ hClose hCard hCap hTaylor
    F B P inputs Δ hBounds hPrice U₀ hSolution U₁ W X₀
  let v₀ := stationEquipmentBasis k.Ports (Key k) (Fin k.s) Unit ((0, fun _ => true), D.nominal)
  have hv₀ : ‖v₀‖ = 1 := (stationEquipmentBasis _ _ _ _).orthonormal.1 _
  have hOn (s : ℝ) : StationMatrixOn lab.split (g (s-2*σ)) (pullOp (V₀ s).identify A.cut) :=
    stationCopySharp (V₀ s) A.sharpSpec v₀ hv₀ cap A.cut A.cutSpec
  have hσ : 0 < σ := hp.1
  obtain ⟨S', hReturn, hContinuous, hBefore, _, hLocal⟩ :=
    stationAppliedCommand hΦ sh sectors basis hx β hL hp lab T p A.cut (2*σ) 0 0
      (by linarith) (by linarith) (by linarith) J U₀ hOn hSolution
  have hWait (s : ℝ) : stationWaitedCut J (S' s) A.cut l 0 (2*σ+s) = B s := by
    dsimp only [stationWaitedCut, B]
    rw [hReturn s]
  have hInitial (v : Y.E) : U₁ (-σ) v = v := by
    change U₀ (2*σ + -σ) v = v
    exact hBefore _ (by linarith) v
  have hDerivative (s : ℝ) (hs : s ∈ Icc (-σ) σ) (v : Y.E) :
      HasDerivAt (fun r => U₁ r v)
        ((-Complex.I*(h s:ℂ)) • (U₁ s v + stationWaitedCut J (S' s) A.cut l 0 (2*σ+s) (U₁ s v))) s :=
    hLocal s hs v
  have hEnd : 2*σ+σ = 3*σ := by ring
  simpa only [hWait, U₁, hEnd, W, X₀] using
    hWriter hLevel hL sh sectors basis hx D D' X U R J hField hEquipment A 0 (2*σ) S S' Q hGap
      hd hσ hω hε hSmall hSize hScale hρ hClose hCard hCap hTaylor
      hp hBounds hPrice hContinuous U₁ hInitial hDerivative

end QG.Scalar.Measurements.Stations
