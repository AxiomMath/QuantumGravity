import QG.Scalar.Measurements.Stations.Readout.StationRowChart
import QG.Scalar.Measurements.Stations.Readout.StationRowCovariance
import QG.Scalar.Measurements.Stations.Readout.StationRowInitial
import QG.Scalar.Measurements.Stations.Writing.StationWriterMeans

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Boson QG.Canonical.StationFlags MeasureTheory
open QG.Canonical QG.Canonical.Stations
open QG.ScalarModel.Stations (Record groupAt)
open scoped Classical Matrix

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {N : ℕ} {k : Scale N}
  {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
  {P : Prior e χ b H} {S : History → Tangent} {C₅ : Encoder} {L C : ℝ}
  {A : Slots P k} {E : Code k C₅} {T : PilotPlan w P N L C}

/-- The stock trace gives the isolated vacuum and sharp writer calibration means. -/
theorem stationRowWriterGap {I : Finset k.Ports} {G : ℝ → AxisIndex ↥I → Amp}
    {lab ref : Apparatus x} (Q : Central (w := w) ref G) (Z : Central (w := w) lab G)
    (hg : Shift (fun i => G 0 (i,false)) (fun i => G 0 (i,true)))
    (hZ : ∀ i, Z.ambient (i,true) = Complex.I • Z.ambient (i,false))
    {α : Type} [Fintype α] (q : α → Option Bit) (f : Fin Z.modes → α) (z : ↥I → α)
    (hf : Function.Injective f) (hz : Function.Injective z) (hd : ∀ i j, f i ≠ z j)
    (hv : ∀ i, q (f i) = none) (hb : ∀ i, (q (z i)).isSome = true) :
    let W := stationMomentWeight k.level q
    let P₀ := stationStockAxes f
    let P₁ := P₀ + (stationStockAxes z-P₀*Z.position)*symplecticAdjoint Z.position
    (P₀*Z.coefficient*P₀ᵀ*W).trace = stationBeforeMean Q ∧
    (P₁*Z.coefficient*P₁ᵀ*W).trace = stationAfterMean Q := by
  intro W P₀ P₁
  obtain ⟨hSym, _, hDisjoint, hVacuum⟩ := stationRowInitial k.level q f hf
  have hP₀ := hVacuum Z.ambient Z.symplectic hZ hv
  have hPort := (stationRowInitial k.level q z hz).2.1 (2*(k.level : ℝ)+1)
    (fun j => by simp [hb j])
  have hP₁ := (stationRowCovariance (I' := I) stationVacuum_covariance Z.symplectic hg
    Z.position Z.central P₀ (stationStockAxes z) W (2*(k.level : ℝ)+1)
    hSym hP₀ (by
      convert hPort using 2
      ext a b
      by_cases h : a = b <;> simp [Matrix.one_apply, h]) (hDisjoint z hd)).1
  exact ⟨stationRowChart Q Z hg stationVacuum_covariance P₀ W hP₀,
    stationRowChart Q Z hg (stationVacuum_covariance.step _ _ hg) P₁ W hP₁⟩

end QG.Scalar.Measurements.Stations
