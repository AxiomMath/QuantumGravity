import QG.Scalar.Measurements.Stations.Optics.StationLaunchDifference
import QG.Scalar.Measurements.Stations.Optics.StationLaunchOriginSum
import QG.Scalar.Measurements.Stations.Optics.StationLaunchSeparated
import QG.Scalar.Measurements.Stations.Optics.StationLaunchSlices

/-! Compact launches approximate the closed residual in the incident graph. -/

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationLaunchTruncate {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {b l : ℝ} {z : Label} {D : Canonical.Null.Diamond e b z} (E : StationEquatorFamily D) (hb : 0 < b)
    {I : Band} {X g : ℝ → ℝ} {u v : QuotientPoint → ℝ} {W : Label → ModeIndex → QuotientPoint → ℝ}
    (hWave : StationWaveWard (2*b) (-b) u v W)
    {χ₀ : QuotientPoint → ℝ} (P : StationWaveProbes I X b (-b) 0 l u v g)
    (hPath : ∀ w m, m.type = .odd → ∀ s, ⇑(P.path w m s) =ᵐ[volume]
      fun x => stationWaveLoad χ₀ (W w m) (s,x))
    {Ω : Set QuotientPoint} (hΩ : ∀ a ∈ Ω, 0 < a.1 ∧ a.1 < l ∧ 0 < a.2)
    {N : ℕ} {J : Canonical.StationPlacement.Cell} {Y : Function3}
    (hCompact : ∀ {Z : Function3}, ContDiff ℝ ∞ Z → tsupport Z ⊆ tsupport Y →
      ∀ {f : QuotientPoint → ℝ}, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Ω →
      (∀ a ∈ tsupport f, a.1+a.2 < b) →
      ∃ q : Amp, StationLaunchOrigin D J Y N q ∧ Fields.FlightZeroMean q ∧
        ∀ w : Label, HasSum (fun m => ∫ a, f a * (stationOddColumn Barriers.modes Z m * W w m a))
          (2 * (pairAmp (amplitude c.hbar w) q).im))
    {G : Fin 11 → QuotientPoint → ℝ} (hG : ∀ i, ContDiff ℝ ∞ (G i) ∧ HasCompactSupport (G i) ∧
      stationCellShear ⁻¹' tsupport (G i) ⊆ Ω ∧ ∀ j ≤ 8, ∀ x, iteratedDeriv j (fun t => G i (t,x)) b = 0)
    (hχ : ∀ i, ∀ a ∈ stationCellShear ⁻¹' tsupport (G i), a.1+a.2 ≤ b → χ₀ a = 1)
    {Z : Fin 11 → Function3} (hZ : ∀ i, ContDiff ℝ ∞ (Z i) ∧ tsupport (Z i) ⊆ tsupport Y)
    {p : Amp} (hp : Amplitude p)
    (hPair : ∀ w : Label, HasSum (fun m => ∫ s in (0:ℝ)..l, ∫ x in (0:ℝ)..b,
      W w m (s,x) * ∑ i, stationOddColumn Barriers.modes (Z i) m * stationCellPhysicalSource b (G i) (s,x))
      (2 * (pairAmp (amplitude c.hbar w) p).im))
    {R A B δ : ℝ} (hl : 0 < l) (hR : 0 < R) (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : 0 < δ)
    {T : Tangent} {K : StationWaveColumns} (hT : StationWaveFrame b R T)
    (hO : StationWaveOffTime b l A δ K) (hS : StationWaveSigned B K) (hTest : P.tests c T hl K) :
    ∀ ξ > (0:ℝ), ∃ q : Amp, StationLaunchOrigin D J Y N q ∧ Fields.FlightZeroMean q ∧
      StationLaunchGraph c ξ q p := by
  classical
  intro ξ hξ
  obtain ⟨Q, hQ, hGraph⟩ := stationLaunchSeparated c hl hb hR hA hB hδ hT
    (by simpa only [sub_zero] using hO) hS P.path P.continuous hTest Z (fun i => (hZ i).1) ξ hξ
  let f₀ (i : Fin 11) := stationCellPhysicalSource b (G i)
  have hCut (i : Fin 11) := stationLaunchSlices hb hl hWave P hPath hΩ
    (hG i).1 (hG i).2.1 (hG i).2.2.1 (hG i).2.2.2 (hχ i) hQ
  choose f U hf hfC hfS hfFace hU hUS hBound hSlice using fun i => (hCut i).2.2
  choose q hOrigin hMean hRead using fun i =>
    hCompact (hZ i).1 (hZ i).2 (hf i) (hfC i) (hfS i) (hfFace i)
  obtain ⟨hSum, hMeanSum, hLinear⟩ := stationLaunchOrigin_sum E q hOrigin hMean
  refine ⟨∑ i, q i, hSum, hMeanSum, hGraph hSum.1 hp U hU hUS hBound ?_⟩
  have hReadSum (w : Label) : HasSum
      (fun m => ∑ i, ∫ a, f i a * (stationOddColumn Barriers.modes (Z i) m * W w m a))
      (2 * (pairAmp (amplitude c.hbar w) (∑ i, q i)).im) := by
    rw [hLinear w]
    exact hasSum_sum (s := Finset.univ) (fun i _ => hRead i w)
  have hContinuous (w : Label) (m : ModeIndex) (hm : m.type = .odd)
      (a : QuotientPoint) (ht : 0 < a.1) (hr : 0 < a.2) (hc : a.1 + a.2 ≤ b) :
      ContinuousAt (W w m) a :=
    ((hWave w m hm).regular a (by linarith) (by linarith) hr).continuousAt
  let flux (w : Label) (m : ModeIndex) :=
    ∫ s in (0:ℝ)..l, ∫ x in (0:ℝ)..b,
      W w m (s,x) * ∑ i, stationOddColumn Barriers.modes (Z i) m * f₀ i (s,x)
  exact stationLaunchDifference hl hb hContinuous (Y := Z) (f := f) (g := f₀)
    (fun i => (hCut i).1) (fun i => (hCut i).2.1) (P := P.path) (U := U)
    hSum.1 hp flux hReadSum hPair (fun _ _ _ => rfl)
    (fun _ _ hm => by simp [flux, stationOddColumn, hm]) hSlice

end QG.Scalar.Measurements.Stations
