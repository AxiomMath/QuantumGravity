import QG.Scalar.Geometry.CalibrationNative.NativeLaunchPlacedGerms
import QG.Scalar.Geometry.CalibrationNative.NativeLaunchCountHeadroom

/-! The exact native stage consumer on both launch paths. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped Topology ContDiff

namespace QG.Scalar.Geometry.NativeCoefficientPlacedCover

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.Canonical.ClockMargins (active_neighbouring neighbouring referencePath)
open NativeAperture NativeRadialRatio NativeFractionFit

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

/-- Information about a reference orbit sufficient for the local
on-tube proof. The mesh error and actual centre's scalar Fourier error
share the same strict placement margin. No annular probe direction
occurs in the row. -/
def LaunchPlacedRow {s : Schedule} {j : ℕ} (S : Stage s j)
    (R : ℝ) (y w : Amp) (ε : ℝ) (t : Amp) : Prop :=
  ∃ H ≥ (0 : ℝ), ∃ ρ δ E : ℝ, 0 ≤ E ∧
    lpNorm (fun k => native R j y k sc - w k sc) 2 volume < min δ (ρ - E) ∧
    (∀ z : Amp, Amplitude z → lpNorm (fun k => z k sc - w k sc) 2 volume < δ →
      ∀ a, S.edge < probePower S.probe (S.project (DS.translate a z)) →
        a ∈ closedBall (0 : Space3) H) ∧
    (∀ a ∈ closedBall (0 : Space3) H,
      lpNorm (fun k => S.project (DS.translate a w) k sc - DS.translate a w k sc) 2 volume ≤ E) ∧
    (∀ z : Amp, Amplitude z → ∀ a ∈ closedBall (0 : Space3) H,
      lpNorm (fun k => z k sc - DS.translate a w k sc) 2 volume < ρ → z ∈ S.tube) ∧
    ∀ p ∈ placedCoefficients S w H ρ,
      xNorm 6 (dilatedEnergy (R / r j)⁻¹ (toEnergy units (datum S p)) - t) < ε

/-- The reference and fitted paths use a single stage on the full
activation interval and fixed neighbouring list, given the placed
rows on those dates and strict headroom at the bare centres. -/
theorem launch_neighbouring_stageGerms_of_placedRows
    {c : Constants} {x : Realized c} {f : Factors x} {J : ℝ}
    {a : QG.Canonical.BH.Pair J} (d : Canonical.BH.HighClock x f J) (P : FittedPath d.s a)
    (S : ∀ j, Stage d.s j) (hValid : ∀ j ≥ d.s.floor, (S j).valid)
    (K : Bool → ℕ → Set ℝ) (hK : ∀ i j, IsCompact (K i j)) (hKn : ∀ i j, (K i j).Nonempty)
    (width : ℕ)
    (hRow : ∀ ε : Bool → ℕ → ℝ, (∀ i j, 0 < ε i j) →
      ∀ᶠ R in atTop, ∀ i : Bool, ∀ t ∈ Icc 0 (2 * activation d.s R / R),
        ∀ j ≥ d.s.floor, neighbouring width R j →
        ((a.ref i).evolution.launch 8 + t) ∈ K i j ∧
        ∀ y : Amp, (y = P.z i R t ∨ y = referencePath a i t) →
          LaunchPlacedRow (S j) R y (native R j (referencePath a i t))
            (ε i j) (referencePath a i t) ∧
          (R / r j)^2 * normAmp (toAmp units y)^2 < d.data.windows.counts.edge j)
    (n : ℕ) (v : Fin n → Amp) (hv : ∀ i, Annular (v i)) :
    ∀ᶠ R in atTop, ∀ y ∈ launchCentres P R, ∀ j ≥ d.s.floor, neighbouring width R j →
      ∃ η > (0 : ℝ), ∀ᶠ p : Fin n → ℝ in 𝓝 0,
        let z := NativeFractionFit.nativePlane R j y v p
        let u := nativeVector (x := x) j z
        (S j).onTube z ∧ u ∈ x.F.number.root.domain ∧
          rawMean x.F.number u ≤ (r j)^2 * (d.data.windows.counts.edge j - η) := by
  classical
  have hOne (i : Bool) (j : ℕ) :=
    continuation_compact_ratio_overlap (a.ref i).evolution (hK i j) (hKn i j) 0
  choose ε hε hRatio using hOne
  filter_upwards [hRow ε hε, P.follows false, P.follows true, eventually_gt_atTop (0 : ℝ)]
    with R hRows hf ht hR
  rintro y ⟨i, t, ht', hy⟩ j hj hNeighbour
  obtain ⟨hDate, hData⟩ := hRows i t ht' j hj hNeighbour
  obtain ⟨⟨H, hH, ρ, δ, E, hE, hClose, hBound, hMesh, hTube, hOverlap⟩, hNumber⟩ := hData y hy
  let A := (a.ref i).evolution
  let w := native R j (referencePath a i t)
  have hRef : Amplitude (toAmp units (referencePath a i t)) := (A.lift (A.launch 8 + t)).2.2.1
  have hyAmp : Amplitude (toAmp units y) := by
    rcases hy with rfl | rfl
    · cases i
      · exact (hf t ht').2.1
      · exact (ht t ht').2.1
    · exact hRef
  have hw : Amplitude w := NativePlaneLocality.amplitude_native hR j hRef
  have hL : 0 < R / r j := div_pos hR (by unfold r; positivity)
  have hReg (p : Coeff (S j)) (hp : p ∈ placedCoefficients (S j) w H ρ) :
      ContDiffAt ℝ (0 : ℕ∞ω) (ratio (S j)) p := by
    apply ContDiffAt.of_le _ (by simp : (0 : ℕ∞ω) ≤ ↑(0 : ℕ) + 1)
    apply hRatio i j ⟨A.launch 8 + t, hDate⟩ (S j) (hValid j hj) hL
      (isOpen_placedCoefficients (S j) hw H ρ) _ p hp
    rintro q ⟨b, hb, hNear⟩
    exact ⟨hTube _ (amplitude_valid (S j) q) b hb hNear, hOverlap q ⟨b, hb, hNear⟩⟩
  have hGerm := (nativePlane_onTube_and_contDiffAt_of_placed_reference (S j) (hValid j hj)
    hR hyAmp hw hH hE hClose hBound hMesh hTube 0 hReg hv).1
  let η := (d.data.windows.counts.edge j - (R / r j)^2 * normAmp (toAmp units y)^2) / 2
  have hη : 0 < η := half_pos (sub_pos.mpr hNumber)
  have hMargin : (R / r j)^2 * normAmp (toAmp units y)^2 < d.data.windows.counts.edge j - η := by
    dsimp only [η]
    linarith only [hNumber]
  have hCount := native_count_headroom_of_center x d.data.windows.counts hR j hyAmp hv hMargin
  exact ⟨η, hη, hGerm.and hCount⟩

/-- The active part of the same supplier has precisely the
`StagesOnGerms` conclusion used by native fraction calibration. -/
theorem stagesOnGerms_of_neighbouring_launchGerms
    {c : Constants} {x : Realized c} {f : Factors x} {J : ℝ}
    {a : QG.Canonical.BH.Pair J} (d : Canonical.BH.HighClock x f J) (P : FittedPath d.s a)
    (S : ∀ j, Stage d.s j) (width : ℕ)
    (hGerm : ∀ n (v : Fin n → Amp), (∀ i, Annular (v i)) →
      ∀ᶠ R in atTop, ∀ y ∈ launchCentres P R, ∀ j ≥ d.s.floor, neighbouring width R j →
        ∃ η > (0 : ℝ), ∀ᶠ p : Fin n → ℝ in 𝓝 0,
          let z := NativeFractionFit.nativePlane R j y v p
          let u := nativeVector (x := x) j z
          (S j).onTube z ∧ u ∈ x.F.number.root.domain ∧
            rawMean x.F.number u ≤ (r j)^2 * (d.data.windows.counts.edge j - η)) :
    StagesOnGerms d S (launchCentres P) := by
  intro n v hv
  exact (hGerm n v hv).mono fun R h y hy j hj ha =>
    h y hy j hj (active_neighbouring ha)

end QG.Scalar.Geometry.NativeCoefficientPlacedCover
