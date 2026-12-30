import QG.Scalar.Dynamics.Einstein.Transport.OrbitLabels
import QG.Scalar.Dynamics.Radiation.ThinShells.SharpBroadGridMargin

/-! Fixed interval tests for the bounded orbit labels. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields Radiation QG.Spectral
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (legEnergy energy Windows windowSet)
open Canonical.CellRegion (carrier)
open private broad_energy_mono from QG.Scalar.Dynamics.Radiation.Shares.BroadIntervalTest
open private fixed_grid broad_grid_radial_margin from
  QG.Scalar.Dynamics.Radiation.ThinShells.SharpBroadGridMargin
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {W : Windows} {L R D : ℕ → ℝ} {y : ℕ → Amp}
  {v : ℕ → completedHilbert.E}

/-- The fixed grid bounds the incident approximation and excludes the window
and carrier under the enlarged threshold. -/
theorem OrbitLabels.fixed_margin (hL : Tendsto L atTop atTop) (hy : OrbitLabels c L y)
    (hI : BroadIntervals c W L y) (h : BroadInputs (base c) L R D v)
    (start : ℝ) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n in atTop, 1/(1+(W.stage (L n):ℝ))^3 ≤ normAmp (y n) →
      let l := L n
      let d := l*(normAmp (y n)^2/c.mass)
      let t := l*d/8
      let u : completedHilbert.E :=
        pulseLabFrame (base c) completedSectors l (l • toAmp c (y n)) (v n)
      let I := broadGridWindows l
      ∃ z : completedHilbert.E,
        (∀ s ∈ I, MeasurableSet s) ∧ ‖u-z‖ ≤ l^(-p)*D n ∧
        (∀ m, ∀ᵐ k ∂volume, completedSectors.wave m z k ≠ 0 →
          ∀ s ∈ I, (∑ i, s.indicator id (legEnergy c (l • k i))) ≤ t) ∧
        ∀ {m : ℕ} (k : Shell m), 9*d/10 ≤ energy c k → energy c k ≤ l^(101/100 : ℝ) →
          (∀ s ∈ I, (∑ i, s.indicator id (legEnergy c (l • k i))) ≤ 71*t/40) →
          ¬(k ∈ windowSet c W m ∨ carrier c W start k) := by
  obtain ⟨m,hm⟩ := exists_nat_ge (2*(p+4))
  have hκ : 0 ≤ c.mass⁻¹ := inv_nonneg.mpr (mass_pos c).le
  obtain ⟨K,hK,bands⟩ := broad_physical_bands c m
  filter_upwards [hL.eventually_gt_atTop 0, h.1, h.2 m, hy.smooth, hI, hy.positive hL (m+1),
    hL.eventually fixed_grid, hL.eventually (broad_grid_radial_margin c W),
    hL.eventually (broad_grid_price c.mass⁻¹ K p hκ hK hp m hm),
    hL.eventually (broad_window_interval c W start), hL.eventually_ge_atTop 1]
    with n hl hR hG hS hRad hWeight grid margin price win hOne
  intro hBig l d t u I
  obtain ⟨hCard,hCell,hCover⟩ := grid
  have hMeas (s : Set ℝ) (hs : s ∈ I) : MeasurableSet s := by
    obtain ⟨_,_,rfl,_⟩ := hCell s hs
    exact measurableSet_Icc
  let b := l^(-1/100 : ℝ)
  have hb : 0 < b := Real.rpow_pos_of_pos hl _
  obtain ⟨z,hz,hTest⟩ := bands I hMeas hOne hb hS.1 hS.2 hG
  have hD := (norm_nonneg _).trans hR.2.2
  have hClose : ‖u-z‖ ≤ l^(-p)*D n := by
    apply hz.trans
    have hPrice := price hR.1 hR.2.1 hD (Real.sqrt_nonneg _) hWeight
    exact (mul_le_mul_of_nonneg_right (add_le_add hCard le_rfl)
      (nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hz) (by positivity))).trans hPrice
  obtain ⟨hLower,hLocal⟩ := margin hBig
  refine ⟨z,hMeas,hClose,?_,?_⟩
  · intro m
    filter_upwards [hTest m] with k hk hn s hs
    have hBand := (hk hn).2 s hs
    obtain ⟨lo,hi,rfl,hlo,hOrder,hhi,hSpan⟩ := hCell s hs
    have hGap := hLocal (Real.sqrt_nonneg _) (hRad lo hi hlo hOrder hhi hSpan)
    exact hBand.trans (calc
      _ ≤ l^2*((normAmp (y n)^2/c.mass)/8) :=
        mul_le_mul_of_nonneg_left hGap (sq_nonneg l)
      _ = t := by dsimp only [t,d]; ring)
  · intro m k hEnergy hCap hBound hHit
    obtain ⟨lo,hi,hlo,hOrder,hhi,hSpan,hMass⟩ := win (hLower.trans hEnergy) hCap hHit
    obtain ⟨s,hs,hSub⟩ := hCover lo hi hlo hOrder hhi hSpan
    have hSum := (hMass.trans (broad_energy_mono hSub c l k)).trans (hBound s hs)
    have hd : 0 < d := by
      have hPow : 0 < l^(199/200 : ℝ) := Real.rpow_pos_of_pos hl _
      linarith only [hPow,hLower]
    have hScaled := mul_le_mul_of_nonneg_left hEnergy hl.le
    have hld : 0 < l*d := mul_pos hl hd
    change l*energy c k/4 ≤ 71*t/40 at hSum
    dsimp only [t] at hSum
    linarith only [hSum,hScaled,hld]

end QG.Scalar.Dynamics.Einstein
