import QG.Scalar.Dynamics.Einstein.Transport.OrbitLabels
import QG.Scalar.Dynamics.Radiation.Shares.BroadIntervalTest

/-! The incident interval test on broad columns with non-negligible total energy. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields Radiation QG.Spectral
open private broad_energy_mono broad_interval_contradiction from
  QG.Scalar.Dynamics.Radiation.Shares.BroadIntervalTest

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (legEnergy energy Windows windowSet)
open Canonical.CellRegion (carrier)

variable {c : Constants} {W : Windows} {L R D : ℕ → ℝ} {y : ℕ → Amp}
  {v : ℕ → completedHilbert.E}

/-- A single spectral cut excludes every two-cluster window and carrier
up to the stated energy ceiling. The approximation has arbitrary order. -/
theorem OrbitLabels.interval_test (hL : Tendsto L atTop atTop) (hy : OrbitLabels c L y)
    (hI : BroadIntervals c W L y) (h : BroadInputs (base c) L R D v)
    (start : ℝ) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n in atTop, 1/(1+(W.stage (L n):ℝ))^3 ≤ normAmp (y n) →
      let u : completedHilbert.E :=
        pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) (v n)
      ∃ z : completedHilbert.E, ‖u-z‖ ≤ L n^(-p)*D n ∧
        ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m z k ≠ 0 →
          energy c k ≤ L n^(101/100:ℝ) → ¬(k ∈ windowSet c W m ∨ carrier c W start k) := by
  obtain ⟨m,hm⟩ := exists_nat_ge (2*(p+4))
  have hκ : 0 ≤ c.mass⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  obtain ⟨K,hK,bands⟩ := broad_physical_bands c m
  filter_upwards [hL.eventually_gt_atTop 0, h.1, h.2 m, hy.smooth, hI, hy.positive hL (m+1),
    hL.eventually broad_interval_grid, hL.eventually (broad_radial_rate c W 0 le_rfl),
    hL.eventually (broad_grid_price c.mass⁻¹ K p hκ hK hp m hm),
    hL.eventually (broad_window_interval c W start), hL.eventually_ge_atTop 1]
    with n hl hR hG hS hRad hWeight grid rate price win hOne
  intro hBig u
  obtain ⟨I,hCard,hCell,hCover⟩ := grid
  have hMeas (s : Set ℝ) (hs : s ∈ I) : MeasurableSet s := by
    obtain ⟨_,_,rfl,_⟩ := hCell s hs
    exact measurableSet_Icc
  let l := L n
  let b := l^(-1/100:ℝ)
  have hb : 0 < b := Real.rpow_pos_of_pos hl _
  obtain ⟨z,hz,hTest⟩ := bands I hMeas hOne hb hS.1 hS.2 hG
  have hD := (norm_nonneg _).trans hR.2.2
  refine ⟨z,hz.trans ?_,?_⟩
  · have hPrice := price hR.1 hR.2.1 hD (Real.sqrt_nonneg _) hWeight
    exact (mul_le_mul_of_nonneg_right (add_le_add hCard le_rfl)
      (nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hz) (by positivity))).trans hPrice
  · intro j
    filter_upwards [hTest j] with k hk hn hCap hHit
    obtain ⟨hEnergy,hLocal⟩ := hk hn
    have hMin := (rate.2.2 hBig (z := 0) le_rfl (by positivity)).1
    obtain ⟨a,b',ha,hab,hUpper,hWidth,hMass⟩ := win (hMin.trans hEnergy) hCap hHit
    obtain ⟨s,hs,hSub⟩ := hCover a b' ha hab hUpper hWidth
    have hSum := (hMass.trans (broad_energy_mono hSub c l k)).trans (hLocal s hs)
    obtain ⟨lo,hi,rfl,hlo,hOrder,hhi,hSpan⟩ := hCell s hs
    have hGap := (rate.2.2 hBig (Real.sqrt_nonneg _) (hRad lo hi hlo hOrder hhi hSpan)).2
    exact (broad_interval_contradiction hl hEnergy hGap).not_ge hSum

end QG.Scalar.Dynamics.Einstein
