import QG.Scalar.Dynamics.Radiation.Shares.BroadIntervalTest
import QG.Scalar.Dynamics.Radiation.Shares.SharpBroadSquare
import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadCapJoin

/-! Removal of the radial windows and carrier with arbitrary inverse-power precision. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (legEnergy energy Windows windowSet)
open Canonical.CellRegion (carrier)

variable {c : Constants} {W : Windows} {L R D : ℕ → ℝ} {y : ℕ → Amp}
  {v : ℕ → completedHilbert.E}

private theorem broad_tail_absorb {L C D p : ℝ} (hL : 0 < L) (hC : C ≤ L) (hD : 0 ≤ D) :
    C*(L^(-(p+1))*D) ≤ L^(-p)*D := by
  apply (mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ L^(-(p+1))*D)).trans
  rw [← mul_assoc]
  nth_rw 1 [← Real.rpow_one L]
  rw [← Real.rpow_add hL,show (1:ℝ)+ -(p+1) = -p by ring]

/-- The same approximation misses the radial window and the cell carrier.
The statement is on the whole support in each number sector. -/
theorem BroadInputs.excluded (hL : Tendsto L atTop atTop) (hy : BroadLabels c L y)
    (hI : BroadIntervals c W L y) (h : BroadInputs (base c) L R D v) (start : ℝ)
    {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n in atTop,
      let u : completedHilbert.E :=
        pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) (v n)
      ∃ x : completedHilbert.E, ‖u-x‖ ≤ L n^(-p)*D n ∧
        ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m x k ≠ 0 →
          ¬(k ∈ windowSet c W m ∨ carrier c W start k) := by
  obtain ⟨M,hM,hBound⟩ := hy.bounded
  have hp' := add_pos hp one_pos
  filter_upwards [hL.eventually_ge_atTop 3, h.1, hy.smooth, hBound,
    hL.eventually (broad_radial_rate c W (M 2) (hM 2)),
    hL.eventually (broad_square_floor c W start), hL.eventually (broad_energy_join c),
    h.interval_test hL hy hI start hp', h.square hL hy hp',
    h.cut completedSectors rfl hL hy.centre (p+1) hp']
    with n hLarge hR hS hM' price floor join interval square cut
  intro u
  have hl : 0 < L n := by linarith
  have hD := (norm_nonneg _).trans hR.2.2
  obtain ⟨b,hb,_,_,hE⟩ := cut
  have hChoice : ∃ z : completedHilbert.E, ‖u-z‖ ≤ L n^(-(p+1))*D n ∧
      ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m z k ≠ 0 →
        energy c k ≤ L n^(101/100:ℝ) → ¬(k ∈ windowSet c W m ∨ carrier c W start k) := by
    rcases le_total (1/(1+(W.stage (L n):ℝ))^3) (normAmp (y n)) with hBig | hSmall
    · exact interval hBig
    have hCenter := (broad_square_center c hS.1).trans
      ((div_le_div_of_nonneg_right
        (mul_le_mul hSmall (hM' 2) (Real.sqrt_nonneg _) (by positivity)) c.quantum.le).trans
          price.2.1)
    obtain ⟨z,hz,hSquare⟩ := square price.1 hCenter
    refine ⟨z,hz,fun m => ?_⟩
    filter_upwards [hSquare m] with k hk hn he hHit
    exact (hk hn).not_ge (floor he hHit)
  obtain ⟨z,hz,hz'⟩ := hChoice
  obtain ⟨x,hx,hSupport⟩ := join hz hb hE
  refine ⟨x,hx.trans (broad_tail_absorb hl hLarge hD),fun m => ?_⟩
  filter_upwards [hSupport m,hz' m] with k hk hk' hn
  exact hk' (hk hn).2 (hk hn).1

theorem BroadInputs.carrier (hL : Tendsto L atTop atTop) (hy : BroadLabels c L y)
    (hI : BroadIntervals c W L y) (h : BroadInputs (base c) L R D v) (start : ℝ)
    {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n in atTop, ∀ {B : ℝ} (P : Op completedHilbert), NewtonColourMask c P →
      (∀ m v, ∀ᵐ k ∂volume, completedSectors.wave m (P v) k =
        ((newtonColourExclusion c W start B).value m k : ℂ) • completedSectors.wave m v k) →
      let u : completedHilbert.E :=
        pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) (v n)
      ‖P u-u‖ ≤ L n^(-p)*D n := by
  filter_upwards [hL.eventually_ge_atTop 2, h.1, h.excluded hL hy hI start (add_pos hp one_pos)]
    with n hLarge hR hCut B P hP wave u
  obtain ⟨x,hx,hx'⟩ := hCut
  exact (broad_exclusion_norm c W start hx hx' P hP wave).trans
    (broad_tail_absorb (by linarith) hLarge ((norm_nonneg _).trans hR.2.2))

end QG.Scalar.Dynamics.Radiation
