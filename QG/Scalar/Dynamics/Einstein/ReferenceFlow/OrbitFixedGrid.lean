import QG.Scalar.Dynamics.Einstein.Transport.OrbitFrequencySplit
import QG.Scalar.Dynamics.Einstein.Transport.OrbitGridMargin
import QG.Scalar.Dynamics.Radiation.ThinShells.SharpBroadGridInput

/-! The fixed grid for large-frequency entries at unit strength. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering Radiation QG.Spectral
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (legEnergy energy Windows windowSet)
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

private theorem orbit_grid_big {c : Constants} {W : Windows} {L : ℕ → ℝ}
    {x : ℕ → Amp} (hL : Tendsto L atTop atTop)
    (hx : BroadEntry c L (fun _ => 1) x) (hW : TrialOnsets W) (hLarge : BroadFrequencyLarge W L x) :
    ∀ᶠ n in atTop, 1/(1+(W.stage (L n):ℝ))^3 ≤ normAmp (toEnergy c (x n)) := by
  filter_upwards [orbit_frequency_floor hLarge hL hW hx, hL.eventually_ge_atTop 1,
    ((broad_share_stage_top W).comp hL).eventually_ge_atTop 1] with n hFloor hl hS
  let N := 1 + (W.stage (L n) : ℝ)
  let S := broadShareStage W (L n)
  have hN : 1 ≤ N := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hN₀ := zero_lt_one.trans_le hN
  have hSN : S ≤ N := by
    have hLStage : (L n)^(98/100 : ℝ) ≤ L n := Real.rpow_le_self_of_one_le hl (by norm_num)
    have hOrd : (W.stage ((L n)^(98/100 : ℝ)) : ℝ) ≤ (W.stage (L n) : ℝ) :=
      Nat.cast_le.mpr (W.increasing hLStage)
    exact hOrd.trans (le_add_of_nonneg_left zero_le_one)
  have hPow : (1/N^3)^2 ≤ xNorm 0 (toEnergy c (x n))^2 := calc
    _ = N^(-6 : ℝ) := by rw [Real.rpow_neg hN₀.le, show (6 : ℝ) = (6 : ℕ) by norm_num,
      Real.rpow_natCast, div_pow, one_pow, ← pow_mul, one_div]
    _ ≤ N^(-(3/2) : ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
    _ ≤ S^(-(3/2) : ℝ) := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hS) hSN (by norm_num)
    _ ≤ _ := hFloor.1.le
  rw [xNorm_zero_eq_normAmp] at hPow
  exact le_of_sq_le_sq hPow (Real.sqrt_nonneg _)

/-- A unit-strength large-frequency entry gives the fixed grid approximation
with the original incident norm bound and pointwise carrier exclusion. -/
theorem orbit_fixed_grid {c : Constants} {W : Windows} {L R D : ℕ → ℝ}
    {x : ℕ → Amp} {v : ℕ → completedHilbert.E}
    (h : BroadInputs (base c) L R D v) (hL : Tendsto L atTop atTop)
    (hx : BroadEntry c L (fun _ => 1) x)
    (hW : TrialOnsets W) (hLarge : BroadFrequencyLarge W L x)
    (Ec : ℝ) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n in atTop,
      let l := L n
      let u : completedHilbert.E :=
        pulseLabFrame (base c) completedSectors l (broadFrameLabel c L x n) (v n)
      let d := l*xNorm 0 (toEnergy c (x n))^2
      let t := l*(d/c.mass)/8
      let I := broadGridWindows l
      ∃ z : completedHilbert.E,
        (∀ V ∈ I, MeasurableSet V) ∧ ‖u-z‖ ≤ l^(-p)*D n ∧ ‖z‖ ≤ D n ∧
        (∀ m, ∀ᵐ k ∂volume, completedSectors.wave m z k ≠ 0 →
          ∀ V ∈ I, (∑ i, V.indicator id (legEnergy c (l • k i))) ≤ t) ∧
        ∀ (m : ℕ) (k : Shell m), 9*(d/c.mass)/10 ≤ energy c k → energy c k ≤ l^(101/100 : ℝ) →
          (∀ V ∈ I, (∑ i, V.indicator id (legEnergy c (l • k i))) ≤ 71*t/40) →
          ¬ Canonical.CellRegion.carrier c W Ec k := by
  obtain ⟨_,hy,hI⟩ := orbit_entry_labels W hL hx
  filter_upwards [hy.fixed_margin hL hI h Ec hp, orbit_grid_big hL hx hW hLarge, h.1]
    with n hMargin hBig hD
  intro l u d t I
  have hCentre : d/c.mass = l*(normAmp (toEnergy c (x n))^2/c.mass) := by
    dsimp only [d]
    rw [xNorm_zero_eq_normAmp, mul_div_assoc]
  have ht : t = l*(l*(normAmp (toEnergy c (x n))^2/c.mass))/8 := by
    dsimp only [t]
    rw [hCentre]
  obtain ⟨z,hMeas,hClose,hTest,hExclude⟩ := hMargin hBig
  have hGrid : ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m z k ≠ 0 →
      ∀ V ∈ I, (∑ i, V.indicator id (legEnergy c (l • k i))) ≤ t := by
    rw [ht]
    exact hTest
  obtain ⟨q,hqNorm,hqClose,hqGrid⟩ := broad_grid_join c l t I hMeas u u z hGrid
  have hu : ‖u‖ = ‖v n‖ :=
    (pulseLabFrame (base c) completedSectors l (broadFrameLabel c L x n)).norm_map _
  have hTail : ‖u-q‖ ≤ l^(-p)*D n + ‖u-u‖ := hqClose.trans (add_le_add hClose le_rfl)
  refine ⟨q,hMeas,(by simpa only [sub_self, norm_zero, add_zero] using hTail),
    hqNorm.trans (hu.trans_le hD.2.2), ?_,?_⟩
  · intro m
    exact (hqGrid m).mono fun _ hk hne => (hk hne).1
  · intro m k hLow hHigh hTest hCarrier
    exact hExclude k (by simpa only [hCentre] using hLow) hHigh
      (by simpa only [ht] using hTest) (Or.inr hCarrier)


end QG.Scalar.Dynamics.Einstein
