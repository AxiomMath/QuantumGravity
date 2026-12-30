import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyJets
import QG.Scalar.Laboratory.Newton.Flow.NewtonGradientShell
import QG.Scalar.Laboratory.Newton.Flow.NewtonLowDuality
import QG.Scalar.Laboratory.Newton.Flow.NewtonLowTest
import QG.Scalar.Laboratory.Newton.Flow.NewtonRowSupport

/-! Uniform low row tests imply a physical gradient shell bound for the finite energy. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Fields Scattering Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open Geometry.Dirichlet
open private strongFree strongFree_hasFDerivAt from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh}
    {a C₀ : ℝ} {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)

/-- Only the rows near the current free energy contribute to the tested
gradient. The free part also has the required square-root shell bound. -/
theorem newton_gradient_shell_of_low
    (G : TrialShellBounds x.F.energy (P.rows d) (c.mass*a) (24*(c.mass/4800)/c.mass))
    (row : ∀ S ≥ (1:ℝ), ∀ R ≥ (0:ℝ), ∃ C ≥ (0:ℝ),
      ∀ᶠ i : ℕ in atTop, ∀ {L : ℝ} (hL : 0 < L), L/scale i ∈ Icc 1 S →
      ∀ {u : ℝ}, u ∈ Ioc (0:ℝ) 1 → ∀ {y v : Amp}, X 2 y →
        Amplitude (weightAmp newtonInverseFrequency y) →
        X 2 v → (∀ k, u ≤ ‖k‖ → v k = 0) →
      ‖newtonPoint y‖ ≤ newtonPhaseRadius c a → normAmp (weightAmp newtonInverseFrequency y) ≤ R →
        |fderiv ℝ (newtonPhysicalRow d P hL i) (newtonPoint y) (newtonPoint v)| ≤
          C * Real.sqrt u * normAmp v) :
    NewtonGradientShell d P := by
  intro lo hlo R hR
  let S := max 1 (4 * (c.mass * a) / lo)
  obtain ⟨C, hC, hRow⟩ := row S (le_max_left _ _) R hR
  let B := 2 * R + 5 * C
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B, hB, ?_⟩
  filter_upwards [newton_dyad_list_tail (hi := c.mass*a/4) G.scale_pos hlo hRow] with L hTail
  intro hL I hI hKernel y g hy hyBall hyW hyNorm hg he u hu
  let z := newtonPoint y
  let f := newtonPhysicalRow d P hL
  have hz : ‖z‖ ≤ newtonPhaseRadius c a := (newton_point_norm_le hy).trans hyBall.le
  have hUpper : 4 * (c.mass * a / 4) ≤ c.mass * a := le_of_eq (by ring)
  have hScale (i : ℕ) (hi : i ∈ I) : L / scale i ∈ Icc 1 S := by
    obtain ⟨h₁, h₂⟩ := newton_dyad_list_scale G.scale_pos hL hlo hUpper hI i hi
    exact ⟨h₁, h₂.trans (le_max_right _ _)⟩
  obtain ⟨J, hJ, hNear⟩ := newton_energy_near d P G (L * strongFree z)
  have hSumGrad := newton_gradient_sum (I := I) (f := f) (x := z) (fun i hi => hKernel i hi z)
  have hDeriv : HasFDerivAt (newtonPhysicalEnergy d P hL I)
      (trialWeakPhasePair (z + newtonGradient (fun t => ∑ i ∈ I, f i t) z)) z := by
    rw [map_add]
    exact (strongFree_hasFDerivAt z).fun_add hSumGrad.1
  refine newton_low_duality hg (mul_nonneg hB (Real.sqrt_nonneg u)) ?_
  intro v hv hSupport
  let t := newtonPoint v
  have hPair : trialWeakPhasePair (newtonPoint g) t =
      trialWeakPhasePair z t + ∑ i ∈ I, fderiv ℝ (f i) z t := by
    rw [he, newton_gradient_eq hDeriv, map_add, add_apply, hSumGrad.2, map_sum, sum_apply]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [(hKernel i hi z).fderiv]
  have hSum : (∑ i ∈ I ∩ J, fderiv ℝ (f i) z t) = ∑ i ∈ I, fderiv ℝ (f i) z t := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro i hi hNot
    have hiJ : i ∉ J := fun hj => hNot (Finset.mem_inter.mpr ⟨hi, hj⟩)
    have hOff := newton_row_off_near d P hL hNear hiJ (z := z) rfl
    change fderiv ℝ (newtonPhysicalRow d P hL i) z t = 0
    rw [hOff.fderiv_eq (𝕜 := ℝ), fderiv_const_apply, zero_apply]
  have hCard : ((I ∩ J).card : ℝ) ≤ 5 := by
    exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans hJ
  have hvNorm : 0 ≤ normAmp v := Real.sqrt_nonneg _
  have hSumBound : |∑ i ∈ I, fderiv ℝ (f i) z t| ≤ 5 * C * Real.sqrt u * normAmp v := by
    rw [← hSum]
    calc
      _ ≤ ∑ i ∈ I ∩ J, |fderiv ℝ (f i) z t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ I ∩ J, C * Real.sqrt u * normAmp v := by
        apply Finset.sum_le_sum
        intro i hi
        have hiI := (Finset.mem_inter.mp hi).1
        exact hTail I hI i hiI hL (hScale i hiI) hu hy hyW hv hSupport hz hyNorm
      _ = ((I ∩ J).card : ℝ) * (C * Real.sqrt u * normAmp v) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 5 * (C * Real.sqrt u * normAmp v) :=
        mul_le_mul_of_nonneg_right hCard (mul_nonneg (mul_nonneg hC (Real.sqrt_nonneg u)) hvNorm)
      _ = _ := by ring
  have huRoot : u ≤ Real.sqrt u := Real.le_sqrt_of_sq_le (by
    rw [pow_two]
    exact mul_le_of_le_one_right hu.1.le hu.2)
  have hFree : |trialWeakPhasePair z t| ≤ 2 * R * Real.sqrt u * normAmp v := by
    refine (newton_inverse_low hy hyW hu.1 hv hSupport).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hyNorm (by norm_num)) huRoot hu.1.le (by positivity))
      hvNorm
  rw [hPair]
  exact ((abs_add_le _ _).trans (add_le_add hFree hSumBound)).trans_eq (by dsimp only [B]; ring)

end QG.Scalar.Laboratory
