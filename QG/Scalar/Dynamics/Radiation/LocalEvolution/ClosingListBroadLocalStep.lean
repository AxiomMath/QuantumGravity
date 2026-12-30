import QG.Scalar.Dynamics.Radiation.LocalEvolution.ClosingListBroadLocalCut
import QG.Scalar.Dynamics.Radiation.LocalEvolution.ClosingListBroadLocalParts
import QG.Scalar.Dynamics.Radiation.LocalEvolution.ClosingListBroadLocalScales
import QG.Scalar.Dynamics.Radiation.LocalEvolution.LargeBroadLocalBudget
import QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadLocalDouble

/-! A simultaneous support approximation after one signed local step. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering QG.Spectral
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Scalar.Laboratory (NewtonLocalGroup NewtonLocalRotation newtonColourBand)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

/-- The signed local flow preserves the four support tests at the widened
cutoffs, up to a contractive approximation of arbitrarily small power error. -/
theorem BroadLocalLimits.step {c : Constants} {N j₀ visible : ℕ}
    {η Ec δ a : ℝ} {W : Windows} {C : WickVertexCubeFamily N}
    {Z : Choice c C 25 η j₀ W} {F : Bool → NewtonLocalGroup c}
    (lim : BroadLocalLimits Z F) (Y : NewtonRows Z visible Ec δ a)
    (rot : NewtonLocalRotation Z F) (p : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ (b : Bool) {d R h g u r s τ : ℝ},
      l^(99/100:ℝ) ≤ d → 1 ≤ R → R ≤ l^(41/100:ℝ) →
      h ∈ Icc (1/1000:ℝ) (5/1000) → g ∈ Icc (18/10:ℝ) (185/100) →
      u ∈ Icc (1/8:ℝ) (1/4) → d/16000 ≤ r → s ∈ Icc (64:ℝ) 128 →
      |τ| ≤ c.hbar⁻¹ →
      ∀ {v}, BroadLocalCut c W l d R h g u r s v →
        ∃ z, ‖(F b).flow τ v-z‖ ≤ l^(-p)*‖v‖ ∧ ‖z‖ ≤ ‖v‖ ∧
          BroadLocalCut c W l d R (h+4/1000) (g+5/100) (2*u) (2*r) (s/2) z := by
  obtain ⟨k₀, hLate⟩ := eventually_atTop.1 (lim.parts.and (lim.double Y rot))
  filter_upwards [eventually_ge_atTop (10:ℝ), broad_local_scales c Z.window.C₁ (p+1) k₀,
    broad_local_budget c W (p+1)] with l hl hScales hBudget
  intro b d R h g u r s τ hd hR hRTop hh hg hu hr hs hτ v hc
  let H := l^h/l
  let A := H*R
  let H' := l^(h+4/1000)/l
  let A' := H'*R
  let q := (W.stage (l^5):ℝ)^(-(23/32):ℝ)
  let θSquare := l^(1/10:ℝ)
  let ε := l^(-(p+1))
  let y := (F b).flow τ v
  have hl₀ : 0 < l := (by norm_num : (0:ℝ) < 10).trans_le hl
  have hd₀ := (Real.rpow_pos_of_pos hl₀ (99/100:ℝ)).trans_le hd
  have hr₀ : 0 ≤ r := (div_nonneg hd₀.le (by norm_num : (0:ℝ) ≤ 16000)).trans hr
  have hR₀ := zero_le_one.trans hR
  have hHA : H ≤ A := le_mul_of_one_le_right (by dsimp [H]; positivity) hR
  have hA'₀ : 0 ≤ A' := by
    dsimp [A', H']
    exact mul_nonneg (div_nonneg (Real.rpow_nonneg hl₀.le _) hl₀.le) hR₀
  obtain ⟨K, U, V, hK, hKParity, hUParity, hVParity, hRadius, hAK, _, hHU, hUH,
    hGlo, hGhi, hStep₁, θ, hθ, hStep, hExpHigh⟩ := hScales b hh hg hR hRTop
  obtain ⟨_, hθSquare, hθSquareK, hSquareFloor, hExpSquare, hExpBand, hExpLow⟩ :=
    hBudget hd hr hs hRadius
  have hInputParts : ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m v k ≠ 0 →
      (∑ i, if H < c.hbar*‖k i‖ then c.hbar*‖k i‖ else 0) ≤ A ∧
      (∑ i, if c.hbar*‖k i‖ < l^(-g) then c.hbar*‖k i‖ else 0) ≤ r :=
    fun m => (hc m).mono fun _ hk hn => (hk hn).2.2
  have hInputDouble : ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m v k ≠ 0 →
      (freeTotal c.hbar k).1 ∈ newtonColourBand d u ∧
      s*q < ∑ i, frequency c (k i)^2 :=
    fun m => (hc m).mono fun _ hk hn => ⟨(hk hn).1, (hk hn).2.1⟩
  have hVac := broad_local_vacuum_high c K hHA hAK
    (fun m => (hInputParts m).mono fun _ hk hn => (hk hn).1)
  obtain ⟨hParts, hDouble⟩ := hLate K hK
  obtain ⟨vParts, hPartsNear, hPartsNorm, hPartsWave⟩ :=
    hParts b hKParity U V hUParity hVParity
      (θ := θ) (H := H) (A := A) (H' := H') (A' := A') (g := l^(-g))
      (d := r) (g' := l^(-(g+5/100))) hθ hStep hStep₁ hτ hA'₀ hr₀
      hHU hUH hGlo hGhi hVac hInputParts
  obtain ⟨vDouble, hDoubleNear, _, hDoubleWave⟩ :=
    hDouble b hKParity (θ := θSquare) (a := s*q)
      hθSquare hθSquareK hSquareFloor hτ hd₀ hu hVac hInputDouble
  have hPartsError : ‖y-vParts‖ ≤ (2*ε)*‖v‖ :=
    hPartsNear.trans (mul_le_mul_of_nonneg_right
      ((add_le_add hExpHigh hExpLow).trans_eq (by rw [two_mul])) (norm_nonneg _))
  have hDoubleError : ‖y-vDouble‖ ≤ (2*ε)*‖v‖ :=
    hDoubleNear.trans (mul_le_mul_of_nonneg_right
      ((add_le_add hExpBand hExpSquare).trans_eq (by rw [two_mul])) (norm_nonneg _))
  have hHalf : (s*q)/2 = (s/2)*q := by ring
  obtain ⟨z, hz, hzNorm, hzCut⟩ := broad_local_join c W l d R
    (h+4/1000) (g+5/100) (2*u) (2*r) (s/2) hPartsError hDoubleError hPartsNorm
    (fun m => (hPartsWave m).mono fun _ hk hn => (hk hn).2)
    (fun m => (hDoubleWave m).mono fun _ hk hn => by
      simpa only [hHalf, q] using (hk hn).2)
  have hError : 10*ε ≤ l^(-p) := calc
    10*ε ≤ l*ε := mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg hl₀.le _)
    _ = l^(1:ℝ)*ε := by rw [Real.rpow_one]
    _ = l^(-p) := by
      dsimp [ε]
      rw [← Real.rpow_add hl₀, show (1:ℝ)+(-(p+1)) = -p by ring]
  refine ⟨z, ?_, hzNorm.trans_eq (((F b).flow τ).norm_map v), hzCut⟩
  calc
    ‖y-z‖ ≤ (2*ε)*‖v‖ + 4*((2*ε)*‖v‖) := hz
    _ = (10*ε)*‖v‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hError (norm_nonneg _)

end QG.Scalar.Dynamics.Radiation
