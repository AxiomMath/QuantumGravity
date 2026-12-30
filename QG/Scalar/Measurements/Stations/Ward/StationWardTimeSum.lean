import QG.Scalar.Measurements.Stations.Waves.StationWaveSignedLists
import QG.Scalar.Measurements.Stations.Ward.StationWardTimePair
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The negative-frequency pairing estimate for the joint radial path. -/

open MeasureTheory Set QG.ScalarModel.Null
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Packaging the active harmonics into one Hilbert product lets the single-path
time estimate use the total derivative energy of the coupled response. -/
theorem stationWardTimeSum {l H B : ℝ} (hl : 0 < l) (hH : 1 ≤ H) (hB : 0 < B)
    (S : Finset (ModeIndex × ℤ)) (hS : ∀ i ∈ S, i.2 < 0 ∧ H ≤ 1+|(i.2:ℝ)|)
    (x : ModeIndex × ℤ → Lp ℂ 2 (volume : Measure ℝ))
    (Z V : ModeIndex → ℝ → Lp ℂ 2 (volume : Measure ℝ))
    (path : ∀ m ∈ S.image Prod.fst, ContinuousOn (V m) (Icc 0 l) ∧
      (∀ t ∈ Icc 0 l, HasDerivAt (Z m) (V m t) t) ∧ Z m 0 = 0 ∧ Z m l = 0)
    (cost : (∑ m ∈ S.image Prod.fst, ∫ t in (0:ℝ)..l, ‖V m t‖^2) ≤
      B^2 * ∑ i ∈ S, ‖x i‖^2) :
    |∑ m ∈ S.image Prod.fst, ∫ t in (0:ℝ)..l,
      (⟪Z m t, stationWavePolynomial l (stationWaveFrequencies S m) (fun n => x (m,n)) t⟫_ℂ).im| ≤
      (B*l/Real.pi)/H * ∑ i ∈ S, ‖x i‖^2 := by
  classical
  let M := S.image Prod.fst
  let N := S.image Prod.snd
  let R := Lp ℂ 2 (volume : Measure ℝ)
  let E := PiLp 2 (fun _ : M => R)
  let A (t : ℝ) : E := WithLp.toLp 2 (fun m : M => Z m t)
  let W (t : ℝ) : E := WithLp.toLp 2 (fun m : M => V m t)
  let X (n : ℤ) : E := WithLp.toLp 2 (fun m : M => if (m.val,n) ∈ S then x (m.val,n) else 0)
  let P (m : ModeIndex) := stationWavePolynomial l (stationWaveFrequencies S m) (fun n => x (m,n))
  have hN (n : ℤ) (hn : n ∈ N) : n < 0 ∧ H ≤ 1+|(n:ℝ)| := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
    exact hS i hi
  have hFreq (m : ModeIndex) (n : ℤ) : n ∈ stationWaveFrequencies S m ↔ (m,n) ∈ S := by
    rw [stationWaveFrequencies, Finset.mem_image]
    constructor
    · rintro ⟨⟨j,k⟩, hi, rfl⟩
      obtain ⟨hiS, rfl⟩ := Finset.mem_filter.mp hi
      exact hiS
    · intro hi
      exact ⟨(m,n), Finset.mem_filter.mpr ⟨hi,rfl⟩, rfl⟩
  have hPoly (m : M) (t : ℝ) : stationWavePolynomial l N X t m = P m t := by
    let L := PiLp.proj (𝕜 := ℂ) 2 (fun _ : M => R) m
    have hSum :
        (∑ n ∈ N, fourier n (t : AddCircle l) • X n) m =
          ∑ n ∈ N, fourier n (t : AddCircle l) • (X n) m := by
      have h := map_sum L (fun n => fourier n (t : AddCircle l) • X n) N
      change (∑ n ∈ N, fourier n (t : AddCircle l) • X n) m =
        ∑ n ∈ N, (fourier n (t : AddCircle l) • X n) m at h
      exact h
    change ((Real.sqrt l)⁻¹ • (∑ n ∈ N, fourier n (t : AddCircle l) • X n) : E) m =
      (Real.sqrt l)⁻¹ • ∑ n ∈ stationWaveFrequencies S m, fourier n (t : AddCircle l) • x (m,n)
    rw [PiLp.smul_apply, hSum]
    apply congrArg (fun a : R => (Real.sqrt l)⁻¹ • a)
    simp only [X]
    have hSubset : stationWaveFrequencies S m ⊆ N :=
      fun n hn => Finset.mem_image_of_mem Prod.snd ((hFreq m n).mp hn)
    calc
      _ = ∑ n ∈ stationWaveFrequencies S m,
          fourier n (t : AddCircle l) • (if (m.val,n) ∈ S then x (m.val,n) else 0) := by
        symm
        apply Finset.sum_subset hSubset
        intro n _ hn
        rw [ite_eq_right (fun hi => hn ((hFreq m n).mpr hi)), smul_zero]
      _ = _ := Finset.sum_congr rfl fun n hn => by rw [ite_eq_left ((hFreq m n).mp hn)]
  have hX : (∑ n ∈ N, ‖X n‖^2) = ∑ i ∈ S, ‖x i‖^2 := by
    let f (i : ModeIndex × ℤ) := if i ∈ S then ‖x i‖^2 else 0
    have hNorm (n : ℤ) : ‖X n‖^2 = ∑ m ∈ M, f (m,n) := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc
        _ = ∑ m : M, f (m,n) := by
          apply Finset.sum_congr rfl
          intro m _
          by_cases hm : (m.val,n) ∈ S <;> simp [X, f, hm]
        _ = _ := Finset.sum_coe_sort M (fun m => f (m,n))
    have hFilter : (M ×ˢ N).filter (fun i => i ∈ S) = S := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨And.right, fun hi => ⟨⟨Finset.mem_image_of_mem Prod.fst hi,
        Finset.mem_image_of_mem Prod.snd hi⟩, hi⟩⟩
    simp_rw [hNorm]
    rw [Finset.sum_comm, ← Finset.sum_product]
    change (∑ i ∈ M ×ˢ N, if i ∈ S then ‖x i‖^2 else 0) = _
    rw [← Finset.sum_filter, hFilter]
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : M => R)).symm.toContinuousLinearMap
  have hW : ContinuousOn W (Icc 0 l) := by
    apply L.continuous.comp_continuousOn
    exact continuousOn_pi.mpr fun m : M => (path m m.property).1
  have hA (t : ℝ) (ht : t ∈ Icc 0 l) : HasDerivAt A (W t) t :=
    L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mpr fun m : M => (path m m.property).2.1 t ht)
  have hA₀ : A 0 = 0 := by
    apply PiLp.ext
    intro m
    exact (path m m.property).2.2.1
  have hA₁ : A l = 0 := by
    apply PiLp.ext
    intro m
    exact (path m m.property).2.2.2
  have hNormV (t : ℝ) : ‖W t‖^2 = ∑ m : M, ‖V m t‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
  have hIntV : (∫ t in (0:ℝ)..l, ‖W t‖^2) = ∑ m ∈ M, ∫ t in (0:ℝ)..l, ‖V m t‖^2 := by
    simp_rw [hNormV]
    rw [intervalIntegral.integral_finsetSum (f := fun (m : M) t => ‖V m t‖^2)
      (fun m _ => ((path m m.property).1.norm.pow 2).intervalIntegrable_of_Icc hl.le)]
    exact Finset.sum_coe_sort M (fun m => ∫ t in (0:ℝ)..l, ‖V m t‖^2)
  have hTotal : (∫ t in (0:ℝ)..l, ‖W t‖^2) ≤ B^2 * ∑ n ∈ N, ‖X n‖^2 := by
    rw [hIntV, hX]
    exact cost
  have hIntP : (∫ t in (0:ℝ)..l, (⟪A t, stationWavePolynomial l N X t⟫_ℂ).im) =
      ∑ m ∈ M, ∫ t in (0:ℝ)..l, (⟪Z m t, P m t⟫_ℂ).im := by
    have hInner (t : ℝ) :
        (⟪A t, stationWavePolynomial l N X t⟫_ℂ).im = ∑ m : M, (⟪Z m t, P m t⟫_ℂ).im := by
      change (∑ m : M, ⟪A t m, stationWavePolynomial l N X t m⟫_ℂ).im = _
      simp only [Complex.im_sum, hPoly]
      rfl
    simp_rw [hInner]
    have hContP (m : M) : Continuous (P m) := by
      unfold P stationWavePolynomial
      exact continuous_const.smul (continuous_finsetSum _ fun n _ =>
        ((map_continuous (fourier n)).comp (AddCircle.continuous_mk' _)).smul continuous_const)
    have hContZ (m : M) : ContinuousOn (Z m) (Icc 0 l) :=
      fun t ht => ((path m m.property).2.1 t ht).continuousAt.continuousWithinAt
    rw [intervalIntegral.integral_finsetSum (f := fun (m : M) t => (⟪Z m t, P m t⟫_ℂ).im)
      (fun m _ => (Complex.continuous_im.comp_continuousOn
        ((hContZ m).inner (hContP m).continuousOn)).intervalIntegrable_of_Icc hl.le)]
    exact Finset.sum_coe_sort M (fun m => ∫ t in (0:ℝ)..l, (⟪Z m t, P m t⟫_ℂ).im)
  have hPair := stationWardTimePair hl hH hB N hN X A W hW hA hA₀ hA₁ hTotal
  rwa [hIntP, hX] at hPair

end QG.Scalar.Measurements.Stations
