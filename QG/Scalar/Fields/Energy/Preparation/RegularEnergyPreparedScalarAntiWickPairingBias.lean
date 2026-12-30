import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickPairingNative
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickPairingWindows

/-! The transported coherent seed on the native diagonal, with the
spatial pair leakage and local Gaussian bias both retained. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace NNReal

namespace QG.Scalar.Fields

open ScalarModel BH Boson
open QG.Scalar.Geometry.NativeAntiWickCoherent
open private regularCoherentPairValue_translate_valid from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickPairValue
open private regularPairing_scale_label regularPairing_native_weighted_integrable from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickPairingNative

variable {H : Hilbert} {ι : Type*} [Fintype ι]

/-- On the scaled native coherent state the whole spatial pair sum gives
the probe-power-squared integral of the compact mesh symbol up to the
two wide-cut errors and the local anti-Wick bias. The bounded free
contribution retains its actual cutoff. -/
theorem regularTransportedEnergyFitSeed_native_diagonal (S : Sectors H) (P : DS.Modes)
    (c : Constants) (s : Schedule) (j : ℕ) (h : ℝ) (hh : 0 < h) (wide : Plateau)
    (taper : ℝ → ℝ) (htaper : Measurable taper) (probe : ι → Amp) (hp : ∀ i, Amplitude (probe i))
    (A : RegularCutPairAnalysis H ι) (hA : RegularCutPairRealizes S c s j wide probe A)
    (L : ℝ) (hs : ∀ i q p, q ∉ regularRemovalAnnulus c s j L → probe i q p = 0)
    (B : MeshSpace P → ℝ) (hB : ContDiff ℝ 2 B) (hcomp : HasCompactSupport B) :
    let F := S.fock h
    let M := regularCoherentIntegral S P _ (regularFitLocalSymbol_integrable P
      (by unfold r; positivity : r j ≠ 0) hB hcomp)
    let free := regularCoherentFitFree S c (s.band j) (r j) taper htaper wide j
    let K := regularTransportedEnergyFitSeed S P c s j h hh taper htaper wide B hB hcomp A
    let D := (activeObservable c (s.band j) (r j)).spectral S
    let cap := wide.edge j - 2 * ((s.band j)^2 / (r j)^2)
    ∃ (dB : ℝ≥0) (dΔ : ℝ),
      LipschitzWith dB (fderiv ℝ B) ∧ (∀ z, ‖regularModeLaplacian P B z‖ ≤ dΔ) ∧
      ∀ {z : Amp} (_hz : Amplitude z),
        let f := (r j : ℂ) • z
        let u := F.D f F.o
        let value := fun i k => regularCoherentPairValue j (probe i) (probe k) f
        ∀ hLp : ∀ i k, MemLp (value i k) 2 volume,
          let p := fun i k => (hLp i k).toLp (value i k)
          let ε := fun i k => (‖A i k‖ + ‖p i k‖) * Real.sqrt ((D.law u).real (Ioi cap))
          let κ := (r j)⁻¹ ^ 2 * ((dB : ℝ) * P.d + dΔ)
          ‖(⟪u, K u⟫_ℂ).re - ((⟪u, free u⟫_ℂ).re +
            ∫ y : Space3, regularEnergyProbePower probe (DS.translate y z)^2 *
              B (label P (DS.translate y z)))‖ ≤
              ∑ i : ι, ∑ k : ι, (‖M‖ * (ε i k * ‖p i k‖ + ‖p i k‖ * ε i k + ε i k * ε i k) +
                κ * ∫ y : Space3, ‖value i k y‖^2) := by
  intro F M free K D cap
  have hr : r j ≠ 0 := by unfold r; positivity
  obtain ⟨dB, dΔ, hLip, hLap, hBias⟩ := regularCoherentIntegral_compact_middle_bias S P hr B hB hcomp
  refine ⟨dB, dΔ, hLip, hLap, ?_⟩
  intro z hz f u value hLp p ε κ
  have hf : Amplitude f := amplitude_smul _ hz
  let grid (i k : ι) (y : Space3) := ‖value i k y‖^2 * B (label P (DS.translate y z))
  let W (i k : ι) := regularTransportedPairOperator S h hh M (A i k) (A i k)
  let err (i k : ι) := ‖M‖ * (ε i k * ‖p i k‖ + ‖p i k‖ * ε i k + ε i k * ε i k) +
    κ * ∫ y : Space3, ‖value i k y‖^2
  have hRow (i k : ι) : ‖(⟪u, W i k u⟫_ℂ).re - ∫ y : Space3, grid i k y‖ ≤ err i k := by
    let I (y : Space3) := conj (value i k y) * value i k y * ⟪F.D (DS.translate y f) F.o,
      M (F.D (DS.translate y f) F.o)⟫_ℂ
    obtain ⟨hI, hRaw⟩ := regularTransportedPair_coherent_wide S c s j h hh
      wide probe A hA M i k i k L hs hf hf (hLp i k) (hLp i k)
    change Integrable I at hI
    change ‖⟪u, W i k u⟫_ℂ - ∫ y : Space3, I y‖ ≤ _ at hRaw
    have hGrid : Integrable (grid i k) :=
      regularPairing_native_weighted_integrable P j hz B hB.continuous hcomp (hLp i k)
    have hEarly : ‖(⟪u, W i k u⟫_ℂ).re - (∫ y : Space3, I y).re‖ ≤
        ‖M‖ * (ε i k * ‖p i k‖ + ‖p i k‖ * ε i k + ε i k * ε i k) := by
      rw [← Complex.sub_re, Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans hRaw
    have hLate :
        ‖(∫ y : Space3, I y).re - ∫ y : Space3, grid i k y‖ ≤
          κ * ∫ y : Space3, ‖value i k y‖^2 := by
      have hRe : (∫ y : Space3, I y).re = ∫ y : Space3, (I y).re :=
        (integral_re hI).symm
      have hReIntegrable : Integrable (fun y : Space3 => (I y).re) := hI.re
      rw [hRe, ← integral_sub hReIntegrable hGrid, ← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans
        (integral_mono_ae ((hReIntegrable.sub hGrid).norm)
          (((hLp i k).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).const_mul κ) ?_)
      refine ae_of_all _ fun y => ?_
      have hLocal := hBias (DS.translate y f) (regularCoherentPairValue_translate_valid y hf)
      rw [show (r j)⁻¹ • label P (DS.translate y f) = _ from regularPairing_scale_label P j z y] at hLocal
      have hIre : (I y).re = ‖value i k y‖^2 *
          (⟪F.D (DS.translate y f) F.o, M (F.D (DS.translate y f) F.o)⟫_ℂ).re := by
        dsimp only [I]
        rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.mul_re]
        simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      change ‖(I y).re - grid i k y‖ ≤ κ * ‖value i k y‖^2
      rw [hIre, show grid i k y = _ from rfl, ← mul_sub, norm_mul,
        Real.norm_of_nonneg (sq_nonneg _), mul_comm κ]
      exact mul_le_mul_of_nonneg_left hLocal (sq_nonneg _)
    have hSplit : (⟪u, W i k u⟫_ℂ).re - (∫ y : Space3, grid i k y) =
        ((⟪u, W i k u⟫_ℂ).re - (∫ y : Space3, I y).re) +
          ((∫ y : Space3, I y).re - ∫ y : Space3, grid i k y) := by ring
    rw [hSplit]
    exact (norm_add_le _ _).trans (add_le_add hEarly hLate)
  have hSeed : (⟪u, K u⟫_ℂ).re = (⟪u, free u⟫_ℂ).re +
      ∑ i : ι, ∑ k : ι, (⟪u, W i k u⟫_ℂ).re := by
    simp only [K, regularTransportedEnergyFitSeed_eq, add_apply, sum_apply, inner_add_right,
      inner_sum, Complex.add_re, Complex.re_sum, free, W, M]
  rw [hSeed, ← regularCoherentPairValue_native_integral P j probe hp hz B hB.continuous hcomp hLp,
    add_sub_add_left_eq_sub]
  change ‖(∑ i : ι, ∑ k : ι, (⟪u, W i k u⟫_ℂ).re) - ∑ i : ι, ∑ k : ι, ∫ y : Space3, grid i k y‖ ≤ _
  simp only [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hRow i k)

end QG.Scalar.Fields
