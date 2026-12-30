import QG.Scalar.Integration.Calibration.GaussianQuadratureAnnihilation
import QG.Scalar.Integration.Calibration.WeightedAnnihilationParseval
import QG.Scalar.Geometry.Normalization.PriorGaussianPreparedCarrierPowerGraphs
import QG.Scalar.Fields.Operators.Lines

/-! The actual finite Gaussian weighted occupation as a signed contraction. -/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Witness Canonical.BH.Calibration Recognition Spectral Removal
open QG.Scalar.Geometry QG.Scalar.Geometry.PriorGaussian QG.Scalar.Fields
open private weightAmp_of_bound from QG.Scalar.Integration.Calibration.WeightedAnnihilationParseval

set_option autoImplicit false

private theorem weightedPriorBasis_valid (q : Prior) {w : Space3 → ℝ} (hw : Measurable w)
    {M : ℝ} (hB : ∀ k, w k ≤ M) (i : ℕ) :
    let f := weightAmp (fun k => Real.sqrt (w k)) (q.e i)
    Amplitude f ∧ Amplitude (weightAmp (labelWeight 1) f) := by
  intro f
  have hf : Amplitude f :=
    weightAmp_of_bound (q.modes.2 i).1 (by fun_prop) (Real.sqrt_nonneg M) fun k => by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (hB k)
  refine ⟨hf, ?_⟩
  obtain ⟨a, b, ha, hab, hsupp⟩ := (q.modes.2 i).2.2
  let J : Set Space3 := (fun k => ‖k‖) ⁻¹' Set.Icc a b
  have hJ : MeasurableSet J := measurable_norm measurableSet_Icc
  let W := J.indicator (labelWeight 1)
  let K := (1+b) * (1+a^(-3/4 : ℝ))
  have hK : 0 ≤ K := mul_nonneg (by linarith) (by positivity)
  have hEq : weightAmp (labelWeight 1) f = weightAmp W f := by
    funext k j
    by_cases hk : k ∈ J
    · simp [W, weightAmp, hk]
    · have hzero := hsupp k hk
      simp [W, weightAmp, f, hzero, hk]
  rw [hEq]
  apply weightAmp_of_bound hf ((LabelBounds.measurable_labelWeight 1).indicator hJ) hK
  intro k
  by_cases hk : k ∈ J
  · have hk' : a ≤ ‖k‖ ∧ ‖k‖ ≤ b := hk
    rw [Set.indicator_of_mem hk, abs_of_nonneg (by simp [labelWeight]; positivity)]
    simp only [K, labelWeight, pow_one]
    have hi := Real.rpow_le_rpow_of_nonpos ha hk'.1 (by norm_num : (-3/4 : ℝ) ≤ 0)
    exact mul_le_mul (add_le_add le_rfl hk'.2) (add_le_add le_rfl hi)
      (by positivity) (by linarith)
  · rw [Set.indicator_of_notMem hk, abs_zero]
    exact hK

set_option maxHeartbeats 2300000 in
/-- For each bounded one-particle weight dominated by free energy, the
state-weighted shell occupation is the signed trace on the original rays. -/
theorem carrierGaussian_weightedOccupation_eq_rayTrace {H : Hilbert} (S : Sectors H)
    {ħ C M : ℝ} (hħ : 0 < ħ) {p : Prior} {n : ℕ} {T : Tangent} (D : Difference p n T)
    (κ : Density (fockCarrier (S.fock ħ) (carrier D)))
    (hκ : ∀ f, Amplitude f → ampLp f ∈ carrier D →
      κ.read (carrierWeyl (S.fock ħ) (carrier D) f) = Complex.exp (-(gaussian p n T f / 2 : ℝ) : ℂ))
    {w : Space3 → ℝ} (hw : Measurable w) (hC : 0 ≤ C)
    (hWeight : ∀ k, 0 ≤ w k ∧ w k ≤ C * (ħ * ‖k‖)) (hBdd : ∀ k, w k ≤ M) :
    weightedOccupation (S.fock ħ) ⟨fun j => (κ.vec j : H.E), κ.trace_one⟩ w =
      ENNReal.ofReal (∑ i, D.weight i * ∫ k, w k * ScalarModel.sq (D.dir i) k) := by
  let f (i : ℕ) := weightAmp (fun k => Real.sqrt (w k)) (p.e i)
  let ρ : State H := ⟨fun j => (κ.vec j : H.E), κ.trace_one⟩
  have hMode := weightedPriorBasis_valid p hw hBdd
  have hMode' (i : ℕ) : Amplitude (Complex.I • f i) := amplitude_smul _ (hMode i).1
  choose X hX using fun i => stone_exists _
    (ordinary_line S (hMode i).1) (ordinary_continuous S (hMode i).1)
  choose Y hY using fun i => stone_exists _
    (ordinary_line S (hMode' i)) (ordinary_continuous S (hMode' i))
  obtain ⟨A, B, W, hA, hB, hW, hRows⟩ :=
    ordinary_weighted_annihilation_rows hħ S p hw hC hWeight hBdd X Y hMode hX hY
  let E := (S.fock ħ).energy
  let G := graphInverse E 1
  obtain ⟨z, hz, _⟩ := installedCarrier_power_columns (S.fock ħ) hħ.le D κ hκ
    (L := 1) zero_lt_one 1 zero_le_one
  have hG (j : ℕ) : ρ.vec j = G (z j) := by
    have hj := hz j
    change Graph (E.power 1) (S.scaling 1 (ρ.vec j)) (z j) at hj
    rw [S.scaling_one] at hj
    apply (graphInverse_iff (S.energyScale hħ).nonnegative 1 _ _).mp
    simpa only [Nat.cast_one] using hj
  let d (i j : ℕ) := ‖(1/2 : ℂ) • (B i (z j) - Complex.I • A i (z j))‖ ^ 2
  let s (i : ℕ) := (gaussian p n T (f i) + gaussian p n T (Complex.I • f i) - 2 * normAmp (f i) ^ 2) / 4
  have hTest (i : ℕ) : HasSum (d i) (s i) :=
    carrierGaussian_annihilationGraphMoment S ħ D κ hκ (hMode i).1 (hX i) (hY i)
      (fun j => A i (z j)) (fun j => B i (z j))
      (fun j => by change Graph (X i).operator (ρ.vec j) _; rw [hG j]; exact hA i (z j))
      (fun j => by change Graph (Y i).operator (ρ.vec j) _; rw [hG j]; exact hB i (z j))
  have hDir (i : Fin D.size) : Amplitude (weightAmp (fun k => Real.sqrt (w k)) (D.dir i)) := by
    apply weightAmp_of_bound (D.regular i).1 (by fun_prop) (Real.sqrt_nonneg M)
    intro k
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hBdd k)
  have hTrace := gaussian_quadratureTrace_hasSum D p (fun k => (hWeight k).1)
    (fun i => (hMode i).1) hDir
  have hs (i : ℕ) : 0 ≤ s i := by
    rw [← (hTest i).tsum_eq]
    exact tsum_nonneg fun _ => sq_nonneg _
  have hCol (j : ℕ) : HasSum (fun i => d i j) (⟪ρ.vec j,W (z j)⟫_ℂ).re := by
    rw [hG j]
    exact hRows (z j)
  have hMoment (j : ℕ) :
      (∫⁻ e, ENNReal.ofReal e ∂((weightedCountShell hw).spectral S).law (ρ.vec j)) =
        ENNReal.ofReal (⟪ρ.vec j,W (z j)⟫_ℂ).re := by
    have hWj : Graph (Spectrum.operator ((weightedCountShell hw).spectral S)) (ρ.vec j) (W (z j)) :=
      by rw [hG j]; exact hW (z j)
    rw [operatorPair hWj, ofReal_integral_eq_lintegral_ofReal (firstMoment hWj)
      (weightedCount_ae_nonnegative S hw (fun k => (hWeight k).1) (ρ.vec j))]
  change weightedOccupation (S.fock ħ) ρ w = _
  rw [weightedOccupation_eq_shellMoment S ħ ρ hw, stateLaw, lintegral_sum_measure]
  calc
    _ = ∑' j, ∑' i, ENNReal.ofReal (d i j) := by
      apply tsum_congr
      intro j
      rw [hMoment j, ← (hCol j).tsum_eq,
        ENNReal.ofReal_tsum_of_nonneg (fun i => show 0 ≤ d i j from sq_nonneg _) (hCol j).summable]
    _ = ∑' i, ∑' j, ENNReal.ofReal (d i j) := ENNReal.tsum_comm
    _ = ∑' i, ENNReal.ofReal (s i) := by
      apply tsum_congr
      intro i
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => show 0 ≤ d i j from sq_nonneg _) (hTest i).summable,
        (hTest i).tsum_eq]
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hs hTrace.summable, hTrace.tsum_eq]

end QG.Scalar.Integration
