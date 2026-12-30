import QG.Scalar.Geometry.CalibrationNative.NativeFractionDiagonalDifference

/-! Keeping the original outer probe in the integrated sharp-cap comparison. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology InnerProductSpace

namespace QG.Scalar.Geometry.NativeFractionSurvivorJets

open ScalarModel BH Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.Scalar.Fields NativeTranslatedPairFit
open NativeCountPair NativeFractionPairOperator NativeStageLeakage NativeCoherentPlane
open NativeProbeRegularity NativeCountJets NativePlaneLocality NativeFractionExactDiagonal
open private translatedMiddle translatedMiddle_norm survivorError_eq from QG.Scalar.Geometry.CalibrationNative.NativeFractionSurvivorPairing
open private numberComplement_norm from QG.Scalar.Geometry.CalibrationNative.NativeFractionSurvivorJets

set_option maxHeartbeats 1500000

variable {H : Hilbert} {hbar : ℝ}

/-- Local domination needed for differentiation, without using the small
on-centre error as a whole-ball price. -/
theorem survivorError_local_jet_price (F : Fock H hbar) (M : Op H) (cap : ℝ)
    {n k : ℕ} {u : (Fin n → ℝ) → H.E} (hu : ContDiff ℝ k u) :
    ∃ D : ℕ → ℝ, ∀ i ≤ k, ∀ p ∈ ball (0 : Fin n → ℝ) 1, ∀ a : Space3,
      ‖iteratedFDeriv ℝ i (fun q => survivorError F cap M (u q) a) p‖ ≤ D i := by
  let P := F.number.P (Iic (cap - 2))
  let Q := (1 - P).restrictScalars ℝ
  have hQ : ‖Q‖ ≤ 1 := by
    simpa only [Q, P, ContinuousLinearMap.norm_restrictScalars] using numberComplement_norm F (cap - 2)
  have hP : P.adjoint = P := (F.number.symm _ measurableSet_Iic).adjoint_eq
  have hPnorm : ‖P‖ ≤ 1 := by
    simpa only [P, physical_countCap F] using countCap_norm (NativeAntiWickOperator.sectors F) hbar (cap - 2)
  have hA (i : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ closedBall (0 : Fin n → ℝ) 1,
      i ≤ k → ‖iteratedFDeriv ℝ i u p‖ ≤ B := by
    by_cases hi : i ≤ k
    · have hCont : Continuous fun p => ‖iteratedFDeriv ℝ i u p‖ :=
        (hu.continuous_iteratedFDeriv (by exact_mod_cast hi)).norm
      obtain ⟨B, hB⟩ := ((isCompact_closedBall _ _).image hCont).bddAbove
      exact ⟨max 0 B, le_max_left _ _, fun p hp _ => (hB ⟨p, hp, rfl⟩).trans (le_max_right _ _)⟩
    · exact ⟨0, le_rfl, fun _ _ h => (hi h).elim⟩
  choose B hB hPrice using hA
  refine ⟨fun i => ‖M‖ * (∑ l ∈ Finset.range (i + 1),
    (i.choose l : ℝ) * (B l * B (i-l) + B l * B (i-l))), ?_⟩
  intro i hi p hp a
  let V := translatedMiddle M (spatialTranslation (NativeAntiWickOperator.sectors F) hbar a)
  have hLoss : (fun q => P (u q) - u q) = -(Q ∘ u) := by
    funext q
    change P (u q) - u q = -((1 - P) (u q))
    rw [sub_apply, one_apply_eq_self, neg_sub]
  have hLeak (l : ℕ) (hl : l ≤ i) : ‖iteratedFDeriv ℝ l (fun q => P (u q) - u q) p‖ ≤ B l := by
    rw [hLoss, iteratedFDeriv_neg_apply, norm_neg]
    exact (Q.norm_iteratedFDeriv_comp_left hu.contDiffAt (by exact_mod_cast hl.trans hi)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hQ).trans (hPrice l p (ball_subset_closedBall hp) (hl.trans hi)))
  have hEq : (fun q => survivorError F cap M (u q) a) =
      fun q => (ev (u q) (P * V * P)).re - (ev (u q) V).re :=
    funext fun q => survivorError_eq F cap M (u q) a
  rw [hEq]
  refine (real_sandwich_iteratedFDeriv_le rfl hP hPnorm (hu.of_le (by exact_mod_cast hi)) p
    (fun l hl => hPrice l p (ball_subset_closedBall hp) (hl.trans hi)) hLeak).trans ?_
  exact mul_le_mul_of_nonneg_right (translatedMiddle_norm M _) (Finset.sum_nonneg fun l _ =>
    mul_nonneg (by positivity) (add_nonneg (mul_nonneg (hB _) (hB _)) (mul_nonneg (hB _) (hB _))))

private theorem survivorError_value_continuous (F : Fock H hbar) (M : Op H) (cap : ℝ)
    (u : H.E) : Continuous (survivorError F cap M u) := by
  let P := F.number.P (Iic (cap - 2))
  let U := spatialTranslation (NativeAntiWickOperator.sectors F) hbar
  have hU : Continuous (fun a => U a u) := spatialTranslation_cont _ _ _
  have hEv {f : Space3 → H.E} (hf : Continuous f) : Continuous (fun a => (ev (f a) M).re) :=
    Complex.continuous_re.comp (hf.inner (M.continuous.comp hf))
  exact (hEv (P.continuous.comp hU)).sub (hEv hU)

private theorem survivorError_parameter_contDiff (F : Fock H hbar) (M : Op H) (cap : ℝ)
    {n k : ℕ} {u : (Fin n → ℝ) → H.E} (hu : ContDiff ℝ k u) (a : Space3) :
    ContDiff ℝ k (fun p => survivorError F cap M (u p) a) := by
  let P := (F.number.P (Iic (cap - 2))).restrictScalars ℝ
  let T := spatialTranslation (NativeAntiWickOperator.sectors F) hbar a
  let U := T.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have hU : ContDiff ℝ k (fun p => U (u p)) := U.contDiff.comp hu
  have hEv {f : (Fin n → ℝ) → H.E} (hf : ContDiff ℝ k f) :
      ContDiff ℝ k (fun p => (ev (f p) M).re) :=
    Complex.reCLM.contDiff.comp (hf.inner ℂ ((M.restrictScalars ℝ).contDiff.comp hf))
  exact (hEv (P.contDiff.comp hU)).sub (hEv hU)

/-- The exact probe weight at the prescribed R/r_j affine amplitude plane
keeps the sharp-cap exponential after integration over all of space. -/
theorem weighted_native_survivor_jet {c : Constants} (x : Realized c) (b : Plateau)
    {s : Schedule} {R η cap : ℝ} {j n : ℕ} (S : Stage s j) (ha : active R j) (hη : 0 < η)
    {y : Amp} {v : Fin n → Amp} (hy : Amplitude (toAmp units y)) (hv : ∀ i, Annular (v i))
    (hMean : rawMean x.F.number (nativeVector (x := x) j (native R j y)) ≤
      (r j)^2 * (b.edge j - η)) (hMargin : b.edge j ≤ r j * η^2) (he : b.edge j ≤ r j)
    (hHeadroom : 2 * b.edge j * (r j)^2 ≤ cap - 2) (k : ℕ) (M : Op x.H) :
    let z := fun p : Fin n → ℝ => native R j (y + ∑ i, p i • toEnergy units (v i))
    let u := fun p => nativeVector (x := x) j (z p)
    let A := fun i => jetPrice i (r j) (dirPrice v)
    ∃ (W : Space3 → ℝ) (C : ℕ → ℝ), Integrable W ∧ (∀ y, 0 ≤ W y) ∧ (∀ i, 0 ≤ C i) ∧
      ‖iteratedFDeriv ℝ k (fun p => ∫ a : Space3,
        probePower S.probe (DS.translate a (z p)) ^ 2 *
          survivorError x.F cap M (u p) (length c (r j) • a)) 0‖ ≤
        ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ((C i * ∫ a, W a) *
          (2 * ‖M‖ * (∑ l ∈ Finset.range ((k-i) + 1), ((k-i).choose l : ℝ) *
            (A l * A (k-i-l))) * Real.exp (-(R / 128)))) := by
  let z := fun p : Fin n → ℝ => native R j (y + ∑ i, p i • toEnergy units (v i))
  let u := fun p => nativeVector (x := x) j (z p)
  let d (i : Fin n) := native R j (toEnergy units (v i))
  let w := native R j y
  let L := length c (r j)
  let A := fun i => jetPrice i (r j) (dirPrice v)
  have hr : 0 < r j := by unfold r; positivity
  have hR : 0 < R := by linarith [ha.2]
  have hw : Amplitude w := amplitude_native hR j hy
  have hd (i : Fin n) : Amplitude (d i) := amplitude_native_direction hR j (hv i).1
  have hPlane : z = fun p => w + ∑ i, p i • d i :=
    funext (nativePlane_eq_affine R j y v)
  obtain ⟨W, hWi, hW, hC⟩ := affine_probePower_sq_jet_price S hw hd
  choose C hC₀ hPrice using hC
  have hu : ContDiff ℝ k u := (native_stage_jets x b ha hη hy hv hMean hMargin he k).1
  obtain ⟨D, hD⟩ := survivorError_local_jet_price x.F M cap hu
  let Wt (p : (Fin n → ℝ) × Space3) := probePower S.probe (DS.translate p.2 (z p.1)) ^ 2
  let E (p : (Fin n → ℝ) × Space3) := survivorError x.F cap M (u p.1) (L • p.2)
  let D₀ (m : ℕ) := 2 * ‖M‖ * (∑ l ∈ Finset.range (m + 1), (m.choose l : ℝ) *
    (A l * A (m-l))) * Real.exp (-(R / 128))
  have hWt : ContDiff ℝ k Wt := by
    simpa only [Wt, hPlane, NativeStageDifferentiation.outerPower] using (affine_outerPower_contDiff S hw hd k).pow 2
  have hWtPrice (i : ℕ) (_ : i ≤ k) (p : Fin n → ℝ) (hp : p ∈ ball (0 : Fin n → ℝ) 1) (a : Space3) :
      ‖iteratedFDeriv ℝ i (fun q => Wt (q,a)) p‖ ≤ C i * W a := by
    simpa only [Wt, hPlane, NativeStageDifferentiation.outerPower] using hPrice i p (ball_subset_closedBall hp) a
  have hCentre (i : ℕ) (_ : i ≤ k) (a : Space3) :
      ‖iteratedFDeriv ℝ i (fun q => E (q, a)) 0‖ ≤ D₀ i :=
    survivorError_native_jet x b ha hη hy hv hMean hMargin he hHeadroom i M (L • a)
  have hParam (a : Space3) : ContDiff ℝ k (fun p => E (p, a)) :=
    survivorError_parameter_contDiff x.F M cap hu (L • a)
  have hMeas (p : Fin n → ℝ) : Measurable (fun a => E (p, a)) :=
    ((survivorError_value_continuous x.F M cap (u p)).comp (continuous_const_smul L)).measurable
  obtain hJ := normalized_weighted_jet_le (L := 1) one_pos k hWt hParam hMeas isOpen_ball
    (mem_ball_self zero_lt_one) (W := fun i a => C i * W a) (D := D) (D₀ := D₀)
    (fun i _ => hWi.const_mul (C i)) hWtPrice (fun i hi p hp a => hD i hi p hp (L • a)) hCentre
  refine ⟨W, C, hWi, hW, hC₀, ?_⟩
  simpa only [one_smul, one_pow, inv_one, one_mul, integral_const_mul, Wt, E, D₀] using hJ

theorem weighted_native_diagonal_difference_jet {c : Constants} (x : Realized c) (b : Plateau)
    {s : Schedule} {R η cap : ℝ} {j n : ℕ} (S : Stage s j) (ha : active R j) (hη : 0 < η)
    {y : Amp} {v : Fin n → Amp} (hy : Amplitude (toAmp units y)) (hv : ∀ i, Annular (v i))
    (hMean : rawMean x.F.number (nativeVector (x := x) j (native R j y)) ≤
      (r j)^2 * (b.edge j - η)) (hMargin : b.edge j ≤ r j * η^2) (he : b.edge j ≤ r j)
    (hHeadroom : 2 * b.edge j * (r j)^2 ≤ cap - 2) (k : ℕ) (M : Op x.H)
    {A : RegularCutPairAnalysis x.H (Fin S.count)}
    (hA : CountPairRealizes (NativeAntiWickOperator.sectors x.F) (x.F.number.P (Iic cap)) (r j)
      (fun i => dilate (length c (r j)) (S.probe i)) A) :
    let z := nativePlane R j y v
    let u := fun p => nativeVector (x := x) j (z p)
    let F := NativeAntiWickOperator.sectors x.F
    let L := length c (r j)
    let U := spatialTranslation F c.hbar
    let Z := (L ^ 3)⁻¹ • fractionPairOperator M U (spatialTranslation_cont F c.hbar) A
    let B := fun i => jetPrice i (r j) (dirPrice v)
    ∃ (W : Space3 → ℝ) (C : ℕ → ℝ), Integrable W ∧ (∀ y, 0 ≤ W y) ∧ (∀ i, 0 ≤ C i) ∧
      ‖iteratedFDeriv ℝ k (fun p => (ev (u p) Z).re -
        ∫ a : Space3, probePower S.probe (DS.translate a (z p)) ^ 2 *
          (ev (U (L • a) (u p)) M).re) 0‖ ≤
        ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ((C i * ∫ a, W a) *
          (2 * ‖M‖ * (∑ l ∈ Finset.range ((k-i) + 1), ((k-i).choose l : ℝ) *
            (B l * B (k-i-l))) * Real.exp (-(R / 128)))) := by
  obtain ⟨W, C, hWi, hW, hC, hJet⟩ :=
    weighted_native_survivor_jet x b S ha hη hy hv hMean hMargin he hHeadroom k M
  refine ⟨W, C, hWi, hW, hC, ?_⟩
  rw [((native_diagonal_difference_germ x S ha hy hv M hA).iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
  exact hJet

end QG.Scalar.Geometry.NativeFractionSurvivorJets
