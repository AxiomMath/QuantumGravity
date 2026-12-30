import QG.Scalar.Geometry.CalibrationNative.NativeFractionSurvivorJets

/-! Matrix-element and spatial-integral estimates for the surviving sharp cap. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Geometry.NativeFractionSurvivorJets

open ScalarModel BH Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open NativeCountPair NativeFractionPairOperator NativeStageLeakage NativeCoherentPlane
open NativeCountJets
open private jetPrice_sum_le from QG.Scalar.Geometry.CalibrationNative.NativeFractionCutoffJets

set_option maxHeartbeats 1500000

variable {H : Hilbert} {hbar : ℝ}

private theorem unitary_opNorm_le (U : Unitary H H) :
    ‖U.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  change ‖U v‖ ≤ 1 * ‖v‖
  rw [U.norm_map, one_mul]

private def translatedMiddle (M : Op H) (U : Unitary H H) : Op H :=
  U.symm.toContinuousLinearEquiv.toContinuousLinearMap * M *
    U.toContinuousLinearEquiv.toContinuousLinearMap

private theorem translatedMiddle_norm (M : Op H) (U : Unitary H H) :
    ‖translatedMiddle M U‖ ≤ ‖M‖ := by
  unfold translatedMiddle
  refine (norm_mul_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) (unitary_opNorm_le U)).trans ?_
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (unitary_opNorm_le U.symm))

private theorem translatedMiddle_ev (M : Op H) (U : Unitary H H) (v : H.E) :
    ev v (translatedMiddle M U) = ev (U v) M := by
  change ⟪v, U.symm (M (U v))⟫_ℂ = ⟪U v, M (U v)⟫_ℂ
  rw [← U.inner_map_map, U.apply_symm_apply]

/-- Real matrix-element error caused only by the surviving sharp cap. -/
def survivorError (F : Fock H hbar) (cap : ℝ) (M : Op H) (u : H.E) (a : Space3) : ℝ :=
  let P := F.number.P (Iic (cap - 2))
  let U := spatialTranslation (NativeAntiWickOperator.sectors F) hbar a
  (ev (P (U u)) M).re - (ev (U u) M).re

private theorem survivorError_eq (F : Fock H hbar) (cap : ℝ) (M : Op H) (u : H.E) (a : Space3) :
    let P := F.number.P (Iic (cap - 2))
    let U := spatialTranslation (NativeAntiWickOperator.sectors F) hbar a
    survivorError F cap M u a =
      (ev u (P * translatedMiddle M U * P)).re - (ev u (translatedMiddle M U)).re := by
  let P := F.number.P (Iic (cap - 2))
  let U := spatialTranslation (NativeAntiWickOperator.sectors F) hbar a
  have hP : P.adjoint = P := (F.number.symm _ measurableSet_Iic).adjoint_eq
  have hComm : U (P u) = P (U u) := by
    simpa only [P, U, physical_countCap F] using
      spatialTranslation_countCap (NativeAntiWickOperator.sectors F) hbar a (cap - 2) u
  change (ev (P (U u)) M).re - (ev (U u) M).re =
      (ev u (P * translatedMiddle M U * P)).re - (ev u (translatedMiddle M U)).re
  rw [translatedMiddle_ev, ← hComm, ← translatedMiddle_ev]
  congr 2
  unfold ev
  simp only [mul_apply_eq_comp]
  rw [← ContinuousLinearMap.adjoint_inner_right P, hP]

/-- Each derivative of the translated coherent pairing has a bound
independent of the translation site. -/
theorem survivorError_native_jet {c : Constants} (x : Realized c) (b : Plateau)
    {R η cap : ℝ} {j n : ℕ} (ha : active R j) (hη : 0 < η)
    {y : Amp} {v : Fin n → Amp} (hy : Amplitude (toAmp units y)) (hv : ∀ i, Annular (v i))
    (hMean : rawMean x.F.number (nativeVector (x := x) j (native R j y)) ≤
      (r j)^2 * (b.edge j - η))
    (hMargin : b.edge j ≤ r j * η^2) (he : b.edge j ≤ r j)
    (hHeadroom : 2 * b.edge j * (r j)^2 ≤ cap - 2) (k : ℕ)
    (M : Op x.H) (a : Space3) :
    let u := fun p : Fin n → ℝ =>
      nativeVector (x := x) j (native R j (y + ∑ i, p i • toEnergy units (v i)))
    let A := fun i => jetPrice i (r j) (dirPrice v)
    ‖iteratedFDeriv ℝ k (fun p => survivorError x.F cap M (u p) a) 0‖ ≤
      2 * ‖M‖ * (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (A i * A (k - i))) *
        Real.exp (-(R / 128)) := by
  let u := fun p : Fin n → ℝ =>
    nativeVector (x := x) j (native R j (y + ∑ i, p i • toEnergy units (v i)))
  let A := fun i => jetPrice i (r j) (dirPrice v)
  let P := x.F.number.P (Iic (cap - 2))
  let V := translatedMiddle M (spatialTranslation (NativeAntiWickOperator.sectors x.F) c.hbar a)
  let e := Real.exp (-(R / 128))
  have hP : P.adjoint = P := (x.F.number.symm _ measurableSet_Iic).adjoint_eq
  have hpNorm : ‖P‖ ≤ 1 := by
    simpa only [P, physical_countCap x.F] using countCap_norm (NativeAntiWickOperator.sectors x.F) c.hbar (cap - 2)
  have hJets (i : ℕ) := surviving_native_jets x b ha hη hy hv hMean hMargin he hHeadroom i
  have hA : ∀ i ≤ k, ‖iteratedFDeriv ℝ i u 0‖ ≤ A i := fun i _ => (hJets i).2.1
  have hQ : ∀ i ≤ k, ‖iteratedFDeriv ℝ i (fun p => P (u p) - u p) 0‖ ≤ A i * e :=
    fun i _ => (hJets i).2.2
  have hEq : (fun p => survivorError x.F cap M (u p) a) =
      fun p => (ev (u p) (P * V * P)).re - (ev (u p) V).re :=
    funext fun p => survivorError_eq x.F cap M (u p) a
  change ‖iteratedFDeriv ℝ k (fun p => survivorError x.F cap M (u p) a) 0‖ ≤ _
  rw [hEq]
  refine (real_sandwich_iteratedFDeriv_le rfl hP hpNorm (hJets k).1 0 hA hQ).trans ?_
  have hSum (i : ℕ) : (k.choose i : ℝ) * (A i * (A (k - i) * e) + A i * e * A (k - i)) =
      (k.choose i : ℝ) * (A i * A (k - i)) * (2 * e) := by ring
  simp_rw [hSum, ← Finset.sum_mul]
  calc
    _ ≤ ‖M‖ * ((∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (A i * A (k - i))) *
        (2 * e)) := by
      apply mul_le_mul_of_nonneg_right (translatedMiddle_norm M _)
      refine mul_nonneg (Finset.sum_nonneg fun i hi => ?_)
        (mul_nonneg (by norm_num) (Real.exp_nonneg _))
      have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact mul_nonneg (by positivity)
        (mul_nonneg ((norm_nonneg _).trans (hA i hi'))
          ((norm_nonneg _).trans (hA (k - i) (Nat.sub_le _ _))))
    _ = _ := by
      change _ = 2 * ‖M‖ * (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (A i * A (k - i))) * e
      ring

/-- The additional sharp count cap costs less than every inverse power on
the original native planes, uniformly in the translation point and stage. -/
theorem survivorError_native_jet_rapid {c : Constants} (x : Realized c) (b : Plateau)
    {n : ℕ} (v : Fin n → Amp) (hv : ∀ i, Annular (v i))
    (centres : ℝ → Set Amp) (M : ℕ → Op x.H)
    {C : ℝ} (hC : 0 ≤ C) (s : ℝ)
    (hPrice : ∀ᶠ R : ℝ in atTop, ∀ j, active R j → ‖M j‖ ≤ C * R ^ s)
    (hCentres : ∀ᶠ R : ℝ in atTop, ∀ y ∈ centres R, ∀ j, active R j →
      Amplitude (toAmp units y) ∧ ∃ η > (0 : ℝ),
        rawMean x.F.number (nativeVector (x := x) j (native R j y)) ≤
          (r j)^2 * (b.edge j - η) ∧ b.edge j ≤ r j * η^2)
    (k : ℕ) (p : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ y ∈ centres R, ∀ j, active R j → ∀ a : Space3,
      let u := fun t : Fin n → ℝ =>
        nativeVector (x := x) j (native R j (y + ∑ i, t i • toEnergy units (v i)))
      ‖iteratedFDeriv ℝ k (fun t => survivorError x.F ((r j)^3) (M j) (u t) a) 0‖ ≤
        R ^ (-p) := by
  let D := dirPrice v
  let C' := 2 * C * (2 : ℝ)^k * Real.exp 1
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hC' : 0 ≤ C' := by dsimp only [C']; positivity
  filter_upwards [hPrice, hCentres, active_edge_eventually b, native_sharp_headroom_eventually b,
    jetPrice_exp_rapid hD hC' k s p] with R hP hY hE hHeadroom hRapid y hy j ha a
  obtain ⟨hAmp, η, hη, hMean, hMargin⟩ := hY y hy j ha
  have hr : 0 ≤ r j := by unfold r; positivity
  have hS := jetPrice_sum_le k hr hD
  refine (survivorError_native_jet x b ha hη hAmp hv hMean hMargin (hE j ha)
    (hHeadroom j ha) k (M j) a).trans ?_
  calc
    _ ≤ 2 * (C * R ^ s) * ((2 : ℝ)^k * (Real.exp 1 * jetPrice k (r j) D)) *
        Real.exp (-(R / 128)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hP j ha) (by norm_num)) hS
        (Finset.sum_nonneg fun i _ => by unfold jetPrice; positivity)
        (mul_nonneg (by norm_num) ((norm_nonneg _).trans (hP j ha)))
    _ = C' * R ^ s * jetPrice k (r j) D * Real.exp (-(R / 128)) := by dsimp only [C']; ring
    _ ≤ _ := hRapid j ha

end QG.Scalar.Geometry.NativeFractionSurvivorJets
