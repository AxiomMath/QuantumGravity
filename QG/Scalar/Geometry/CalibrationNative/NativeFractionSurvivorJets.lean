import QG.Scalar.Geometry.CalibrationNative.NativeFractionPairOperator
import QG.Scalar.Geometry.CalibrationNative.NativeFractionCutoffJets
import QG.Scalar.Geometry.CalibrationNative.NativeTranslatedIntegralJets

/-! The surviving two-leg cap inherits the native vector taper's rapid error. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Geometry.NativeFractionSurvivorJets

open ScalarModel BH Boson Recognition QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.Scalar.Fields NativeCountPair NativeFractionPairOperator NativeStageLeakage
open NativeCoherentPlane
open private boundedAdd from QG.Spectral.Continuous

set_option maxHeartbeats 1800000

variable {H : Hilbert} {hbar : ℝ}

private theorem numberComplement (F : Fock H hbar) (cap : ℝ) :
    1 - F.number.P (Iic cap) = F.number.P (Ioi cap) := by
  have hind : ind (Iic cap) + ind (Ioi cap) = (1 : ℝ → ℂ) := by
    funext x
    by_cases hx : x ≤ cap
    · simp [ind, hx, not_lt_of_ge hx]
    · simp [ind, hx, lt_of_not_ge hx]
  have hsum : F.number.P (Iic cap) + F.number.P (Ioi cap) = 1 := by
    apply ContinuousLinearMap.ext
    intro v
    rw [← boundedInd _ measurableSet_Iic, ← boundedInd _ measurableSet_Ioi, add_apply,
      ← boundedAdd _ (indBB measurableSet_Iic) (indBB measurableSet_Ioi), hind]
    exact boundedOne F.number v
  exact sub_eq_of_eq_add (by simpa only [add_comm] using hsum.symm)

private theorem numberComplement_norm (F : Fock H hbar) (cap : ℝ) :
    ‖1 - F.number.P (Iic cap)‖ ≤ 1 := by
  rw [numberComplement, ← boundedInd _ measurableSet_Ioi]
  exact boundedNorm F.number (indBB measurableSet_Ioi) zero_le_one
    (fun x => by by_cases hx : x ∈ Ioi cap <;> simp [ind, hx])

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A sharper projection above the plateau's support has derivative
leakage bounded by the same smooth-window leakage at every fixed order. -/
theorem sharp_leakage_le (F : Fock H hbar) (b : Plateau) (j : ℕ)
    {scale survivor : ℝ} (hs : 0 < scale) (hHeadroom : 2 * b.edge j * scale ≤ survivor)
    {u : E → H.E} {k : ℕ} (hu : ContDiff ℝ k u) (p : E) :
    let P := F.number.P (Iic survivor)
    let T := b.window F.number j scale
    ‖iteratedFDeriv ℝ k (fun q => P (u q) - u q) p‖ ≤
      ‖iteratedFDeriv ℝ k (fun q => T (u q) - u q) p‖ := by
  let P := F.number.P (Iic survivor)
  let T := b.window F.number j scale
  have hPT (v : H.E) : P (T v) = T v := by
    dsimp only [P, T]
    rw [← boundedInd _ measurableSet_Iic, Plateau.window,
      boundedMul _ (indBB measurableSet_Iic) (plateauWindow_borel b j scale)]
    congr 2
    funext x
    by_cases hx : x ≤ survivor
    · simp [ind, hx]
    · have ht : b.taper j (x / scale) = 1 :=
        (b.smooth j).2.2.2.2.2 _ ((le_div_iff₀ hs).2 (hHeadroom.trans (lt_of_not_ge hx).le))
      simp [ht]
  let Q := (1 - P).restrictScalars ℝ
  have hEq : (fun q => P (u q) - u q) = Q ∘ (fun q => T (u q) - u q) := by
    funext q
    change P (u q) - u q = (1 - P) (T (u q) - u q)
    rw [map_sub, sub_apply, sub_apply, hPT]
    simp only [one_apply_eq_self, sub_self, zero_sub, neg_sub]
  have hDiff : ContDiff ℝ k (fun q => T (u q) - u q) :=
    ((T.restrictScalars ℝ).contDiff.comp hu).sub hu
  have hQ : ‖Q‖ ≤ 1 := by
    simpa only [Q, P, ContinuousLinearMap.norm_restrictScalars] using
      numberComplement_norm F survivor
  change ‖iteratedFDeriv ℝ k (fun q => P (u q) - u q) p‖ ≤ _
  rw [hEq]
  exact (Q.norm_iteratedFDeriv_comp_left hDiff.contDiffAt le_rfl).trans
    (mul_le_of_le_one_left (norm_nonneg _) hQ)

/-- The coherent columns in the surviving carrier get the same
exponential leakage bound when the incoming sharp cap leaves room for
both removals above the original smooth plateau. -/
theorem surviving_native_jets {c : Constants} (x : Realized c) (b : Plateau)
    {R η cap : ℝ} {j n : ℕ} (ha : active R j) (hη : 0 < η)
    {y : Amp} {v : Fin n → Amp} (hy : Amplitude (toAmp units y)) (hv : ∀ i, Annular (v i))
    (hMean : rawMean x.F.number (nativeVector (x := x) j (native R j y)) ≤
      (r j)^2 * (b.edge j - η))
    (hMargin : b.edge j ≤ r j * η^2) (he : b.edge j ≤ r j)
    (hHeadroom : 2 * b.edge j * (r j)^2 ≤ cap - 2) (k : ℕ) :
    let u := fun p : Fin n → ℝ =>
      nativeVector (x := x) j (native R j (y + ∑ i, p i • toEnergy units (v i)))
    let P := x.F.number.P (Iic (cap - 2))
    ContDiff ℝ k u ∧
    ‖iteratedFDeriv ℝ k u 0‖ ≤ jetPrice k (r j) (dirPrice v) ∧
    ‖iteratedFDeriv ℝ k (fun p => P (u p) - u p) 0‖ ≤
      jetPrice k (r j) (dirPrice v) * Real.exp (-(R / 128)) := by
  let u := fun p : Fin n → ℝ =>
    nativeVector (x := x) j (native R j (y + ∑ i, p i • toEnergy units (v i)))
  obtain ⟨hu, hU, hT⟩ := native_stage_jets x b ha hη hy hv hMean hMargin he k
  have hr : 0 < (r j)^2 := by unfold r; positivity
  have hsharp := sharp_leakage_le x.F b j hr hHeadroom (u := u) (k := k) hu 0
  exact ⟨hu, hU, hsharp.trans hT⟩

/-- The original dyadic sharp threshold eventually clears the entire smooth
plateau even after two particles have been removed. -/
theorem native_sharp_headroom_eventually (b : Plateau) :
    ∀ᶠ R : ℝ in atTop, ∀ j, active R j → 2 * b.edge j * (r j)^2 ≤ (r j)^3 - 2 := by
  have hStage : ∀ᶠ j in atTop, b.edge j ≤ Real.sqrt (r j) := by
    filter_upwards [b.slow (1 / 2) (by norm_num)] with j hj
    exact (le_abs_self _).trans (by simpa only [zero_add, Real.sqrt_eq_rpow] using hj)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hStage
  filter_upwards [eventually_ge_atTop (4 * r (max N 4))] with R hR j ha
  have hj : max N 4 ≤ j := by
    by_contra! h
    have hLess : r j < r (max N 4) := by
      unfold r
      exact pow_lt_pow_right₀ (by norm_num) h
    linarith [ha.1]
  have hr : 16 ≤ r j := by
    change (16 : ℝ) ≤ (2 : ℝ) ^ j
    calc
      _ = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) ((le_max_right N 4).trans hj)
  have hRoot : Real.sqrt (r j) ≤ r j / 4 := by
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    nlinarith [mul_nonneg (show 0 ≤ r j by linarith) (show 0 ≤ r j - 16 by linarith)]
  have hb : b.edge j ≤ r j / 4 := (hN j ((le_max_left N 4).trans hj)).trans hRoot
  have hCube : 4 ≤ (r j)^3 := by
    calc
      _ ≤ (16 : ℝ)^3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hr 3
  calc
    _ ≤ 2 * (r j / 4) * (r j)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) (sq_nonneg _)
    _ ≤ _ := by nlinarith

end QG.Scalar.Geometry.NativeFractionSurvivorJets
