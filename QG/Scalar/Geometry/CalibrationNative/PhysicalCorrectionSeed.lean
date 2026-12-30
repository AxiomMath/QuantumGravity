import QG.Scalar.Geometry.CalibrationNative.NativeCountPairInstalled
import QG.Scalar.Geometry.CalibrationNative.NativeTranslatedPairFit
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickPairSupport

/-! The bounded scalar and one-label correction on the installed spatial pair. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Geometry.PhysicalCorrectionSeed
open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral QG.Scalar.Fields
open NativeCountPair NativeTranslatedPairFit

variable {H : Hilbert}

private theorem sharp_absorbs_wide (E : Spectrum H) (wide : Plateau) (j : ℕ) (v : H.E) :
    wide.window E j 1 (E.P (Iic (2 * wide.edge j)) v) = wide.window E j 1 v := by
  let f (e : ℝ) : ℂ := (1 - wide.taper j (e / 1) : ℝ)
  have hf : IsBoundedBorel f := plateauWindow_borel wide j 1
  have hEq : f * ind (Iic (2 * wide.edge j)) = f := by
    funext e
    change f e * ind (Iic (2 * wide.edge j)) e = f e
    by_cases he : e ≤ 2 * wide.edge j
    · simp [ind, he]
    · have hZero : f e = 0 := by simp [f, (wide.smooth j).2.2.2.2.2 e (le_of_lt (lt_of_not_ge he))]
      simp [hZero]
  change E.bounded f (E.P (Iic (2 * wide.edge j)) v) = E.bounded f v
  rw [← boundedInd E measurableSet_Iic, boundedMul E hf (indBB measurableSet_Iic), hEq]

/-- The exact wide pair has surviving active energy at most twice the
wide plateau edge. This is an equality of the actual spatial fibres. -/
theorem wide_pair_spectator_cap (S : Sectors H) (c : Constants) (s : Schedule) (j : ℕ)
    (wide : Plateau) {ι : Type*} {probe : ι → Amp} {A : RegularCutPairAnalysis H ι}
    (hA : RegularCutPairRealizes S c s j wide probe A) (i k : ι) (v : H.E) :
    let E := (activeObservable c (s.band j) (r j)).spectral S
    ∀ᵐ y : Space3 ∂volume, E.P (Iic (2 * wide.edge j)) (A i k v y) = A i k v y := by
  intro E
  let D := activeObservable c (s.band j) (r j)
  let cap := 2 * wide.edge j
  let Q := E.P (Iic cap)
  have hAbsorb := sharp_absorbs_wide E wide j v
  filter_upwards [hA i k v] with y hy
  apply S.ext
  intro n
  have hSupport := regularCutPairSector_sharp_input_zero_above S c s j n wide
    (probe i) (probe k) cap v y
  have hEvent := D.spectral_event S (Iic cap) measurableSet_Iic n (A i k v y)
  filter_upwards [hy n, hSupport, hEvent] with q hWave hSupportq hEventq
  change S.wave n (Q (A i k v y)) q = S.wave n (A i k v y) q
  rw [show S.wave n (Q (A i k v y)) q = _ from hEventq]
  by_cases hq : D.value n q ≤ cap
  · simp [hq, mem_Iic]
  · have hAbove : cap < D.value n q := lt_of_not_ge hq
    have hZero := hSupportq hAbove
    change regularCutPairSector S c s j n wide (probe i) (probe k) (Q v) y q = 0 at hZero
    have hEq : S.wave n (A i k v y) q =
        regularCutPairSector S c s j n wide (probe i) (probe k) (Q v) y q := by
      funext p
      dsimp only [regularCutPairSector]
      rw [hAbsorb]
      exact hWave p
    simp [hq, mem_Iic, hEq, hZero]

private theorem spatialTranslation_active_cap (S : Sectors H) (hbar : ℝ) (c : Constants)
    (s : Schedule) (j : ℕ) (cap : ℝ) (y : Space3) (v : H.E) :
    let Q := ((activeObservable c (s.band j) (r j)).spectral S).P (Iic cap)
    Q (spatialTranslation S hbar y v) = spatialTranslation S hbar y (Q v) := by
  intro Q
  let D := activeObservable c (s.band j) (r j)
  apply S.ext
  intro n
  have ha := S.charge_bounded (hbar := hbar) (charBB hbar (0,y)) n (Q v)
  have hb := S.charge_bounded (hbar := hbar) (charBB hbar (0,y)) n v
  have hc := D.spectral_event S (Iic cap) measurableSet_Iic n v
  have hd := D.spectral_event S (Iic cap) measurableSet_Iic n (spatialTranslation S hbar y v)
  change ∀ᵐ q ∂volume, S.wave n (spatialTranslation S hbar y (Q v)) q = _ at ha
  change ∀ᵐ q ∂volume, S.wave n (spatialTranslation S hbar y v) q = _ at hb
  filter_upwards [ha, hb, hc, hd] with q ha hb hc hd
  rw [show S.wave n (Q (spatialTranslation S hbar y v)) q = _ from hd, ha, hb,
    show S.wave n (Q v) q = _ from hc]
  split_ifs <;> simp

/-- The forward physical translation retains the spectator active cap in
both pair factors. It can be inserted before the weighted removal. -/
theorem transported_wide_pair_spectator_cap (S : Sectors H) (hbar : ℝ) (c : Constants)
    (s : Schedule) (j : ℕ) (wide : Plateau) {ι : Type*} {probe : ι → Amp}
    {A : RegularCutPairAnalysis H ι} (hA : RegularCutPairRealizes S c s j wide probe A)
    (i k : ι) (v : H.E) :
    let Q := ((activeObservable c (s.band j) (r j)).spectral S).P (Iic (2 * wide.edge j))
    ∀ᵐ y : Space3 ∂volume, Q (spatialTranslation S hbar y (A i k v y)) =
      spatialTranslation S hbar y (A i k v y) := by
  intro Q
  filter_upwards [wide_pair_spectator_cap S c s j wide hA i k v] with y hy
  rw [spatialTranslation_active_cap S hbar c s j _ y, hy]

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The ordered scalar plus one-label middle. `B` is the capped removal
with `sqrt(activeWeight)` already included and `V` uses the dual label. -/
def correctionMiddle (M : Op H) (B V : H.E →L[ℂ] K) : Op H :=
  M + B.adjoint.comp V + V.adjoint.comp B

theorem correctionMiddle_entry (M : Op H) (B V : H.E →L[ℂ] K) (u v : H.E) :
    ⟪u, correctionMiddle M B V v⟫_ℂ =
      ⟪u, M v⟫_ℂ + ⟪B u, V v⟫_ℂ + ⟪V u, B v⟫_ℂ := by
  simp only [correctionMiddle, add_apply, ContinuousLinearMap.comp_apply,
    inner_add_right, ContinuousLinearMap.adjoint_inner_right]

theorem correctionMiddle_selfAdjoint (M : Op H) (hM : IsSelfAdjoint M) (B V : H.E →L[ℂ] K) :
    IsSelfAdjoint (correctionMiddle M B V) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  simp only [correctionMiddle, map_add, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, hM.adjoint_eq]
  abel

theorem correctionMiddle_norm_le (M : Op H) (B V : H.E →L[ℂ] K) :
    ‖correctionMiddle M B V‖ ≤ ‖M‖ + 2 * ‖B‖ * ‖V‖ := by
  unfold correctionMiddle
  calc
    _ ≤ (‖M‖ + ‖B.adjoint.comp V‖) + ‖V.adjoint.comp B‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (‖M‖ + ‖B.adjoint‖ * ‖V‖) + ‖V.adjoint‖ * ‖B‖ := by
      exact add_le_add (add_le_add le_rfl (B.adjoint.opNorm_comp_le V)) (V.adjoint.opNorm_comp_le B)
    _ = _ := by rw [ContinuousLinearMap.adjoint.norm_map, ContinuousLinearMap.adjoint.norm_map]; ring

variable {ι : Type*} [Fintype ι]

/-- The pre-narrow correction uses physical spatial Lebesgue measure and
one reciprocal-volume factor. -/
def correctionSeed (S : Sectors H) (hbar L : ℝ) (M : Op H) (B V : H.E →L[ℂ] K)
    (A : RegularCutPairAnalysis H ι) : Op H :=
  ((L^3)⁻¹ : ℝ) • fractionPairOperator (correctionMiddle M B V)
    (spatialTranslation S hbar) (spatialTranslation_cont S hbar) A

theorem correctionSeed_selfAdjoint (S : Sectors H) (hbar L : ℝ) (M : Op H)
    (hM : IsSelfAdjoint M) (B V : H.E →L[ℂ] K) (A : RegularCutPairAnalysis H ι) :
    IsSelfAdjoint (correctionSeed S hbar L M B V A) :=
  (IsSelfAdjoint.all _).smul (fractionPairOperator_selfAdjoint _
    (correctionMiddle_selfAdjoint M hM B V) _ _ A)

theorem correctionSeed_norm_le (S : Sectors H) (hbar L : ℝ) (M : Op H)
    (B V : H.E →L[ℂ] K) (A : RegularCutPairAnalysis H ι) :
    ‖correctionSeed S hbar L M B V A‖ ≤
      |(L^3)⁻¹| * ∑ i, ∑ k, (‖M‖ + 2 * ‖B‖ * ‖V‖) * ‖A i k‖^2 := by
  rw [correctionSeed, norm_smul, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (fractionPairOperator_norm_le _ _ _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (correctionMiddle_norm_le M B V) (sq_nonneg _)

/-- The literal double active-energy compression of the wide seed equals
installation on the narrow pair, with both order-sensitive free legs. -/
theorem correctionSeed_narrow_entry (S : Sectors H) (hbar L : ℝ) (M : Op H)
    (B V : H.E →L[ℂ] K) (A : RegularCutPairAnalysis H ι)
    (T : Op H) (hT : IsSelfAdjoint T) (u v : H.E) :
    let C (i k : ι) (x : H.E) (y : Space3) := spatialTranslation S hbar y (A i k (T x) y)
    ⟪u, (T * correctionSeed S hbar L M B V A * T) v⟫_ℂ =
      ((L^3)⁻¹ : ℝ) • ∑ i, ∑ k, ∫ y : Space3,
        ⟪C i k u y, M (C i k v y)⟫_ℂ +
          ⟪B (C i k u y), V (C i k v y)⟫_ℂ +
          ⟪V (C i k u y), B (C i k v y)⟫_ℂ := by
  intro C
  rw [correctionSeed, mul_smul_comm, smul_mul_assoc, smul_apply, inner_smul_right_eq_smul,
    fractionPairOperator_sandwich _ _ _ A T hT, fractionPairOperator_entry]
  simp only [ContinuousLinearMap.comp_apply, correctionMiddle_entry, C]

end QG.Scalar.Geometry.PhysicalCorrectionSeed
