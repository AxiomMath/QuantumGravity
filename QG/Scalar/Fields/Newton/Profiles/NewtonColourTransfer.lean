import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourExpSpectral

/-! The clipped exponential commutator for a compressed position test. -/

open MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Recognition
open private wickVertexDyadic_energyBin_pair_range
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicEnergyRelative

set_option autoImplicit false

/-- The exponential commutator of a contraction with energy transfer at most
`w` is uniformly small in the exponential clip `U`. -/
theorem newton_colour_transfer {H : Hilbert} (E : Spectrum H) (T : Op H)
    {D w : ℝ} (_hD : 0 ≤ D) (hw : 0 < w) (hwSmall : 2 * w ≤ 1)
    (hT : ‖T‖ ≤ 1)
    (hQ : (E.P (Icc 0 D)).comp (T.comp (E.P (Icc 0 D))) = T)
    (hTransfer : ∀ {s t : Set ℝ}, MeasurableSet s → MeasurableSet t →
      (∀ x ∈ s, ∀ y ∈ t, w ≤ |x - y|) → (E.P s).comp (T.comp (E.P t)) = 0)
    (U : ℝ) (v : H.E) :
    let G := E.bounded (closingColourExpSymbol U 1)
    ‖G (T v) - T (G v)‖ ≤ 24 * w * ‖G v‖ := by
  intro G
  let Q := E.P (Icc 0 D)
  let f (z : ℝ) := Real.exp (min z U)
  let g (z : ℝ) : ℂ := (f z : ℂ)
  let i (z : ℝ) : ℂ := ((f (max 0 z))⁻¹ : ℝ)
  let R := E.bounded i
  let η := Real.exp (2 * w) - 1
  have hG : G = E.bounded g := by
    apply congrArg E.bounded
    funext z
    simp only [closingColourExpSymbol, one_mul, g, f]
  rw [hG]
  have hη : 0 ≤ η := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hMono : Monotone f := fun _ _ h => Real.exp_le_exp.mpr (min_le_min_right U h)
  have hPos (z : ℝ) : 0 < f z := Real.exp_pos _
  have hf : Measurable f := by unfold f; fun_prop
  have hg : IsBoundedBorel g := by
    refine ⟨Complex.continuous_ofReal.measurable.comp hf, f U, fun z => ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg (hPos z).le]
    exact Real.exp_le_exp.mpr (by simpa only [min_self] using min_le_right z U)
  have hi : IsBoundedBorel i := by
    refine ⟨Complex.continuous_ofReal.measurable.comp ((hf.comp (measurable_const.max measurable_id)).inv),
      (f 0)⁻¹, fun z => ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (hPos _).le)]
    exact inv_anti₀ (hPos 0) (hMono (le_max_left _ _))
  have hReal : star g = g := by ext z; exact Complex.conj_ofReal _
  have hFull (x y : H.E) : ⟪x, T y⟫_ℂ = ⟪Q x, T (Q y)⟫_ℂ := by
    have hTy : Q (T (Q y)) = T y := DFunLike.congr_fun hQ y
    have hSelf : Q.adjoint = Q := E.symm _ measurableSet_Icc
    rw [← hTy, ← ContinuousLinearMap.adjoint_inner_left, hSelf]
  have hForm (x y : H.E) : ‖⟪x, T y⟫_ℂ‖ ≤ 1 * (‖x‖ * ‖y‖) := by
    rw [one_mul]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((T.le_opNorm y).trans (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hT (norm_nonneg y))) (norm_nonneg x))
  obtain ⟨M, hM⟩ := exists_nat_gt (D / w)
  have hMW : D < w * M := by
    simpa only [mul_comm] using (div_lt_iff₀ hw).mp hM
  let s := Finset.range M
  let J (j : ℕ) := wickVertexDyadic_energyBin w 0 D j
  let P (j : ℕ) := E.P (J j)
  let edge (m n : ℕ) := m ≤ n + 1 ∧ n ≤ m + 1
  have hJ (j : ℕ) : MeasurableSet (J j) := wickVertexDyadic_energyBin_measurable _ _ _ j
  have hProj (j : ℕ) (y : H.E) : E.P (J j) (P j y) = P j y := by
    have heq := E.inter (J j) (J j) (hJ j) (hJ j)
    rw [inter_self] at heq
    exact (DFunLike.congr_fun heq y).symm
  have hInv (y : H.E) : Q (R (E.bounded g y)) = Q y := by
    apply wickVertexDyadic_event_inverse E measurableSet_Icc hg hi _ y
    intro z hz
    change (↑((f (max 0 z))⁻¹) : ℂ) * ↑(f z) = 1
    rw [max_eq_right hz.1, ← Complex.ofReal_mul, inv_mul_cancel₀ (hPos z).ne', Complex.ofReal_one]
  have hBessel (y : H.E) : (∑ j ∈ s, ‖P j y‖ ^ 2) ≤ ‖y‖ ^ 2 := by
    change (∑ j ∈ Finset.range M, ‖E.P (wickVertexDyadic_energyBin w 0 D j) y‖ ^ 2) ≤ _
    rw [(wickVertexDyadic_energyBin_resolution E hw le_rfl hMW y).2]
    exact pow_le_pow_left₀ (norm_nonneg _) ((fromSpectral E).toEvents.contract measurableSet_Icc _) 2
  have hRow (m : ℕ) : (s.filter (edge m)).card ≤ 3 := by
    simpa only [edge, and_comm] using wickVertexDyadic_energyBin_degree s m
  have hCol (n : ℕ) : (s.filter (fun m => edge m n)).card ≤ 3 :=
    wickVertexDyadic_energyBin_degree s n
  have hZero (m n : ℕ) (hmn : ¬edge m n) (x y : H.E) :
      ⟪P m x, T (P n y)⟫_ℂ = 0 := by
    have hSelf : (P m).adjoint = P m := E.symm _ (hJ m)
    rw [← hSelf, ContinuousLinearMap.adjoint_inner_left]
    have h := DFunLike.congr_fun (hTransfer (hJ m) (hJ n)
      (wickVertexDyadic_energyBin_separated hw hmn)) y
    change P m (T (P n y)) = 0 at h
    rw [h, inner_zero_right]
  have hBlock (m n : ℕ) (hmn : edge m n) (x y : H.E) :
      ‖⟪P m x, E.bounded g (T (R (P n y))) - T (P n y)⟫_ℂ‖ ≤
        2 * η * (‖P m x‖ * ‖P n y‖) := by
    let a := max 0 (w * min (m : ℝ) n)
    let b := a + 2 * w
    have hab : a ≤ b := le_add_of_nonneg_right (by positivity)
    obtain ⟨hLeft, hRight⟩ := wickVertexDyadic_energyBin_pair_range (e := 0) (D := D) hw.le hmn
    have hfb : f b / f a - 1 ≤ η := by
      have hmin : min b U - min a U ≤ b - a := by
        refine (le_abs_self _).trans ((abs_min_sub_min_le_max b U a U).trans_eq ?_)
        rw [sub_self, abs_zero, abs_of_nonneg (sub_nonneg.mpr hab), max_eq_left (sub_nonneg.mpr hab)]
      rw [show f b / f a = Real.exp (min b U - min a U) from Real.exp_sub _ _ |>.symm]
      exact sub_le_sub_right (Real.exp_le_exp.mpr (hmin.trans_eq (by dsimp only [b]; ring))) _
    have hOsc (z : ℝ) (hz : z ∈ Icc a b) :=
      wickVertexDyadic_oscillation_bounds (fun _ _ _ _ h => hMono h) hz (hPos a) hfb
    have h₁ (z : ℝ) (hz : z ∈ J m) : ‖g z - (f a : ℂ)‖ ≤ f a * η :=
      (hOsc z (hLeft hz)).1
    have h₂ (z : ℝ) (hz : z ∈ J n) : ‖(f a : ℂ) * i z - 1‖ ≤ η := by
      have hz' : 0 ≤ z := (le_max_left 0 _).trans (hRight hz).1
      simpa only [i, max_eq_right hz'] using (hOsc z (hRight hz)).2.1
    have h₃ (z : ℝ) (hz : z ∈ J n) : ‖i z‖ ≤ (f a)⁻¹ := by
      have hz' : 0 ≤ z := (le_max_left 0 _).trans (hRight hz).1
      simpa only [i, max_eq_right hz', Complex.norm_real] using (hOsc z (hRight hz)).2.2
    have hLocal := wickVertexDyadic_relativeSpectralBlock E T (ContinuousLinearMap.id ℂ H.E)
      (hJ m) (hJ n) hg hi hReal zero_le_one hη (hPos a) (fun _ _ => rfl) hForm h₁ h₂ h₃
      (P m x) (P n y) (hProj m x) (hProj n y)
    simpa only [ContinuousLinearMap.id_apply, mul_one] using hLocal
  let y := E.bounded g (T v) - T (E.bounded g v)
  change ‖y‖ ≤ 24 * w * ‖E.bounded g v‖
  have hPair := wickVertexDyadic_relativeCut_of_band s P T (ContinuousLinearMap.id ℂ H.E) Q
    (E.bounded g) R ((boundedAdj E hg).trans (congrArg E.bounded hReal))
    (wickVertexDyadic_event_multiplier E measurableSet_Icc hg)
    (wickVertexDyadic_event_multiplier E measurableSet_Icc hi)
    (fun j _ => wickVertexDyadic_event_multiplier E (hJ j) hg)
    (fun j _ => wickVertexDyadic_event_multiplier E (hJ j) hi)
    hInv (fun z => (wickVertexDyadic_energyBin_resolution E hw le_rfl hMW z).1)
    hFull hBessel edge 3
    (fun j _ => by convert hRow j using 1; rw [Finset.filter_congr_decidable])
    (fun j _ => by convert hCol j using 1; rw [Finset.filter_congr_decidable])
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hη)
    (fun m _ n _ hmn => hZero m n hmn) (fun m _ n _ hmn => hBlock m n hmn) y v
  have hExp := Real.abs_exp_sub_one_le (show |2 * w| ≤ 1 by rwa [abs_of_nonneg (by positivity)])
  rw [abs_of_nonneg hη, abs_of_nonneg (by positivity : 0 ≤ 2 * w)] at hExp
  have hCoeff : (3 : ℝ) * (2 * η) ≤ 24 * w := by linarith only [hExp]
  have hNorm : ‖⟪y, y⟫_ℂ‖ ≤ (24 * w * ‖E.bounded g v‖) * ‖y‖ := by
    change ‖⟪y, y⟫_ℂ‖ ≤ (3 : ℝ) * (2 * η) * (‖y‖ * ‖E.bounded g v‖) at hPair
    exact hPair.trans ((mul_le_mul_of_nonneg_right hCoeff (by positivity)).trans_eq (by ring))
  by_cases hy : y = 0
  · simp only [hy, norm_zero]
    positivity
  · rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, pow_two] at hNorm
    exact le_of_mul_le_mul_right hNorm (norm_pos_iff.mpr hy)

end QG.Scalar.Fields
