import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexShellPlane
import QG.Boson.Removal.Transfer
import QG.Spectral.Continuous

/-! Summation of the dyadic shell defects on a shifted free-energy graph. -/

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition QG.Spectral

open private boundedAdd from QG.Spectral.Continuous

private theorem wickVertexDyadic_projection_split {H : Hilbert} (E : Spectrum H)
    (q : ℝ) (v : H.E) : E.P (Ici q) v + E.P (Iio q) v = v := by
  have hSum : ind (Ici q) + ind (Iio q) = (1 : ℝ → ℂ) := by
    ext x
    by_cases h : q ≤ x <;> simp [ind, h, not_lt.mpr, lt_of_not_ge]
  rw [← boundedInd E measurableSet_Ici, ← boundedInd E measurableSet_Iio,
    ← boundedAdd E (indBB measurableSet_Ici) (indBB measurableSet_Iio), hSum, boundedOne]

private theorem wickVertexDyadic_projection_absorb {H : Hilbert} (E : Spectrum H)
    {a b : ℝ} (h : a ≤ b) (v : H.E) : E.P (Iio b) (E.P (Iio a) v) = E.P (Iio a) v := by
  change (E.P (Iio b) * E.P (Iio a)) v = _
  rw [← E.inter _ _ measurableSet_Iio measurableSet_Iio, inter_eq_right.mpr (Iio_subset_Iio h)]

/-- If a shell defect vanishes below its energy floor, weighting its input
by the shifted inverse energy graph yields the exact high-energy price. -/
theorem wickVertexDyadic_graphNorm {H : Hilbert} (E : Spectrum H) (p : ℕ)
    {a : ℝ} (ha : 0 ≤ a) (D : Op H) (hD : D.comp (E.P (Iio a)) = 0) :
    ‖D.comp (graphInverse E p)‖ ≤ ‖D‖ * (1+a)^(-(p : ℝ)) := by
  let f (e : ℝ) : ℂ := ((1 + |e|)^(-(p : ℝ)) : ℝ)
  have hExponent : -(p : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg p)
  have hf : IsBoundedBorel f := ⟨by unfold f; fun_prop, 1, fun x => by
    unfold f
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by simp) hExponent⟩
  have hComp : (E.P (Ici a)).comp (graphInverse E p) = E.bounded (ind (Ici a) * f) := by
    ext v
    change E.P (Ici a) (E.bounded f v) = _
    rw [← boundedInd E measurableSet_Ici, boundedMul E (indBB measurableSet_Ici) hf]
  have hNorm : ‖(E.P (Ici a)).comp (graphInverse E p)‖ ≤ (1+a)^(-(p : ℝ)) := by
    rw [hComp]
    apply boundedNorm E (bbMul (indBB measurableSet_Ici) hf) (by positivity)
    intro x
    by_cases hx : a ≤ x
    · have hx₀ := ha.trans hx
      simp only [Pi.mul_apply, ind, indicator_of_mem (show x ∈ Ici a from hx), Pi.one_apply,
        one_mul, f, abs_of_nonneg hx₀, Complex.norm_real]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ 1+x) _)]
      exact Real.rpow_le_rpow_of_nonpos (by linarith : 0 < 1+a) (by linarith) hExponent
    · simp only [Pi.mul_apply, ind, indicator_of_notMem (show x ∉ Ici a from hx), zero_mul, norm_zero]
      positivity
  have hRep : D.comp (E.P (Ici a)) = D := by
    ext v
    have hv := DFunLike.congr_fun hD v
    change D (E.P (Iio a) v) = 0 at hv
    have hh := congrArg D (wickVertexDyadic_projection_split E a v)
    rwa [map_add, hv, add_zero] at hh
  calc
    ‖D.comp (graphInverse E p)‖ = ‖D.comp ((E.P (Ici a)).comp (graphInverse E p))‖ := by
      rw [← ContinuousLinearMap.comp_assoc, hRep]
    _ ≤ ‖D‖ * ‖(E.P (Ici a)).comp (graphInverse E p)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hNorm (norm_nonneg _)

/-- A common geometric majorant gives an operator-norm sum after inverse
graph weighting. For an input below an energy or squared-energy floor in
every term, the sum has exactly zero action on that input. Either floor
may be used separately for each term. -/
theorem wickVertexDyadic_defectSum {H : Hilbert} (E Sq : Spectrum H)
    (hE : E.nonnegative) (p : ℕ) (D : ℕ → Op H) (e q : ℕ → ℝ)
    (he : ∀ j, 0 ≤ e j)
    (hD : ∀ j, (D j).comp (E.P (Iio (e j))) = 0 ∧ (D j).comp (Sq.P (Iio (q j))) = 0)
    {K γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ : γ < 1)
    (hPrice : ∀ j, ‖D j‖ * (1 + e j)^(-(p : ℝ)) ≤ K * γ^j) :
    ∃ T : Op H, HasSum (fun j => (D j).comp (graphInverse E p)) T ∧ ‖T‖ ≤ K / (1-γ) ∧
      ∀ {v V : H.E}, Graph (E.power p) v V → HasSum (fun j => D j v) (T V) ∧
      ∀ a b : ℝ, E.P (Iio a) v = v → Sq.P (Iio b) v = v →
        (∀ j, a ≤ e j ∨ b ≤ q j) → T V = 0 := by
  let u (j : ℕ) := (D j).comp (graphInverse E p)
  have hMajor (j : ℕ) : ‖u j‖ ≤ K * γ^j :=
    (wickVertexDyadic_graphNorm E p (he j) (D j) (hD j).1).trans (hPrice j)
  have hp := (summable_geometric_of_lt_one hγ₀ hγ).mul_left K
  have hNormSum : Summable (fun j => ‖u j‖) :=
    Summable.of_nonneg_of_le (fun j => norm_nonneg _) hMajor hp
  let T := ∑' j, u j
  have hT : HasSum u T := hNormSum.of_norm.hasSum
  refine ⟨T, hT, ?_, ?_⟩
  · refine (norm_tsum_le_tsum_norm hNormSum).trans ?_
    rw [div_eq_mul_inv, ← tsum_geometric_of_lt_one hγ₀ hγ, ← tsum_mul_left]
    exact hNormSum.tsum_le_tsum hMajor hp
  intro v V hV
  have hv := (graphInverse_iff hE p v V).mp hV
  have hEval : HasSum (fun j => D j v) (T V) := by
    have hMap := hT.mapL (ContinuousLinearMap.apply ℂ H.E V)
    exact hMap.congr_fun fun j => by change D j v = D j (graphInverse E p V); rw [← hv]
  refine ⟨hEval, ?_⟩
  intro a b ha hb hSep
  have hZero (j : ℕ) : D j v = 0 := by
    rcases hSep j with h | h
    · have hpj : E.P (Iio (e j)) v = v := by
        have hAbs := wickVertexDyadic_projection_absorb E h v
        rwa [ha] at hAbs
      simpa only [ContinuousLinearMap.comp_apply, hpj, zero_apply] using DFunLike.congr_fun (hD j).1 v
    · have hpj : Sq.P (Iio (q j)) v = v := by
        have hAbs := wickVertexDyadic_projection_absorb Sq h v
        rwa [hb] at hAbs
      simpa only [ContinuousLinearMap.comp_apply, hpj, zero_apply] using DFunLike.congr_fun (hD j).2 v
  have hZeroSum : HasSum (fun _ : ℕ => (0 : H.E)) 0 := hasSum_zero
  exact hEval.unique (hZeroSum.congr_fun fun j => hZero j)

/-- An exponential lower floor and exponential shell costs yield a uniform
geometric graph price. For dyads with floor at least `2^(j/2)`, take
`g = √2`. The positive graph order is chosen so that `h < g^p`. -/
theorem wickVertexDyadic_geometric_price {H : Hilbert} (p : ℕ) (D : ℕ → Op H)
    (e : ℕ → ℝ) {g h K : ℝ} (hg : 1 ≤ g) (hh : 0 ≤ h) (hK : 0 ≤ K)
    (hGrowth : h < g^p) (hFloor : ∀ j, g^j ≤ e j) (hNorm : ∀ j, ‖D j‖ ≤ K*h^j) :
    let γ := h / g^p
    0 ≤ γ ∧ γ < 1 ∧ ∀ j, ‖D j‖ * (1 + e j)^(-(p : ℝ)) ≤ K*γ^j := by
  intro γ
  have hg₀ : 0 < g := zero_lt_one.trans_le hg
  have hp : 0 < g^p := pow_pos hg₀ _
  refine ⟨div_nonneg hh hp.le, (div_lt_iff₀ hp).2 (by simpa using hGrowth), ?_⟩
  intro j
  have hj : 0 < g^j := pow_pos hg₀ _
  have hE : 0 < 1 + e j := by linarith [hFloor j, hj]
  have hPow : (1+e j)^(-(p : ℝ)) ≤ (((g^p)^j)⁻¹) := by
    rw [Real.rpow_neg hE.le, Real.rpow_natCast, inv_le_inv₀ (pow_pos hE _) (pow_pos hp _),
      ← pow_mul, Nat.mul_comm p j, pow_mul]
    exact pow_le_pow_left₀ hj.le (by linarith [hFloor j]) p
  calc
    _ ≤ (K*h^j)*(((g^p)^j)⁻¹) :=
      mul_le_mul (hNorm j) hPow (by positivity) (by positivity)
    _ = K*γ^j := by rw [show γ = h / g^p from rfl, div_pow, div_eq_mul_inv]; ring

end QG.Scalar.Fields
