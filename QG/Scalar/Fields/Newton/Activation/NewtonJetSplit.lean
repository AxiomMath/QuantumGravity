import QG.Scalar.Fields.Transfers.MovingOrderedGraph
import QG.Spectral.Core

/-! Complementary spectral cutoffs for the Newton expansion on the common energy domain. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral

set_option autoImplicit false

/-- At any reference degree, the low spectral part pays every higher degree
and the high spectral part pays every lower degree with constant one. -/
theorem newton_jet_split {H : Hilbert} (J : Spectrum H) (hJ : J.nonnegative)
    {L : ℝ} (hL : 1 ≤ L) (i : ℕ) (v : movingEnergyCore J) :
    ∃ l h : movingEnergyCore J, v = l + h ∧
      (∀ k : ℕ, i ≤ k →
        L⁻¹ ^ k * ‖movingCorePower J (32 * k) l‖ ≤
          L⁻¹ ^ i * ‖movingCorePower J (32 * i) v‖) ∧
      (∀ k : ℕ, k ≤ i →
        L⁻¹ ^ k * ‖movingCorePower J (32 * k) h‖ ≤
          L⁻¹ ^ i * ‖movingCorePower J (32 * i) v‖) := by
  let s : Set ℝ := {e | (1 + e) ^ (32 : ℕ) ≤ L}
  have hs : MeasurableSet s := measurableSet_le (by fun_prop) measurable_const
  let cut (t : Set ℝ) (ht : MeasurableSet t) : movingEnergyCore J :=
    ⟨J.P t v.1, (Submodule.mem_iInf _).mpr fun m =>
      (projectionGraph ht (powerMeas (m : ℝ)) (movingCorePower_graph J m v)).choose⟩
  have hProj (t : Set ℝ) (ht : MeasurableSet t) : Graph (J.mult (ind t)) v.1 (J.P t v.1) := by
    rw [← boundedInd J ht]
    exact graphBounded J (indBB ht) v.1
  have hSplit : v = cut s hs + cut sᶜ hs.compl := by
    apply Subtype.ext
    change v.1 = J.P s v.1 + J.P sᶜ v.1
    have hInd : ind s + ind sᶜ = (1 : ℝ → ℂ) := by
      funext e
      by_cases he : e ∈ s <;> simp [ind, he]
    have hSum := graphAdd (indBB hs).1 (indBB hs.compl).1 (hProj s hs) (hProj sᶜ hs.compl)
    rw [hInd] at hSum
    exact graphUnique (graphOne J v.1) hSum
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  let ratio (e : ℝ) : ℝ := L⁻¹ * (1 + e) ^ (32 : ℕ)
  let scale (k : ℕ) : ℂ := (L⁻¹ ^ k : ℝ)
  let symbol (k : ℕ) := powerSymbol ((32 * k : ℕ) : ℝ)
  have hScale (k : ℕ) : ‖scale k‖ = L⁻¹ ^ k := by
    exact Complex.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hLpos.le) k)
  have hSymbol (k : ℕ) (e : ℝ) (he : 0 ≤ e) : ‖(scale k • symbol k) e‖ = ratio e ^ k := by
    have he' : 0 ≤ 1 + e := by positivity
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, hScale, symbol, powerSymbol,
      Real.rpow_natCast, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg he' _), ratio]
    rw [pow_mul, mul_pow]
  have hBound (t : Set ℝ) (ht : MeasurableSet t) (k : ℕ)
      (hRatio : ∀ e ∈ t, 0 ≤ e → ratio e ^ k ≤ ratio e ^ i) :
      L⁻¹ ^ k * ‖movingCorePower J (32 * k) (cut t ht)‖ ≤
        L⁻¹ ^ i * ‖movingCorePower J (32 * i) v‖ := by
    have hMeas (j : ℕ) : Measurable (symbol j) := powerMeas _
    have hProduct := (graphProduct (indBB ht).1 (hMeas k) (hProj t ht)).mp
      (movingCorePower_graph J (32 * k) (cut t ht))
    have hWeighted := graphSmul ((hMeas k).mul (indBB ht).1) hProduct (scale k)
    have hReference := graphSmul (hMeas i) (movingCorePower_graph J (32 * i) v) (scale i)
    have hDom : ∀ᵐ e ∂J.law v.1,
        ‖(scale k • (symbol k * ind t)) e‖ ≤ 1 * ‖(scale i • symbol i) e‖ := by
      filter_upwards [positiveAE hJ v.1] with e he
      rw [one_mul]
      by_cases heT : e ∈ t
      · simp only [Pi.smul_apply, Pi.mul_apply, show ind t e = 1 by simp [ind, heT], mul_one]
        change ‖(scale k • symbol k) e‖ ≤ ‖(scale i • symbol i) e‖
        rw [hSymbol k e he, hSymbol i e he]
        exact hRatio e heT he
      · simp only [Pi.smul_apply, Pi.mul_apply, show ind t e = 0 by simp [ind, heT],
          mul_zero, smul_zero, norm_zero]
        exact norm_nonneg _
    obtain ⟨w, hw, hwNorm⟩ := graphOfDomination
      (((hMeas k).mul (indBB ht).1).const_smul (scale k))
      ((hMeas i).const_smul (scale i)) hReference zero_le_one hDom
    simpa only [graphUnique hw hWeighted, one_mul, norm_smul, hScale] using hwNorm
  refine ⟨cut s hs, cut sᶜ hs.compl, hSplit, ?_, ?_⟩
  · intro k hik
    apply hBound s hs k
    intro e he he₀
    have hRatio₀ : 0 ≤ ratio e := by dsimp [ratio]; positivity
    have hRatio₁ : ratio e ≤ 1 := (inv_mul_le_one₀ hLpos).mpr he
    exact pow_le_pow_of_le_one hRatio₀ hRatio₁ hik
  · intro k hki
    apply hBound sᶜ hs.compl k
    intro e he _
    change ¬ (1 + e) ^ (32 : ℕ) ≤ L at he
    have he' : L ≤ (1 + e) ^ (32 : ℕ) := (lt_of_not_ge he).le
    have hRatio₁ : 1 ≤ ratio e := (one_le_inv_mul₀ hLpos).mpr he'
    exact pow_le_pow_right₀ hRatio₁ hki

end QG.Scalar.Fields
