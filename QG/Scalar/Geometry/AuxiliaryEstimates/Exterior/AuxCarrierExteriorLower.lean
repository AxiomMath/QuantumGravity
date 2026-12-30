import QG.Scalar.Fields.Slices.ADMScalarLower
import QG.Scalar.Geometry.Spacetime.HarmonicRicci

/-! Uniform harmonic ADM lower-block estimates on exterior coordinates. -/

noncomputable section
open QG.ScalarModel Matrix

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.Scalar.Fields Gauge

private theorem waveConnectionTerm_eq_zero {g : Metric4} {p : Four}
    (h : waveGauge g p) (u : Function4) : waveConnectionTerm g u p = 0 := by
  let a (i j k : Index) := (g p)⁻¹ i j * connection g p k i j * d4 u k p
  calc
    waveConnectionTerm g u p = ∑ i, ∑ j, ∑ k, a i j k := by
      simp only [waveConnectionTerm,Finset.mul_sum,a,mul_assoc]
    _ = ∑ i, ∑ k, ∑ j, a i j k :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, a i j k := Finset.sum_comm
    _ = ∑ k, contractedConnection g k p * d4 u k p := by
      simp only [a,contractedConnection,Finset.sum_mul]
    _ = 0 := by
      have hΓ (k : Index) : contractedConnection g k p = 0 := h k
      simp only [hΓ,zero_mul,Finset.sum_const_zero]

/-- On harmonic fields the lower block uses only the ADM lapse, shift,
and their first derivatives. The same bound applies to every scalar
coordinate component and every commuted field. -/
theorem admScalarLower_harmonic_le {g : Metric4} {p : Four} (hGauge : waveGauge g p)
    (N : Function4) (V : Four → Axis → ℝ) (u : Function4) (hN : N p ≠ 0)
    {R D : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hNval : |N p| ≤ R) (hNinv : |(N p)⁻¹| ≤ R) (hV : ∀ k, |V p k| ≤ R)
    (hDN : ∀ k, |d4 N k p| ≤ D) (hDV : ∀ j k, |d4 (fun q => V q j) k p| ≤ D) :
    ‖admScalarLower g N V p (admScalarWaveState N V u p)‖ ≤
      (4 * (1 + 3 * R) * D * R + 4 * D + R) * ‖admScalarWaveState N V u p‖ := by
  let U := admScalarWaveState N V u p
  have hn : |U.1| ≤ ‖U‖ := by rw [← Real.norm_eq_abs]; exact norm_fst_le U
  have hx (i : Axis) : |U.2.1 i| ≤ ‖U‖ := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm U.2.1 i).trans ((norm_fst_le U.2).trans (norm_snd_le U))
  have hNorm {f : Function4} (hf : ∀ k, |d4 f k p| ≤ D) :
      |admNormalD V f p| ≤ (1 + 3 * R) * D := by
    unfold admNormalD
    calc
      _ ≤ |d4 f 0 p| + |∑ k, V p k * d4 f k.succ p| := abs_sub _ _
      _ ≤ D + ∑ _k : Axis, R * D := add_le_add (hf 0)
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => by
          rw [abs_mul]
          exact mul_le_mul (hV k) (hf k.succ) (abs_nonneg _) hR))
      _ = _ := by norm_num [Axis]; ring
  have hSum {f : Function4} {a : Axis → ℝ} {K : ℝ} (hK : 0 ≤ K)
      (hf : |f p| ≤ K) (ha : ∀ i, |a i| ≤ K) :
      |f p * U.1 + ∑ i, a i * U.2.1 i| ≤ 4 * K * ‖U‖ := by
    calc
      _ ≤ |f p * U.1| + |∑ i, a i * U.2.1 i| := abs_add_le _ _
      _ ≤ K * ‖U‖ + ∑ _i : Axis, K * ‖U‖ := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul hf hn (abs_nonneg _) hK)
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
            rw [abs_mul]
            exact mul_le_mul (ha i) (hx i) (abs_nonneg _) hK))
      _ = _ := by norm_num [Axis]; ring
  rw [admScalarLower_state hN,waveConnectionTerm_eq_zero hGauge,mul_zero,zero_sub]
  change ‖(-((admNormalD V N p * U.1 + ∑ k, admNormalD V (fun q => V q k) p * U.2.1 k) / N p),
    (fun i : Axis => d4 N i.succ p * U.1 + ∑ k, d4 (fun q => V q k) i.succ p * U.2.1 k),
    N p * U.1)‖ ≤ _
  rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff]
  refine ⟨?_,?_,?_⟩
  · rw [Real.norm_eq_abs,abs_neg,div_eq_mul_inv,abs_mul]
    calc
      _ ≤ (4 * ((1 + 3 * R) * D) * ‖U‖) * R :=
        mul_le_mul (hSum (by positivity) (hNorm hDN) (fun k => hNorm (hDV k))) hNinv (abs_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [show 4 * ((1 + 3 * R) * D) * ‖U‖ * R = (4 * (1 + 3 * R) * D * R) * ‖U‖ by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Real.norm_eq_abs]
    exact (hSum hD (hDN i.succ) (fun k => hDV k i.succ)).trans
      (mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ 4 * (1 + 3 * R) * D * R by positivity]) (norm_nonneg _))
  · rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul hNval hn (abs_nonneg _) hR).trans
      (mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ 4 * (1 + 3 * R) * D * R by positivity]) (norm_nonneg _))

end QG.Scalar.Geometry.AuxiliaryPrice
