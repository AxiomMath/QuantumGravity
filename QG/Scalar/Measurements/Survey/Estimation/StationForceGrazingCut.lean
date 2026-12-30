import QG.Canonical.PilotSettings
import QG.Scalar.Measurements.Survey.Estimation.StationForceTail

/-! Two occupation cuts separate a linear compression from its weak ladder. -/

noncomputable section

open QG.ScalarModel QG.Canonical.PilotSettings
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open QG.Recognition

open private stationColumns_total from QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeColumns

private theorem fixesLadder {c : Constants} {x : Realized c} {w : Field x}
    {ι : Type} [Fintype ι] (T : OscFrame w ι) (u : ι → Bool → ℝ) {cap : ℝ}
    (P : Op x.H)
    (hP : ∀ n a, P (T.V n a) = if (∑ i, (n i : ℝ)) ≤ cap then T.V n a else 0)
    (n : ι → ℕ) (a : T.rem.E) (hn : (∑ i, (n i : ℝ)) + 1 ≤ cap) :
    P (ladder T u n a) = ladder T u n a := by
  have hfix (j : ι) (k : ℕ) (hk : k ≤ n j + 1) :
      P (T.V (changeNumber n j k) a) = T.V (changeNumber n j k) a := by
    have hsum : (∑ i, (changeNumber n j k i : ℝ)) ≤ (∑ i, (n i : ℝ)) + 1 := calc
      (∑ i, (changeNumber n j k i : ℝ)) =
          (∑ i ∈ Finset.univ.erase j, (n i : ℝ)) + (k : ℝ) := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
        simp only [changeNumber, Function.update_self]
        congr 1
        exact Finset.sum_congr rfl fun i hi => by
          rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
      _ ≤ (∑ i ∈ Finset.univ.erase j, (n i : ℝ)) + ((n j : ℝ) + 1) := by
        gcongr
        exact_mod_cast hk
      _ = (∑ i, (n i : ℝ)) + 1 := by
        rw [← add_assoc, Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    rw [hP, ite_eq_left (hsum.trans hn)]
  have hlo (j : ι) : n j - 1 ≤ n j + 1 :=
    (Nat.sub_le _ _).trans (Nat.le_succ _)
  simp only [ladder, map_sum, map_add, map_sub, map_smul,
    ContinuousLinearMap.map_smul_of_tower,
    hfix _ _ le_rfl, hfix _ _ (hlo _)]

theorem stationForceGrazingCut {c : Constants} {x : Realized c} {w : Field x}
    {ι : Type} [Fintype ι] (T : OscFrame w ι) (u : ι → Bool → ℝ) {K μ : ℝ}
    (P B : Op x.H)
    (hP : ∀ n a, P (T.V n a) = if (∑ i, (n i:ℝ)) ≤ K then T.V n a else 0)
    (hB : IsSelfAdjoint B) (hcut : linearCut T u K P B) (hμ : μ < K-2)
    (m : ℕ) (v z v' z' : x.H.E)
    (h : ∀ n a, ⟪T.V n a,z⟫_ℂ = ⟪ladder T u n a,v⟫_ℂ)
    (hv : ∀ n a, ⟪T.V n a,v'⟫_ℂ =
      ((((∑ i, (n i:ℝ))-μ)^m:ℝ):ℂ) * ⟪T.V n a,v⟫_ℂ)
    (hz : ∀ n a, ⟪T.V n a,z'⟫_ℂ =
      ((((∑ i, (n i:ℝ))-μ)^m:ℝ):ℂ) * ⟪T.V n a,z⟫_ℂ) :
    (K-2-μ)^m * ‖z - B v‖ ≤ ‖z'‖ + 2*‖B‖*‖v'‖ := by
  let count (n : ι → ℕ) : ℝ := ∑ i, (n i : ℝ)
  let Q := stationColumnProjection T.toColumns {n | count n ≤ K-1}
  let Q' := stationColumnProjection T.toColumns {n | count n ≤ K-2}
  have hQ (n : ι → ℕ) (a : T.rem.E) :
      Q (T.V n a) = if count n ≤ K-1 then T.V n a else 0 :=
    stationColumnProjection_apply T.toColumns _ n a
  have hQ' (n : ι → ℕ) (a : T.rem.E) :
      Q' (T.V n a) = if count n ≤ K-2 then T.V n a else 0 :=
    stationColumnProjection_apply T.toColumns _ n a
  have hBcol (n : ι → ℕ) (a : T.rem.E) (hn : count n ≤ K-1) :
      B (T.V n a) = ladder T u n a := by
    have hn' : count n + 1 ≤ K := by linarith
    have hnK : count n ≤ K := by linarith
    exact (hcut n a).trans ((ite_eq_left hnK).trans (fixesLadder T u P hP n a hn'))
  have hQsymm (a b : x.H.E) : ⟪Q a,b⟫_ℂ = ⟪a,Q b⟫_ℂ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (stationColumnProjection_selfAdjoint T.toColumns {n | count n ≤ K-1})) a b
  have hQZ : Q (B v) = Q z := by
    apply eqByTotal (stationColumns_total T.toColumns)
    rintro ⟨n,a⟩
    change ⟪T.V n a,Q (B v)⟫_ℂ = ⟪T.V n a,Q z⟫_ℂ
    rw [← hQsymm, ← hQsymm, hQ]
    by_cases hn : count n ≤ K-1
    · rw [ite_eq_left hn]
      exact ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hB) (T.V n a) v).symm.trans
        ((congrArg (fun b => ⟪b,v⟫_ℂ) (hBcol n a hn)).trans (h n a).symm)
    · simp [hn]
  have hprop : Q.comp (B.comp Q') = B.comp Q' := by
    apply onTotal (stationColumns_total T.toColumns)
    rintro ⟨n,a⟩
    change Q (B (Q' (T.V n a))) = B (Q' (T.V n a))
    rw [hQ']
    by_cases hn : count n ≤ K-2
    · rw [ite_eq_left hn, hBcol n a (by linarith)]
      exact fixesLadder T u Q hQ n a (by linarith : count n + 1 ≤ K-1)
    · simp [hn]
  have hpropV : Q (B (Q' v)) = B (Q' v) := DFunLike.congr_fun hprop v
  let e := v - Q' v
  have hsplit : z - B v = (z - Q z) + (Q (B e) - B e) := by
    simp only [e, map_sub, hpropV, hQZ]
    abel
  have hQB : ‖Q (B e)‖ ≤ ‖B e‖ := by
    simpa only [one_mul] using (Q.le_opNorm (B e)).trans
      (mul_le_mul_of_nonneg_right
        (stationColumnProjection_norm T.toColumns {n | count n ≤ K-1}) (norm_nonneg _))
  have herror : ‖Q (B e) - B e‖ ≤ 2 * ‖B‖ * ‖e‖ := calc
    _ ≤ ‖Q (B e)‖ + ‖B e‖ := norm_sub_le _ _
    _ ≤ ‖B e‖ + ‖B e‖ := add_le_add hQB le_rfl
    _ ≤ ‖B‖ * ‖e‖ + ‖B‖ * ‖e‖ := add_le_add (B.le_opNorm e) (B.le_opNorm e)
    _ = _ := by ring
  let g := (K-2-μ)^m
  have hg : 0 ≤ g := pow_nonneg (sub_pos.mpr hμ).le _
  have hvtail : g * ‖e‖ ≤ ‖v'‖ := by
    simpa only [e, norm_sub_rev] using stationForceTail T.toColumns count hμ m v v' hv
  have hztail : g * ‖z - Q z‖ ≤ ‖z'‖ := by
    have hgap : g ≤ (K-1-μ)^m :=
      pow_le_pow_left₀ (sub_pos.mpr hμ).le (by linarith) _
    have hz' : (K-1-μ)^m * ‖Q z - z‖ ≤ ‖z'‖ :=
      stationForceTail T.toColumns count (by linarith : μ < K-1) m z z' hz
    rw [norm_sub_rev z]
    exact (mul_le_mul_of_nonneg_right hgap (norm_nonneg _)).trans hz'
  calc
    g * ‖z - B v‖ ≤ g * (‖z - Q z‖ + ‖Q (B e) - B e‖) := by
      rw [hsplit]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hg
    _ ≤ g * ‖z - Q z‖ + (2 * ‖B‖) * (g * ‖e‖) := by
      rw [mul_add]
      refine add_le_add le_rfl ?_
      exact (mul_le_mul_of_nonneg_left herror hg).trans_eq (by ring)
    _ ≤ ‖z'‖ + 2*‖B‖*‖v'‖ :=
      add_le_add hztail (mul_le_mul_of_nonneg_left hvtail (by positivity))

end QG.Scalar.Measurements.Stations
