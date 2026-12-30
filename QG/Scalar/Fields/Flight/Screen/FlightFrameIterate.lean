import QG.Scalar.Fields.Flight.Screen.FlightFrameEigen
import QG.Scalar.Fields.Flight.Screen.FlightFrameExponential

noncomputable section

namespace QG.Scalar.Fields

open QG.Scalar.Geometry (amplitudeSpace)

open private frameExponential_norm from QG.Scalar.Fields.Flight.Screen.FlightFrameExponential

set_option autoImplicit false

attribute [local instance] flightFrameTopology

set_option maxHeartbeats 800000 in
theorem flight_frame_iterate {ι : Type} (L : ℕ) {M : ℝ} (hM : 1 ≤ M) :
    ∃ C ≥ (1:ℝ), ∀ (p : List ι) (B : ι → amplitudeSpace →L[ℝ] amplitudeSpace),
      p.length ≤ L → (∀ q ∈ p, ‖B q‖ ≤ M) →
    ∀ {u : amplitudeSpace} {E : ℝ}, 0 ≤ E → (∀ q ∈ p, ‖B q u‖ ≤ E) →
      ‖p.foldl (fun v q => NormedSpace.exp (-B q) v) u - u‖ ≤ C*E := by

  obtain ⟨K, hK, heigen⟩ := flight_frame_eigen hM
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  let a := Real.exp M
  have ha : 1 ≤ a := Real.one_le_exp hM₀
  have ha₀ : 0 ≤ a := zero_le_one.trans ha
  let c (n : ℕ) := K * ((n : ℝ) + 1) * a ^ n
  have hc (n : ℕ) : 1 ≤ c n :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hK (le_add_of_nonneg_left (Nat.cast_nonneg n)))
      (one_le_pow₀ ha)
  have hGrowth (n : ℕ) : a * c n + K ≤ c (n + 1) := by
    calc
      _ ≤ a * c n + K * a ^ (n + 1) :=
        add_le_add le_rfl (le_mul_of_one_le_right hK₀ (one_le_pow₀ ha))
      _ = _ := by simp only [c, Nat.cast_succ, pow_succ a n]; ring
  have hMono {m n : ℕ} (hmn : m ≤ n) : c m ≤ c n := by
    have hCast : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := add_le_add_left (Nat.cast_le.mpr hmn) _
    exact mul_le_mul (mul_le_mul_of_nonneg_left hCast hK₀) (pow_le_pow_right₀ ha hmn)
      (pow_nonneg ha₀ _) (mul_nonneg hK₀ (by positivity))
  refine ⟨c L, hc L, ?_⟩
  intro p B hp hB u E hE hRes
  let T (q : ι) := NormedSpace.exp (-B q)
  have hLip (q : ι) (hq : ‖B q‖ ≤ M) (v : amplitudeSpace) : ‖T q v‖ ≤ a * ‖v‖ := by
    have hNorm : ‖T q‖ ≤ a := by
      have h := frameExponential_norm (A := amplitudeSpace →L[ℝ] amplitudeSpace)
        ContinuousLinearMap.norm_id_le (-B q)
      rw [ContinuousLinearMap.opNorm_neg] at h
      exact h.trans (Real.exp_le_exp.mpr hq)
    exact ((T q).le_opNorm v).trans (mul_le_mul_of_nonneg_right hNorm (norm_nonneg _))
  have hOne (q : ι) (hq : ‖B q‖ ≤ M) (hqu : ‖B q u‖ ≤ E) : ‖T q u - u‖ ≤ K * E := by
    have hNeg : ‖-B q‖ ≤ M := by simpa only [ContinuousLinearMap.opNorm_neg] using hq
    have hZero : |(0 : ℝ)| ≤ M := by simpa only [abs_zero] using hM₀
    have h := heigen (-B q) 0 hNeg hZero u
    simp only [Real.exp_zero, one_smul, zero_smul, sub_zero, neg_apply, norm_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_left hqu hK₀)
  have hFold (p' : List ι) (hOp : ∀ q ∈ p', ‖B q‖ ≤ M) (hAct : ∀ q ∈ p', ‖B q u‖ ≤ E) :
      ‖p'.foldl (fun v q => T q v) u - u‖ ≤ c p'.length * E := by
    induction p' using List.reverseRecOn with
    | nil =>
      simpa only [List.foldl_nil, sub_self, norm_zero, List.length_nil] using
        mul_nonneg (zero_le_one.trans (hc 0)) hE
    | append_singleton p' q ih =>
      have hq : q ∈ p' ++ [q] := by simp
      have hPrefix := ih (fun j hj => hOp j (List.mem_append_left _ hj))
        (fun j hj => hAct j (List.mem_append_left _ hj))
      let v := p'.foldl (fun v j => T j v) u
      have he : T q v - u = T q (v - u) + (T q u - u) := by
        rw [(T q).map_sub v u]
        abel
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      change ‖T q v - u‖ ≤ c (p' ++ [q]).length * E
      rw [he]
      calc
        _ ≤ a * ‖v - u‖ + K * E :=
          (norm_add_le _ _).trans (add_le_add (hLip q (hOp q hq) _) (hOne q (hOp q hq) (hAct q hq)))
        _ ≤ a * (c p'.length * E) + K * E :=
          add_le_add (mul_le_mul_of_nonneg_left hPrefix ha₀) le_rfl
        _ = (a * c p'.length + K) * E := by ring
        _ ≤ _ := by
          rw [List.length_append, List.length_singleton]
          exact mul_le_mul_of_nonneg_right (hGrowth p'.length) hE
  exact (hFold p hB hRes).trans (mul_le_mul_of_nonneg_right (hMono hp) hE)

end QG.Scalar.Fields
