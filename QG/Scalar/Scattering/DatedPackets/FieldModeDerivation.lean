import QG.Scalar.Scattering.Products.FieldMiddleCount

/-! Derivation and polynomial product bounds for the physical mode number. -/

noncomputable section

open scoped Classical InnerProductSpace Polynomial

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields Recognition

open private config_total from QG.Boson.Removal.Extension

variable {H : Hilbert} {d : ℕ} (S : Sectors H) (e : Fin d → Amp)
  (he : ∀ i, Amplitude (e i))
  (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)

private theorem fieldModeDerivation_creator_pair {R m : ℕ} (hm : m ≤ R) (j : Fin d)
    {v : H.E} (hv : v ∈ orderedLow S m) (z : realFrameSpace) :
    let T := relativeEntry_wickOccupationColumns S e he ho
    let C := relativeEntry_countMiddle T R j (fun _ => 1)
    ⟪S.expVec (configuration z), C v⟫_ℂ =
      ⟪S.expVec (configuration z), orderedCount S 1 (S.expVec (e j))⟫_ℂ *
        ⟪S.expVec (configuration z), v⟫_ℂ := by
  intro T C
  let w := orderedCount S 1 (S.expVec (e j))
  have hw : w ∈ orderedLow S 1 := orderedLow_of_count S le_rfl (by
    change orderedCount S 1 (orderedCount S 1 (S.expVec (e j))) = _
    rw [orderedCount_count, ite_eq_left rfl])
  change ⟪S.expVec (configuration z), C v⟫_ℂ = _
  rw [show C v = _ from fieldRemove_middle S e he ho R j (orderedLow_mono S hm hv),
    fieldRemove_adjoint S (he j) hv hm, fieldJoin_pair S hw hv]

private theorem fieldModeDerivation_creator_low {R r : ℕ} (hr : r ≤ R) (j : Fin d)
    {u : H.E} (hu : u ∈ orderedLow S r) :
    relativeEntry_countMiddle (relativeEntry_wickOccupationColumns S e he ho) R j
      (fun _ => 1) u ∈ orderedLow S (r+1) := by
  rw [fieldRemove_middle S e he ho R j (orderedLow_mono S hr hu)]
  exact fieldRemove_adjoint_low S (he j) hu

private theorem fieldModeDerivation_creator_join {R r s : ℕ} (hR : r+s ≤ R) (j : Fin d)
    {u v : H.E} (hu : u ∈ orderedLow S r) (hv : v ∈ orderedLow S s) :
    let T := relativeEntry_wickOccupationColumns S e he ho
    let C := relativeEntry_countMiddle T R j (fun _ => 1)
    C (fieldJoin S r s (orderedPure u v)) =
      fieldJoin S (r+1) s (orderedPure (C u) v) := by
  intro T C
  have hr : r ≤ R := by omega
  have hCu := fieldModeDerivation_creator_low S e he ho hr j hu
  apply eqByTotal (config_total S)
  intro z
  rw [fieldModeDerivation_creator_pair S e he ho hR j (fieldJoin_low S r s _) z,
    fieldJoin_pair S hu hv, fieldJoin_pair S hCu hv,
    fieldModeDerivation_creator_pair S e he ho hr j hu z, mul_assoc]

/-- The physical finite-mode number differentiates joins on the common
total-count domain. -/
theorem fieldModeNumber_join {R r s : ℕ} (hR : r+s ≤ R)
    {u v : H.E} (hu : u ∈ orderedLow S r) (hv : v ∈ orderedLow S s) :
    let T := relativeEntry_wickOccupationColumns S e he ho
    let N := fieldModeNumber T R
    N (fieldJoin S r s (orderedPure u v)) =
      fieldJoin S r s (orderedPure (N u) v) + fieldJoin S r s (orderedPure u (N v)) := by
  intro T N
  let A (i : Fin d) := fieldRemove S R (he i)
  let w (i : Fin d) := orderedCount S 1 (S.expVec (e i))
  have hr : r ≤ R := by omega
  have hs : s ≤ R := by omega
  apply eqByTotal (config_total S)
  intro z
  let q := S.expVec (configuration z)
  have hPair {m : ℕ} (hm : m ≤ R) {a : H.E} (ha : a ∈ orderedLow S m) :
      ⟪q, N a⟫_ℂ = ∑ i : Fin d, ⟪q, w i⟫_ℂ * ⟪q, A i a⟫_ℂ := by
    dsimp only [N]
    rw [fieldModeNumber, sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.comp_apply,
      fieldRemove_middle_adjoint S e he ho R i (orderedLow_mono S hm ha)]
    exact fieldModeDerivation_creator_pair S e he ho hm i (fieldRemove_low S R (he i) ha) z
  change ⟪q, N (fieldJoin S r s (orderedPure u v))⟫_ℂ = _
  rw [hPair hR (fieldJoin_low S r s _), inner_add_right,
    fieldJoin_pair S (fieldModeNumber_low S e he ho hr hu) hv z,
    fieldJoin_pair S hu (fieldModeNumber_low S e he ho hs hv) z, hPair hr hu, hPair hs hv,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show A i (fieldJoin S r s (orderedPure u v)) = _ from
    fieldRemove_join S (he i) hu hv hR,
    inner_add_right, fieldJoin_pair S (fieldRemove_low S R (he i) hu) hv z,
    fieldJoin_pair S hu (fieldRemove_low S R (he i) hv) z]
  ring

private def fieldModeDerivation_joinRight (r s : ℕ) (v : H.E) : Op H :=
  (fieldJoin S r s).comp (orderedSwap.comp (orderedInsert v))

private theorem fieldModeDerivation_joinRight_apply (r s : ℕ) (u v : H.E) :
    fieldModeDerivation_joinRight S r s v u = fieldJoin S r s (orderedPure u v) := by
  simp only [fieldModeDerivation_joinRight, ContinuousLinearMap.comp_apply,
    orderedInsert_apply, orderedSwap_pure]

private theorem fieldModeDerivation_join_norm (r s : ℕ) (u v : H.E) :
    ‖fieldJoin S r s (orderedPure u v)‖ ≤ ‖fieldJoin S r s‖ * ‖u‖ * ‖v‖ := by
  simpa only [orderedPure_norm, mul_assoc] using (fieldJoin S r s).le_opNorm (orderedPure u v)

private theorem fieldModeDerivation_polynomial {R r s : ℕ} (hR : r+s ≤ R) (p : ℂ[X]) :
    let T := relativeEntry_wickOccupationColumns S e he ho
    let N := fieldModeNumber T R
    let P := Polynomial.aeval N p
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u v : H.E, u ∈ orderedLow S r → v ∈ orderedLow S s →
      ‖P (fieldJoin S r s (orderedPure u v)) - fieldJoin S r s (orderedPure (P u) v)‖ ≤
        B * ‖u‖ * ‖N v‖ := by
  intro T N P
  let J := fieldModeDerivation_joinRight S r s
  let Controlled (A : Op H) := ∃ B : ℝ, 0 ≤ B ∧
    ∀ u v : H.E, u ∈ orderedLow S r → v ∈ orderedLow S s →
      ‖A (J v u) - J v (A u)‖ ≤ B * ‖u‖ * ‖N v‖
  have hAdd (A B : Op H) (hA : Controlled A) (hB : Controlled B) : Controlled (A+B) := by
    obtain ⟨a, ha, hA⟩ := hA
    obtain ⟨b, hb, hB⟩ := hB
    refine ⟨a+b, add_nonneg ha hb, fun u v hu hv => ?_⟩
    have hEq : (A+B) (J v u) - J v ((A+B) u) =
        (A (J v u) - J v (A u)) + (B (J v u) - J v (B u)) := by
      simp only [add_apply, map_add]
      abel
    rw [hEq]
    exact (norm_add_le _ _).trans (by
      simpa only [add_mul] using add_le_add (hA u v hu hv) (hB u v hu hv))
  have hScale (a : ℂ) (A : Op H) (hA : Controlled A) : Controlled (a • A) := by
    obtain ⟨B, hB, hA⟩ := hA
    refine ⟨‖a‖ * B, mul_nonneg (norm_nonneg _) hB, fun u v hu hv => ?_⟩
    simp only [smul_apply, map_smul, ← smul_sub, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using hA u v hu hv) (norm_nonneg _)
  have hStep (A : Op H) (hA : Controlled A)
      (hLow : ∀ u : H.E, u ∈ orderedLow S r → A u ∈ orderedLow S r) :
      Controlled (N*A) := by
    obtain ⟨B, hB, hA⟩ := hA
    refine ⟨‖N‖ * B + ‖fieldJoin S r s‖ * ‖A‖, by positivity, fun u v hu hv => ?_⟩
    have hDeriv : N (J v (A u)) =
        J v (N (A u)) + fieldJoin S r s (orderedPure (A u) (N v)) := by
      simpa only [J, fieldModeDerivation_joinRight_apply] using
        fieldModeNumber_join S e he ho hR (hLow u hu) hv
    have hEq : (N*A) (J v u) - J v ((N*A) u) =
        N (A (J v u) - J v (A u)) + fieldJoin S r s (orderedPure (A u) (N v)) := by
      change N (A (J v u)) - J v (N (A u)) = _
      rw [map_sub, hDeriv]
      abel
    rw [hEq]
    calc
      _ ≤ ‖N (A (J v u) - J v (A u))‖ + ‖fieldJoin S r s (orderedPure (A u) (N v))‖ :=
        norm_add_le _ _
      _ ≤ ‖N‖ * (B * ‖u‖ * ‖N v‖) + (‖fieldJoin S r s‖ * (‖A‖ * ‖u‖)) * ‖N v‖ := by
        exact add_le_add
          ((N.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hA u v hu hv) (norm_nonneg _)))
          ((fieldModeDerivation_join_norm S r s _ _).trans (by gcongr; exact A.le_opNorm u))
      _ = _ := by ring
  have hPower (n : ℕ) : Controlled (N^n) := by
    induction n with
    | zero =>
      refine ⟨0, le_rfl, fun u v _ _ => ?_⟩
      simp
    | succ n ih =>
      rw [pow_succ']
      apply hStep _ ih
      intro u hu
      have hr : r ≤ R := by omega
      simpa only [N, map_pow, Polynomial.aeval_X] using
        fieldModePolynomial_low S e he ho hr (Polynomial.X^n) hu
  have hP : Controlled P := by
    change Controlled (Polynomial.aeval N p)
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact hAdd _ _ hp hq
    | monomial n a =>
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact hScale a _ (hPower n)
  simpa only [Controlled, J, fieldModeDerivation_joinRight_apply] using hP

private theorem fieldModeDerivation_number_norm {R s : ℕ} (hs : s ≤ R)
    {v : H.E} (hv : v ∈ orderedLow S s) :
    let T := relativeEntry_wickOccupationColumns S e he ho
    ‖fieldModeNumber T R v‖ ≤ Real.sqrt ((R : ℝ)+1) *
      ∑ i : Fin d, ‖fieldRemove S R (he i) v‖ := by
  intro T
  rw [fieldModeNumber, sum_apply]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [ContinuousLinearMap.comp_apply,
    fieldRemove_middle_adjoint S e he ho R i (orderedLow_mono S hs hv)]
  exact ((relativeEntry_countMiddle T R i (fun _ => 1)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (relativeEntry_countMiddle_norm T R i (fun _ => 1)
      (fun _ => by simp)) (norm_nonneg _))

/-- Applying the profiled middle creator or its adjoint to a join differs
from applying it to the first factor by an error controlled by the mode
removals on the second factor. The same constant works for both. -/
theorem fieldModeDerivation_middle_bound {R r s : ℕ} (hR : r+s ≤ R)
    (cap : ℕ) (j : Fin d) (F : ℕ → ℝ) (hF : ∀ k, cap < k → F k = 0) :
    let T := relativeEntry_wickOccupationColumns S e he ho
    let M := relativeEntry_countMiddle T cap j F
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : H.E, u ∈ orderedLow S r → v ∈ orderedLow S s →
      let D := ∑ i : Fin d, ‖fieldRemove S R (he i) v‖
      (‖M (fieldJoin S r s (orderedPure u v)) -
          fieldJoin S (r+1) s (orderedPure (M u) v)‖ ≤ C * ‖u‖ * D) ∧
      (‖M.adjoint (fieldJoin S r s (orderedPure u v)) -
          fieldJoin S (r+1) s (orderedPure (M.adjoint u) v)‖ ≤ C * ‖u‖ * D) := by
  intro T M
  let N := fieldModeNumber T R
  let p := fieldMiddlePolynomial R F
  let P := Polynomial.aeval N p
  let K := relativeEntry_countMiddle T R j (fun _ => 1)
  let A := fieldRemove S R (he j)
  let J (u v : H.E) := fieldJoin S r s (orderedPure u v)
  let J' (u v : H.E) := fieldJoin S (r+1) s (orderedPure u v)
  let L := Real.sqrt ((R : ℝ)+1)
  let D (v : H.E) := ∑ i : Fin d, ‖fieldRemove S R (he i) v‖
  have hr : r ≤ R := by omega
  have hs : s ≤ R := by omega
  obtain ⟨B, hB, hBound⟩ := fieldModeDerivation_polynomial S e he ho hR p
  let B₁ := ‖K‖ * B * L
  let B₂ := B * ‖A‖ * L + ‖P‖ * ‖fieldJoin S r s‖
  have hB₁ : 0 ≤ B₁ := by dsimp [B₁, L]; positivity
  have hB₂ : 0 ≤ B₂ := by dsimp [B₂, L]; positivity
  refine ⟨max B₁ B₂, hB₁.trans (le_max_left _ _), fun u v hu hv => ?_⟩
  have hProfile {z : H.E} (hz : z ∈ orderedLow S R) :
      M z = K (P z) ∧ M.adjoint z = P (A z) := by
    have h := fieldMiddleLevel_profile_orderedLow S e he ho R cap j F hF hz
    exact ⟨h.1, h.2.trans (congrArg P (fieldRemove_middle_adjoint S e he ho R j hz))⟩
  have huR := orderedLow_mono S hr hu
  have hJoinR : J u v ∈ orderedLow S R := orderedLow_mono S hR (fieldJoin_low S r s _)
  have hPu : P u ∈ orderedLow S r := fieldModePolynomial_low S e he ho hr p hu
  have hAu : A u ∈ orderedLow S r := fieldRemove_low S R (he j) hu
  have hPAu : P (A u) ∈ orderedLow S r := fieldModePolynomial_low S e he ho hr p hAu
  have hN : ‖N v‖ ≤ L * D v := fieldModeDerivation_number_norm S e he ho hs hv
  have hD : 0 ≤ D v := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hAv : ‖A v‖ ≤ D v := Finset.single_le_sum (f := fun i => ‖fieldRemove S R (he i) v‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  change (‖M (J u v) - J' (M u) v‖ ≤ max B₁ B₂ * ‖u‖ * D v) ∧
    (‖M.adjoint (J u v) - J' (M.adjoint u) v‖ ≤ max B₁ B₂ * ‖u‖ * D v)
  constructor
  · have hC : K (J (P u) v) = J' (K (P u)) v :=
      fieldModeDerivation_creator_join S e he ho hR j hPu hv
    rw [(hProfile hJoinR).1, (hProfile huR).1, ← hC, ← map_sub]
    calc
      _ ≤ ‖K‖ * ‖P (J u v) - J (P u) v‖ := K.le_opNorm _
      _ ≤ ‖K‖ * (B * ‖u‖ * (L * D v)) := by
        exact mul_le_mul_of_nonneg_left
          ((hBound u v hu hv).trans (mul_le_mul_of_nonneg_left hN (by positivity))) (norm_nonneg _)
      _ = B₁ * ‖u‖ * D v := by dsimp only [B₁]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) hD
  · have hCut : J' (P (A u)) v = J (P (A u)) v :=
      fieldJoin_eq_of_low S (orderedLow_mono S (Nat.le_succ r) hPAu) hv hPAu hv
    have hRemove : A (J u v) = J (A u) v + J u (A v) :=
      fieldRemove_join S (he j) hu hv hR
    have hEq : M.adjoint (J u v) - J' (M.adjoint u) v =
        (P (J (A u) v) - J (P (A u)) v) + P (J u (A v)) := by
      rw [(hProfile hJoinR).2, (hProfile huR).2, hCut, hRemove, map_add]
      abel
    rw [hEq]
    calc
      _ ≤ ‖P (J (A u) v) - J (P (A u)) v‖ + ‖P (J u (A v))‖ := norm_add_le _ _
      _ ≤ B * (‖A‖ * ‖u‖) * (L * D v) + ‖P‖ * (‖fieldJoin S r s‖ * ‖u‖ * D v) := by
        refine add_le_add ((hBound (A u) v hAu hv).trans ?_)
          ((P.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
        · gcongr
          exact A.le_opNorm u
        · exact (fieldModeDerivation_join_norm S r s u (A v)).trans
            (mul_le_mul_of_nonneg_left hAv (by positivity))
      _ = B₂ * ‖u‖ * D v := by dsimp only [B₂]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) hD

end QG.Scalar.Scattering
