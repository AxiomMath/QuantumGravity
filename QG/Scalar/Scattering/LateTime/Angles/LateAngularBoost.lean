import QG.Scalar.Scattering.PhaseSpace.PairRestMeasure
import QG.Scalar.Scattering.PhaseSpace.PairSpectralMeasure

/-! Transport of the laboratory phase and its tangent bound to the rest sphere. -/

noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

/-- The linear part of either boosted leg, with the sign of the first leg. -/
private def boostTangentMap (E M : ℝ) (R : Space3) : Space3 →ₗ[ℝ] Space3 where
  toFun z := (M / 2) • z + (⟪R,z⟫_ℝ / (2 * (E + M))) • R
  map_add' z u := by
    simp only [smul_add, inner_add_right, add_div, add_smul]
    abel
  map_smul' c z := by
    simp only [RingHom.id_apply, real_inner_smul_right, smul_add, smul_smul]
    rw [mul_comm (M / 2) c, mul_div_assoc]

private theorem boostTangentMap_apply (E M : ℝ) (R z : Space3) :
    boostTangentMap E M R z = (M / 2) • z + (⟪R,z⟫_ℝ / (2 * (E + M))) • R :=
  rfl

theorem late_angular_boost {P : Four} (hP : P ∈ futureCone) (he : P.1 ≤ 1)
    (x : Angle) (g : Space3) :
    let p := boostedRestPair P x
    let a := unitDirection (p 0) - unitDirection (p 1)
    ∃ v : Space3, ‖v‖ ≤ ‖g‖ ∧
      invariantMass P ^ 2 * (‖a‖^2 * ‖g‖^2 - ⟪a,g⟫_ℝ^2) ≤
        16 * (‖v‖^2 - ⟪v,x.val⟫_ℝ^2) ∧
      ∀ y : Angle, let q := boostedRestPair P y
        ‖q 0 - p 0‖ ≤ ‖y.val - x.val‖ ∧ q 1 - p 1 = -(q 0 - p 0) ∧
          ⟪g,q 0 - p 0⟫_ℝ = ⟪v,y.val - x.val⟫_ℝ := by
  let E := P.1
  let R := P.2
  let M := invariantMass P
  let T := boostTangentMap E M R
  change ‖R‖ < E at hP
  have hE : 0 < E := (norm_nonneg R).trans_lt hP
  have hM : 0 < M := invariantMass_pos_of_future P hP
  have hD : 0 < E + M := add_pos hE hM
  have hD₂ : 0 < 2 * (E + M) := by positivity
  have hM₂ : M^2 = E^2 - ‖R‖^2 := invariantMass_sq_of_future P hP
  have hR : ‖R‖^2 / (2 * (E + M)) = (E - M) / 2 := by
    apply (div_eq_iff hD₂.ne').2
    nlinarith only [hM₂]
  have hT (z : Space3) : T z = (M / 2) • z + (⟪R,z⟫_ℝ / (2 * (E + M))) • R :=
    boostTangentMap_apply E M R z
  have hsym (z u : Space3) : ⟪T z,u⟫_ℝ = ⟪z,T u⟫_ℝ := by
    rw [hT z, hT u, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm z R]
    ring
  have hupper (z : Space3) : ‖T z‖ ≤ (E / 2) * ‖z‖ := by
    rw [hT]
    calc
      _ ≤ ‖(M / 2) • z‖ + ‖(⟪R,z⟫_ℝ / (2 * (E + M))) • R‖ :=
        norm_add_le _ _
      _ ≤ (M / 2) * ‖z‖ + (‖R‖ * ‖z‖ / (2 * (E + M))) * ‖R‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (half_pos hM).le,
          Real.norm_eq_abs, abs_div, abs_of_pos hD₂]
        exact add_le_add_right (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (abs_real_inner_le_norm R z) hD₂.le)
          (norm_nonneg R)) _
      _ = (M / 2) * ‖z‖ + (‖R‖^2 / (2 * (E + M))) * ‖z‖ := by ring
      _ = (E / 2) * ‖z‖ := by rw [hR]; ring
  have hlower (z : Space3) : (M / 2) * ‖z‖ ≤ ‖T z‖ := by
    by_cases hz : z = 0
    · simp [hz]
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
    calc
      _ ≤ ⟪T z,z⟫_ℝ := by
        rw [hT, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq]
        have h : 0 ≤ ⟪R,z⟫_ℝ / (2 * (E + M)) * ⟪R,z⟫_ℝ := by
          rw [div_mul_eq_mul_div, ← _root_.sq]
          exact div_nonneg (sq_nonneg _) hD₂.le
        linarith only [h]
      _ ≤ _ := real_inner_le_norm _ _
  have hcontract (z : Space3) : ‖T z‖ ≤ ‖z‖ := by
    refine (hupper z).trans ?_
    have h : E / 2 ≤ 1 := by
      change E ≤ 1 at he
      linarith
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h (norm_nonneg z)

  -- Applying the map twice reduces to its scalar and radial parts.
  have hTR : T R = (E / 2) • R := by
    rw [hT, real_inner_self_eq_norm_sq, hR, ← add_smul]
    congr 1
    ring
  have hTT (z : Space3) : T (T z) = (M^2 / 4) • z + (⟪R,z⟫_ℝ / 4) • R := by
    have hInner : ⟪R,T z⟫_ℝ = (E / 2) * ⟪R,z⟫_ℝ := by
      rw [← hsym, hTR, real_inner_smul_left]
    rw [hT (T z), hInner, hT z, smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]
    congr 2
    · ring
    · field_simp [hD.ne']
      ring

  have hAngle (y : Angle) : ‖y.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using y.property
  have hleg₀ (y : Angle) : boostedRestPair P y 0 = (1 / 2 : ℝ) • R + T y.val := by
    change (M / 2) • y.val +
        ((‖(M / 2) • y.val‖ + ⟪R,(M / 2) • y.val⟫_ℝ / (E + M)) / M) • R = _
    rw [norm_smul, Real.norm_of_nonneg (half_pos hM).le, hAngle, mul_one,
      real_inner_smul_right, hT]
    have hc : (M / 2 + (M / 2 * ⟪R,y.val⟫_ℝ) / (E + M)) / M =
        1 / 2 + ⟪R,y.val⟫_ℝ / (2 * (E + M)) := by
      field_simp [hM.ne', hD.ne']
    rw [hc, add_smul]
    abel
  have htotalVec (y : Angle) : boostedRestPair P y 0 + boostedRestPair P y 1 = R := by
    simpa only [total, nullVec, Fin.sum_univ_two, Prod.snd_add]
      using congrArg Prod.snd (total_boostedRestPair P hP y)
  have hleg₁ (y : Angle) : boostedRestPair P y 1 = (1 / 2 : ℝ) • R - T y.val := by
    rw [eq_sub_of_add_eq' (htotalVec y), hleg₀, sub_add_eq_sub_sub]
    have hhalf : R - (1 / 2 : ℝ) • R = (1 / 2 : ℝ) • R := by
      calc
        _ = (1 : ℝ) • R - (1 / 2 : ℝ) • R := by rw [one_smul]
        _ = _ := by rw [← sub_smul]; norm_num
    rw [hhalf]

  let p := boostedRestPair P x
  let a := unitDirection (p 0) - unitDirection (p 1)
  have hn₀ : ‖p 0‖ = (E + ⟪R,x.val⟫_ℝ) / 2 := by
    change ‖(boostTo P (nullVec ((M / 2) • x.val))).2‖ = _
    rw [← boostTo_null_energy P hP]
    change (E * ‖(M / 2) • x.val‖ + ⟪R,(M / 2) • x.val⟫_ℝ) / M = _
    rw [norm_smul, Real.norm_of_nonneg (half_pos hM).le, hAngle, mul_one,
      real_inner_smul_right]
    field_simp [hM.ne']
  have hn₁ : ‖p 1‖ = (E - ⟪R,x.val⟫_ℝ) / 2 := by
    have ht : ‖p 0‖ + ‖p 1‖ = E := by
      simpa only [p, total, nullVec, Fin.sum_univ_two, Prod.fst_add]
        using congrArg Prod.fst (total_boostedRestPair P hP x)
    linarith only [ht, hn₀]
  have hnpos (j : Fin 2) : 0 < ‖p j‖ :=
    norm_pos_iff.mpr ((massShell_boostedRestPair P hP x).1 j)
  have hTp₀ : T (p 0) = (‖p 0‖ / 2) • R + (M^2 / 4) • x.val := by
    rw [hn₀, show p 0 = _ from hleg₀ x, map_add, map_smul, hTR, hTT, smul_smul,
      ← add_assoc, add_right_comm, ← add_smul]
    congr 2
    ring
  have hTp₁ : T (p 1) = (‖p 1‖ / 2) • R - (M^2 / 4) • x.val := by
    rw [hn₁, show p 1 = _ from hleg₁ x, map_sub, map_smul, hTR, hTT, smul_smul,
      sub_add_eq_sub_sub, sub_right_comm, ← sub_smul]
    congr 2
    ring
  let lambda := (M^2 / 4) * (‖p 0‖⁻¹ + ‖p 1‖⁻¹)
  have hLambda : 0 < lambda := by
    exact mul_pos (div_pos (pow_pos hM 2) (by norm_num))
      (add_pos (inv_pos.mpr (hnpos 0)) (inv_pos.mpr (hnpos 1)))
  have hTa : T a = lambda • x.val := by
    have hc (j : Fin 2) : ‖p j‖⁻¹ * (‖p j‖ / 2) = 1 / 2 := by
      field_simp [(hnpos j).ne']
    simp only [a, unitDirection, map_sub, map_smul, hTp₀, hTp₁, smul_add, smul_sub,
      smul_smul, hc]
    rw [show lambda = ‖p 0‖⁻¹ * (M^2 / 4) + ‖p 1‖⁻¹ * (M^2 / 4) by dsimp [lambda]; ring,
      add_smul]
    abel
  have ha : ‖a‖ ≤ 2 := by
    have hu (j : Fin 2) : ‖unitDirection (p j)‖ = 1 := by
      rw [unitDirection, norm_smul, Real.norm_of_nonneg (inv_pos.mpr (hnpos j)).le,
        inv_mul_cancel₀ (hnpos j).ne']
    exact (norm_sub_le _ _).trans_eq (by rw [hu, hu]; norm_num)

  -- Subtract the laboratory direction that the map sends to the sphere normal.
  let v := T g
  let s := ⟪v,x.val⟫_ℝ
  let r := s / lambda
  let w := g - r • a
  have hTw : T w = v - s • x.val := by
    have hr : r * lambda = s := div_mul_cancel₀ s hLambda.ne'
    simp only [w, map_sub, map_smul, hTa, smul_smul, hr, v]
  have hproj : ‖T w‖^2 = ‖v‖^2 - s^2 := by
    rw [hTw, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, hAngle]
    change ‖v‖ ^ 2 - 2 * (s * s) + s ^ 2 * 1 ^ 2 = ‖v‖ ^ 2 - s ^ 2
    ring
  have hgram : ‖a‖^2 * ‖g‖^2 - ⟪a,g⟫_ℝ^2 ≤ ‖a‖^2 * ‖w‖^2 := by
    have h : ‖a‖^2 * ‖w‖^2 =
        (‖a‖^2 * ‖g‖^2 - ⟪a,g⟫_ℝ^2) + (r * ‖a‖^2 - ⟪a,g⟫_ℝ)^2 := by
      rw [show w = g - r • a from rfl, norm_sub_sq_real g (r • a), real_inner_smul_right,
        real_inner_comm g a, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [h]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hsq : ((M / 2) * ‖w‖)^2 ≤ ‖T w‖^2 :=
    pow_le_pow_left₀ (mul_nonneg (half_pos hM).le (norm_nonneg w)) (hlower w) 2
  have htan : M^2 * (‖a‖^2 * ‖g‖^2 - ⟪a,g⟫_ℝ^2) ≤ 16 * (‖v‖^2 - s^2) := by
    calc
      _ ≤ M^2 * (‖a‖^2 * ‖w‖^2) := mul_le_mul_of_nonneg_left hgram (sq_nonneg M)
      _ ≤ M^2 * (4 * ‖w‖^2) := by
        have ha₂ : ‖a‖^2 ≤ 4 := by
          simpa only [show (2 : ℝ)^2 = 4 by norm_num]
            using pow_le_pow_left₀ (norm_nonneg a) ha 2
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ha₂ (sq_nonneg _)) (sq_nonneg _)
      _ = 16 * ((M / 2) * ‖w‖)^2 := by ring
      _ ≤ 16 * ‖T w‖^2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ = _ := by rw [hproj]
  refine ⟨v, hcontract g, htan, ?_⟩
  intro y
  dsimp only
  have hinc : boostedRestPair P y 0 - p 0 = T (y.val - x.val) := by
    rw [hleg₀ y, show p 0 = _ from hleg₀ x, map_sub]
    abel
  refine ⟨?_, ?_, ?_⟩
  · change ‖boostedRestPair P y 0 - p 0‖ ≤ _
    rw [hinc]
    exact hcontract _
  · change boostedRestPair P y 1 - p 1 = -(boostedRestPair P y 0 - p 0)
    rw [hinc, hleg₁ y, show p 1 = _ from hleg₁ x, map_sub]
    abel
  · change ⟪g,boostedRestPair P y 0 - p 0⟫_ℝ = _
    rw [hinc]
    exact (hsym g _).symm

end QG.Scalar.Scattering
