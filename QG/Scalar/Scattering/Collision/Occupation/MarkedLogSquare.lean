import QG.Scalar.Scattering.Collision.Occupation.MarkedLogSlotBound
import QG.Scalar.Scattering.Collision.Occupation.MarkedRestPointwiseSquare

/-! Sharp squared integration of the differentiated marked rest slots. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

private theorem unit_total_future : ((1 : ℝ), (0 : Space3)) ∈ futureCone := by
  change ‖(0 : Space3)‖ < 1
  simp

private theorem restSoftEnergy_unit (k : Space3) : restSoftEnergy (1, 0) k = ‖k‖ := by
  simp [restSoftEnergy, minkowski, nullVec, invariantMass_rest]

private theorem lintegral_softBand_unit_rest {lo hi B : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi)
    (hB : 0 ≤ B) (a : Fin 3) :
    (∫⁻ q : RestShapes 1, ENNReal.ofReal
      ((if ‖q.val a‖ ∈ Icc lo hi then B / ‖q.val a‖ else 0)^2) ∂restShapeVolume 1) ≤
      (ENNReal.ofReal (B^2) * phaseTwo univ) *
        (solid univ * ENNReal.ofReal (Real.log (hi / lo) / ((2 * Real.pi)^3 * 2))) := by
  let K (k : Space3) : ℝ := if ‖k‖ ∈ Icc lo hi then B / ‖k‖ else 0
  have hK : Measurable K :=
    (measurable_const.div measurable_norm).ite (measurable_norm measurableSet_Icc) measurable_const
  have hK₀ : ∀ k, 0 ≤ K k := by
    intro k
    unfold K
    split
    · exact div_nonneg hB (norm_nonneg _)
    · exact le_rfl
  let F (q : Shell 3) := ENNReal.ofReal ((K (q 2))^2)
  let F' (q : Shell 3) := ENNReal.ofReal ((K (q a))^2)
  have hF : Measurable F := ((hK.comp (measurable_pi_apply 2)).pow_const 2).ennreal_ofReal
  have hF' : Measurable F' := ((hK.comp (measurable_pi_apply a)).pow_const 2).ennreal_ofReal
  change (∫⁻ q : RestShapes 1, F' q.val ∂restShapeVolume 1) ≤ _
  rw [lintegral_restShapeVolume 1 hF']
  have he : (∫⁻ q, F' q ∂occupationRestMeasure 1) = ∫⁻ q, F q ∂occupationRestMeasure 1 := by
    calc
      _ = ∫⁻ q, F (q ∘ markedOutputPermutation a) ∂occupationRestMeasure 1 := by
        refine lintegral_congr fun q => ?_
        change ENNReal.ofReal ((K (q a))^2) =
          ENNReal.ofReal ((K (q ((markedOutputPermutation a) 2)))^2)
        rw [markedOutputPermutation_two]
      _ = _ := lintegral_occupationRestMeasure_comp_perm (n := 1) (markedOutputPermutation a) hF
  rw [he, occupationRestMeasure, lintegral_occupationFibreMeasure_one (1,0) hF]
  have hb := lintegral_restSoftBand_bound (P := (1, 0)) unit_total_future hlo hhi hB
    (fun k _ => (K k : ℂ))
    (fun k _ _ hl hu => by
      rw [Complex.norm_real, Real.norm_of_nonneg (hK₀ k), restSoftEnergy_unit]
      rw [restSoftEnergy_unit] at hl hu
      exact le_of_eq (ite_eq_left ⟨hl, hu⟩))
    (fun k _ _ hn => by
      rw [restSoftEnergy_unit] at hn
      change ((if ‖k‖ ∈ Icc lo hi then B / ‖k‖ else 0 : ℝ) : ℂ) = 0
      rw [ite_eq_right hn, Complex.ofReal_zero])
  refine le_trans (le_of_eq ?_) hb
  refine lintegral_congr fun k => lintegral_congr fun u => ?_
  change ENNReal.ofReal (legMeasure k) * ENNReal.ofReal ((K k)^2) =
    ENNReal.ofReal (legMeasure k * ‖(K k : ℂ)‖^2)
  rw [Complex.norm_real, Real.norm_of_nonneg (hK₀ k),
    ENNReal.ofReal_mul (show 0 ≤ legMeasure k by unfold legMeasure; positivity)]

private def unitPair (u : Angle) : RestShapes 0 :=
  ⟨boostedRestPair (1, 0) u, total_boostedRestPair _ unit_total_future u⟩

/-- Each marked slot in the physical rest column obeys the sharp squared
coarea bound at any log-radial derivative order. The integrand uses the
actual (m)-normalized coefficient and the exact unit-rest shape measure. -/
theorem exists_lintegral_iteratedDeriv_markedRestSlot_bound (A : CollisionData) (c : Constants)
    (k : ℕ) (hA : A.Rs ≤ 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ b : ℕ, ∀ (a : Fin 3) (i : Spins 2) (j : Spins 3) (m : ℝ),
      0 < m → c.vertex * m < 1 →
      let z := c.vertex * m
      (∫⁻ u : Angle, ∫⁻ q : RestShapes 1, ENNReal.ofReal
        (‖iteratedDeriv k (fun h : ℝ =>
          (m * Real.exp h) • addedMarkSlot A c ((m * Real.exp h) • (unitPair u).val)
            ((m * Real.exp h) • q.val) a i j) 0‖^2) ∂restShapeVolume 1 ∂phaseTwo) ≤
        addedMarkSquareBound (C * m^3 * (1 + Real.log (1/z))^b) z := by
  obtain ⟨C, hC, b, hslot⟩ := exists_bound_iteratedDeriv_markedRestSlot A c k hA
  refine ⟨C, hC, b, ?_⟩
  intro a i j m hm hz₁ z
  let B := C * m^3 * (1 + Real.log (1/z))^b
  have hz : 0 < z := mul_pos (vertex_pos c) hm
  have hB : 0 ≤ B := by
    have hℓ := Real.log_nonneg ((le_div_iff₀ hz).2 (by simpa only [one_mul] using hz₁.le))
    unfold B
    positivity
  have hhi : z^6 ≤ z^4 := pow_le_pow_of_le_one hz.le hz₁.le (by decide)
  have hlog : Real.log (z^4 / z^6) = 2 * |Real.log z| := by
    have he : z^4 / z^6 = (z^2)⁻¹ := by field_simp [hz.ne']
    rw [he, Real.log_inv, Real.log_pow, abs_of_neg (Real.log_neg hz hz₁)]
    ring
  calc
    _ ≤ ∫⁻ _ : Angle, ∫⁻ q : RestShapes 1, ENNReal.ofReal
        ((if ‖q.val a‖ ∈ Icc (z^6) (z^4) then B / ‖q.val a‖ else 0)^2) ∂restShapeVolume 1 ∂phaseTwo := by
      refine lintegral_mono fun u => lintegral_mono fun q => ENNReal.ofReal_le_ofReal ?_
      have h := hslot (unitPair u) q a i j m hm hz₁
      dsimp only at h
      have hnonneg : (0 : ℝ) ≤ if ‖q.val a‖ ∈ Icc (z^6) (z^4) then B / ‖q.val a‖ else 0 := by
        split
        · exact div_nonneg hB (norm_nonneg _)
        · exact le_rfl
      exact (sq_le_sq₀ (norm_nonneg _) hnonneg).mpr h
    _ ≤ ∫⁻ _ : Angle, (ENNReal.ofReal (B^2) * phaseTwo univ) *
        (solid univ * ENNReal.ofReal (Real.log (z^4 / z^6) / ((2 * Real.pi)^3 * 2))) ∂phaseTwo :=
      lintegral_mono fun _ => lintegral_softBand_unit_rest (pow_pos hz _) hhi hB a
    _ = _ := by
      simp only [lintegral_const, hlog, addedMarkSquareBound, B, pow_two]
      ac_rfl

end QG.Scalar.Scattering
