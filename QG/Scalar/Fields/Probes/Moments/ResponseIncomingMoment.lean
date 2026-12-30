import QG.Scalar.Fields.Probes.Moments.ResponseWeightedSuffix

/-! One-sided quadratic removal on the actual Fock sector representation. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel QG.Boson QG.Boson.Removal
open private responseActive responseActive_weight response_active_majorant responseEdgeFactor_nonneg
  responseMomentPower_pos responseMomentPower_measurable
  from QG.Scalar.Fields.Probes.Moments.ResponseWeightedNormal
open private J_join from QG.Boson.Removal.Ratio
open private response_moment_ne_zero from QG.Scalar.Fields.Probes.Moments.ResponseWeightedSuffix

/-- All the removal weight is placed on the joined incoming modes. -/
private def responseIncomingKernel {d e : ℕ} (K : Modes d × Modes e → ℂ) :
    Removal.Kernel d e :=
  fun _ p => K p.1 / (responseMomentPower 2 (join p.1.2 p.2) : ℂ)

private theorem response_momentPower_mul {n : ℕ} (d e : ℕ) (x : Modes n) :
    responseMomentPower d x * responseMomentPower e x = responseMomentPower (d + e) x := by
  have hJ : 0 ≤ J responseRemovalLeg x :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => responseRemovalLeg_nonneg _)
  rw [responseMomentPower, responseMomentPower, responseMomentPower, pow_add,
    Real.sqrt_mul (pow_nonneg hJ d)]

private theorem response_incoming_bounded {H : Hilbert} (S : Sectors H) {d e : ℕ}
    (h : d + e = 2) {K : Modes d × Modes e → ℂ}
    (hK : AEStronglyMeasurable K ((dm d).prod (dm e)))
    (hSupport : ∀ p, K p ≠ 0 → (∀ i, ‖p.1.1 i‖ ≤ 2) ∧ (∀ i, ‖p.2.1 i‖ ≤ 2))
    (hW : MemLp (responseWeightedModes K) 2 ((dm d).prod (dm e))) :
    ∃ T : Op H, ‖T‖ ≤ 9 * responseEdgeFactor ^ 2 *
        Real.sqrt (∫ p, ‖responseWeightedModes K p‖ ^ 2 ∂(dm d).prod (dm e)) ∧
      ∀ v y, ⟪v, T y⟫_ℂ = Removal.form S (responseIncomingKernel K) v y := by
  let D := fun p => ((responseEdgeFactor ^ (d + e) : ℝ) : ℂ) * responseWeightedModes K p
  have c₀ : 0 ≤ responseEdgeFactor ^ (d + e) := pow_nonneg responseEdgeFactor_nonneg _
  have hD : MemLp D 2 ((dm d).prod (dm e)) := hW.const_mul _
  have hM (n : ℕ) : AEStronglyMeasurable (responseIncomingKernel K n)
      (((dm d).prod (dm e)).prod (dm n)) := by
    have hj : Measurable (fun p : (Modes d × Modes e) × Modes n => join p.1.2 p.2) :=
      (join_preserving e n).measurable.comp (measurable_fst.snd.prodMk measurable_snd)
    have hm : Measurable (fun p : (Modes d × Modes e) × Modes n =>
        (responseMomentPower 2 (join p.1.2 p.2) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp ((responseMomentPower_measurable 2).comp hj)
    exact (hK.comp_fst.aemeasurable.div hm.aemeasurable).aestronglyMeasurable
  have hb (n : ℕ) : ∀ᵐ p ∂((dm d).prod (dm e)).prod (dm n),
      ‖responseIncomingKernel K n p‖ ≤
        ‖D p.1‖ * weight responseRemovalLeg p.1.1 p.2 * weight responseRemovalLeg p.1.2 p.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (response_active_majorant hSupport)] with p hp
    let j := responseMomentPower 2 (join p.1.2 p.2)
    let jd := responseMomentPower d p.2
    let je := responseMomentPower e p.2
    have hj : 0 < j := responseMomentPower_pos _ _
    have hd : 0 < jd := responseMomentPower_pos _ _
    have he : 0 < je := responseMomentPower_pos _ _
    have hj' : jd * je ≤ j := by
      rw [response_momentPower_mul, h]
      change responseMomentPower 2 p.2 ≤ responseMomentPower 2 (join p.1.2 p.2)
      unfold responseMomentPower
      apply Real.sqrt_le_sqrt
      apply pow_le_pow_left₀
        (add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => responseRemovalLeg_nonneg _))
      rw [J_join]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => responseRemovalLeg_nonneg _)
    change ‖K p.1 / (j : ℂ)‖ ≤ _
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hj.le,
      ← responseActive_weight, ← responseActive_weight]
    change ‖K p.1‖ / j ≤ ‖D p.1‖ *
      (responseActive p.1.1 / jd) * (responseActive p.1.2 / je)
    calc
      _ ≤ ‖K p.1‖ / (jd * je) :=
        div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos hd he) hj'
      _ ≤ (‖D p.1‖ * responseActive p.1.1 * responseActive p.1.2) / (jd * je) :=
        div_le_div_of_nonneg_right hp (by positivity)
      _ = _ := by ring
  obtain ⟨T, hT, heq⟩ := bounded_form S (show d ≤ 2 by omega) (show e ≤ 2 by omega)
    responseRemovalLeg_nonneg responseRemovalLeg_measurable hD hM hb
  refine ⟨T, hT.trans_eq ?_, heq⟩
  have hn (p : Modes d × Modes e) : ‖D p‖ ^ 2 =
      (responseEdgeFactor ^ (d + e)) ^ 2 * ‖responseWeightedModes K p‖ ^ 2 := by
    unfold D
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg c₀, mul_pow]
  simp_rw [hn]
  rw [integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq c₀, h]
  ring

private theorem response_incoming_pair {H : Hilbert} (S : Sectors H) {d e : ℕ}
    (K : Modes d × Modes e → ℂ) {w y : H.E} (hw : ResponseMomentGraph S 2 w y) (v : H.E) :
    Removal.form S (responseIncomingKernel K) v y = Removal.normal S K v w := by
  unfold Removal.form Removal.normal
  apply tsum_congr
  intro n
  have he : ∀ᵐ p ∂(dm e).prod (dm n),
      raw (S.wave (e + n) y) p.1 p.2 = (responseMomentPower 2 (join p.1 p.2) : ℂ) *
        raw (S.wave (e + n) w) p.1 p.2 := by
    filter_upwards [ae_join (d := e) (n := n) (hw (e + n))] with p hp
    simp only [raw, hp, Pi.smul_apply, smul_eq_mul]
    change _ * ((responseMomentPower 2 (join p.1 p.2) : ℂ) * _) = _
    ring
  apply integral_congr_ae
  filter_upwards [
    (triple_snd_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).ae he] with p hp
  simp only [responseIncomingKernel, hp, entry]
  field_simp [response_moment_ne_zero 2 (join p.1.2 p.2)]

/-- A supported quadratic normal form has an unweighted Hilbert output
    controlled by the first clipped moment of its input alone. -/
theorem response_normal_incoming_moment {H : Hilbert} (S : Sectors H) {d e : ℕ}
    (h : d + e = 2) {K : Modes d × Modes e → ℂ}
    (hK : AEStronglyMeasurable K ((dm d).prod (dm e)))
    (hSupport : ∀ p, K p ≠ 0 → (∀ i, ‖p.1.1 i‖ ≤ 2) ∧ (∀ i, ‖p.2.1 i‖ ≤ 2))
    (hW : MemLp (responseWeightedModes K) 2 ((dm d).prod (dm e))) :
    ∃ T : Op H, ‖T‖ ≤ 9 * responseEdgeFactor ^ 2 *
        Real.sqrt (∫ p, ‖responseWeightedModes K p‖ ^ 2 ∂(dm d).prod (dm e)) ∧
      ∀ {w y}, ResponseMomentGraph S 2 w y → ∀ v, ⟪v, T y⟫_ℂ = Removal.normal S K v w := by
  obtain ⟨T, hT, hPair⟩ := response_incoming_bounded S h hK hSupport hW
  exact ⟨T, hT, fun hw v => (hPair v _).trans (response_incoming_pair S K hw v)⟩

end QG.Scalar.Fields
