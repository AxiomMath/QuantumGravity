import QG.Scalar.Scattering.Collision.Occupation.MarkedRestSquare
import QG.Scalar.Scattering.PhaseSpace.Invariance

/-! Output permutations preserve the exact fixed-total three-leg measure. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

private theorem lintegral_occupationSpectralMeasure_comp_perm {n : ℕ}
    (σ : Equiv.Perm (Fin (2+n))) {F : Shell (2+n) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ q, F (q ∘ σ) ∂occupationSpectralMeasure n) =
      ∫⁻ q, F q ∂occupationSpectralMeasure n := by
  let W (q : Shell (2+n)) := ENNReal.ofReal ((2 * Real.pi)^4 * onShell q)
  have hW : Measurable W := by unfold W onShell legMeasure; fun_prop
  have hσ := Boson.shell_perm_preserving σ
  change (∫⁻ q, (F ∘ fun k => k ∘ σ) q ∂volume.withDensity W) = ∫⁻ q, F q ∂volume.withDensity W
  rw [lintegral_withDensity_eq_lintegral_mul _ hW (hF.comp hσ.measurable),
    lintegral_withDensity_eq_lintegral_mul _ hW hF]
  exact (lintegral_congr (fun q => show W q * F (q ∘ σ) = W (q ∘ σ) * F (q ∘ σ) by
    rw [show W (q ∘ σ) = W q by dsimp only [W]; rw [onShell_perm]])).trans
    (hσ.lintegral_comp (hW.mul hF))

private theorem measurable_rawRestShape (n : ℕ) : Measurable (restShape (n := n)) := by
  unfold restShape rest boostTo invariantMass total minkowski nullVec
  fun_prop

private theorem lintegral_occupationSpectralMeasure_local_rest (n : ℕ)
    {S : Set Four} (hS : MeasurableSet S) {F : Shell (2+n) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ q in total ⁻¹' S, F (restShape q) ∂occupationSpectralMeasure n) =
      restTotalMeasure n S * ∫⁻ q, F q ∂occupationRestMeasure n := by
  let T := (total (n := 2+n)) ⁻¹' S
  have ht : Measurable (total (n := 2+n)) := by unfold total nullVec; fun_prop
  let G (q : Shell (2+n)) := T.indicator (F ∘ restShape) q
  have hg : Measurable G := (hF.comp (measurable_rawRestShape _)).indicator (ht hS)
  change (∫⁻ q in T, (F ∘ restShape) q ∂occupationSpectralMeasure n) = _
  rw [← lintegral_indicator (ht hS), occupationSpectralMeasure_eq_map_rest]
  change (∫⁻ q, G q ∂Measure.map restShellAt ((restTotalMeasure n).prod (restShapeVolume n))) = _
  rw [lintegral_map hg (measurable_restShellAt n)]
  change (∫⁻ z, (G ∘ restShellAt) z ∂(restTotalMeasure n).prod (restShapeVolume n)) = _
  rw [lintegral_prod _ (hg.comp (measurable_restShellAt n)).aemeasurable,
    ← lintegral_restShapeVolume n hF]
  let C := ∫⁻ q : RestShapes n, F q.val ∂restShapeVolume n
  have hc : (∫⁻ P, S.indicator (fun _ => C) P ∂restTotalMeasure n) = restTotalMeasure n S * C := by
    rw [lintegral_indicator hS, lintegral_const, Measure.restrict_apply_univ, mul_comm]
  change _ = restTotalMeasure n S * C
  rw [← hc]
  have hμ : ∀ᵐ P ∂restTotalMeasure n, P ∈ futureCone :=
    (withDensity_absolutelyContinuous (volume.restrict futureCone) (restFibreWeight n)).ae_le
      (ae_restrict_mem isOpen_futureCone.measurableSet)
  apply lintegral_congr_ae
  filter_upwards [hμ] with P hP
  have htotal (q : RestShapes n) : total (restShellAt (P, q)) = P := total_restShellAt hP
  have hshape (q : RestShapes n) : restShape (restShellAt (P, q)) = q.val :=
    restShape_shellAt q.val (restShapes_total q) P hP
  by_cases hPS : P ∈ S
  · rw [indicator_of_mem hPS]
    apply lintegral_congr
    intro q
    have hq : restShellAt (P, q) ∈ T := by
      rw [show restShellAt (P, q) ∈ T ↔ total (restShellAt (P, q)) ∈ S from Iff.rfl, htotal]
      exact hPS
    simp only [G, Function.comp_apply, indicator_of_mem hq, hshape]
  · rw [indicator_of_notMem hPS, ← lintegral_zero (μ := restShapeVolume n)]
    apply lintegral_congr
    intro q
    have hq : restShellAt (P, q) ∉ T := by
      rw [show restShellAt (P, q) ∈ T ↔ total (restShellAt (P, q)) ∈ S from Iff.rfl, htotal]
      exact hPS
    exact indicator_of_notMem hq _

private theorem exists_pos_finite_restTotal (n : ℕ) :
    ∃ S : Set Four, MeasurableSet S ∧ restTotalMeasure n S ≠ 0 ∧ restTotalMeasure n S ≠ ⊤ := by
  let μ := restTotalMeasure n
  have hf : (volume : Measure Four) futureCone ≠ 0 := by
    refine ((isOpen_futureCone.measure_pos volume ?_)).ne'
    exact ⟨((1 : ℝ), (0 : Space3)), by change ‖(0 : Space3)‖ < 1; simp⟩
  have hμ : μ univ ≠ 0 := by
    intro h
    have hz := (withDensity_eq_zero_iff (measurable_restFibreWeight n).aemeasurable).1
      (show (volume.restrict futureCone).withDensity (restFibreWeight n) = 0 from Measure.measure_univ_eq_zero.mp h)
    have he : ∀ᵐ P ∂(volume : Measure Four).restrict futureCone, False := by
      filter_upwards [hz, ae_restrict_mem isOpen_futureCone.measurableSet] with P hP hF
      exact (show restFibreWeight n P ≠ 0 from ENNReal.ofReal_ne_zero_iff.mpr
        (pow_pos (invariantMass_pos_of_future P hF) _)) hP
    rw [ae_iff] at he
    exact hf (by simpa only [not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] using he)
  obtain ⟨i, hi⟩ := (Measure.exists_measure_inter_spanningSets_pos (μ := μ) univ).mpr
    (pos_iff_ne_zero.mpr hμ)
  exact ⟨spanningSets μ i, measurableSet_spanningSets μ i,
    (by simpa only [univ_inter] using hi.ne'), (measure_spanningSets_lt_top μ i).ne⟩

/-- The canonical unit-rest shape measure, viewed on the ambient shell,
preserves all label permutations. -/
theorem lintegral_occupationRestMeasure_comp_perm {n : ℕ}
    (σ : Equiv.Perm (Fin (2+n))) {F : Shell (2+n) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ q, F (q ∘ σ) ∂occupationRestMeasure n) =
      ∫⁻ q, F q ∂occupationRestMeasure n := by
  obtain ⟨S, hS, hS₀, hS₁⟩ := exists_pos_finite_restTotal n
  let T := (total (n := 2+n)) ⁻¹' S
  have ht : Measurable (total (n := 2+n)) := by unfold total nullVec; fun_prop
  have hm : MeasurableSet T := ht hS
  let H (q : Shell (2+n)) := T.indicator (F ∘ restShape) q
  have hH : Measurable H := (hF.comp (measurable_rawRestShape _)).indicator hm
  let G (q : Shell (2+n)) := F (q ∘ σ)
  have hG : Measurable G := hF.comp (Boson.shell_perm_preserving σ).measurable
  have hperm (q : Shell (2+n)) : restShape (q ∘ σ) = restShape q ∘ σ := by
    funext i
    simp only [restShape, total_perm, Function.comp_apply]
  have hHG (q : Shell (2+n)) : H (q ∘ σ) = T.indicator (G ∘ restShape) q := by
    by_cases hq : total q ∈ S
    · have hq' : q ∘ σ ∈ T := by simpa only [T, mem_preimage, total_perm] using hq
      simp only [H, indicator_of_mem hq', indicator_of_mem (show q ∈ T from hq),
        Function.comp_apply, hperm, G]
    · have hq' : q ∘ σ ∉ T := by simpa only [T, mem_preimage, total_perm] using hq
      simp only [H, indicator_of_notMem hq', indicator_of_notMem (show q ∉ T from hq)]
  apply (ENNReal.mul_right_inj hS₀ hS₁).mp
  calc
    _ = ∫⁻ q in T, G (restShape q) ∂occupationSpectralMeasure n :=
      (lintegral_occupationSpectralMeasure_local_rest n hS hG).symm
    _ = ∫⁻ q, H (q ∘ σ) ∂occupationSpectralMeasure n := by
      rw [← lintegral_indicator hm]
      exact lintegral_congr fun q => (hHG q).symm
    _ = ∫⁻ q, H q ∂occupationSpectralMeasure n :=
      lintegral_occupationSpectralMeasure_comp_perm σ hH
    _ = _ := by
      unfold H
      rw [lintegral_indicator hm]
      exact lintegral_occupationSpectralMeasure_local_rest n hS hF

/-- Label permutation invariance holds on each positive-total fibre. -/
theorem lintegral_occupationFibreMeasure_comp_perm {n : ℕ} {P : Four} (hP : P ∈ futureCone)
    (σ : Equiv.Perm (Fin (2+n))) {F : Shell (2+n) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ q, F (q ∘ σ) ∂occupationFibreMeasure n P) =
      ∫⁻ q, F q ∂occupationFibreMeasure n P := by
  let G (q : Shell (2+n)) := F (shellAt q (invariantMass P) P)
  have hG : Measurable G := hF.comp (measurable_shellAt_fixed _ _)
  have hperm := lintegral_occupationRestMeasure_comp_perm σ hG
  let F' (q : Shell (2+n)) := F (q ∘ σ)
  have hF' : Measurable F' := hF.comp (Boson.shell_perm_preserving σ).measurable
  change (∫⁻ q, F' q ∂occupationFibreMeasure n P) = _
  rw [lintegral_occupationFibreMeasure_restShape n hP hF',
    lintegral_occupationFibreMeasure_restShape n hP hF]
  congr 1
  have he (q : RestShapes n) : F' (restShellAt (P, q)) = G (q.val ∘ σ) := rfl
  rw [show (∫⁻ q : RestShapes n, F' (restShellAt (P, q)) ∂restShapeVolume n) =
      (∫⁻ q : RestShapes n, G (q.val ∘ σ) ∂restShapeVolume n) from lintegral_congr he]
  change (∫⁻ q : RestShapes n, (G ∘ fun p => p ∘ σ) q.val ∂restShapeVolume n) =
    ∫⁻ q : RestShapes n, G q.val ∂restShapeVolume n
  rw [lintegral_restShapeVolume n (hG.comp (Boson.shell_perm_preserving σ).measurable),
    lintegral_restShapeVolume n hG]
  exact hperm

end QG.Scalar.Scattering
