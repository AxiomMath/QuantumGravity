import QG.Scalar.Laboratory.Newton.Probes.NewtonHitMatrix

/-! The empty spectator controls the norm of every selected matrix on
a total number square. The estimate keeps its constant on the full
completed spectator factor. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Oscillator Recognition

open private hitOccColumns hitOccCut hitNumber hit_q_idem hit_selected_q hit_cut_commutes
  from QG.Scalar.Laboratory.Newton.Probes.NewtonHitOccupation
open private hitMatrixEmbedding hitMatrixColumnSpan hit_matrix_columns hit_matrix_scalar_block
  from QG.Scalar.Laboratory.Newton.Probes.NewtonHitMatrix
open private countMiddleOccupations mem_countMiddleOccupations countMiddleEmbedding countMiddle_bessel
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountMiddle
open private wickOccupationCut from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationCreator
open private occupationVacuum from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot
open private wickBand_phase_remainder from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationColumns

set_option autoImplicit false

private theorem hit_tensor_sq {I J E : Type*} [Fintype I] [Fintype J]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (M : J → I → ℂ) (C : ℝ)
    (hM : ∀ z : I → ℂ, (∑ j, ‖∑ i, M j i * z i‖ ^ 2) ≤ C * ∑ i, ‖z i‖ ^ 2)
    (u : I → E) :
    (∑ j, ‖∑ i, M j i • u i‖ ^ 2) ≤ C * ∑ i, ‖u i‖ ^ 2 := by
  let V := Submodule.span ℂ (range u)
  let : FiniteDimensional ℂ V := Module.Finite.span_of_finite _ (finite_range u)
  let b := stdOrthonormalBasis ℂ V
  let v (i : I) : V := ⟨u i, Submodule.subset_span (mem_range_self i)⟩
  let w (j : J) : V := ∑ i, M j i • v i
  let z (l : Fin (Module.finrank ℂ V)) (i : I) : ℂ := ⟪b l, v i⟫_ℂ
  have hU (i : I) : (∑ l, ‖z l i‖ ^ 2) = ‖u i‖ ^ 2 := b.sum_sq_norm_inner_right (v i)
  have hW (j : J) : (∑ l, ‖∑ i, M j i * z l i‖ ^ 2) = ‖∑ i, M j i • u i‖ ^ 2 := by
    have h := b.sum_sq_norm_inner_right (w j)
    change (∑ l, ‖⟪b l, w j⟫_ℂ‖ ^ 2) = ‖((w j : V) : E)‖ ^ 2 at h
    simpa only [w, inner_sum, inner_smul_right, z, Submodule.coe_sum, Submodule.coe_smul, v]
      using h
  calc
    _ = ∑ j, ∑ l, ‖∑ i, M j i * z l i‖ ^ 2 := by simp only [hW]
    _ = ∑ l, ∑ j, ‖∑ i, M j i * z l i‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ l, C * ∑ i, ‖z l i‖ ^ 2 := Finset.sum_le_sum fun l _ => hM (z l)
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]; simp only [hU]

variable {d : ℕ} (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
  (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)

private abbrev hitVacuum : (hitOccColumns e he ho).rem.E :=
  occupationVacuum completedSectors e he ho

private theorem hit_vacuum_inner : ⟪hitVacuum e he ho, hitVacuum e he ho⟫_ℂ = 1 := by
  change ⟪completedSectors.expVec 0, completedSectors.expVec 0⟫_ℂ = 1
  rw [completedSectors.coherent_pair zero_amplitude zero_amplitude]
  simp [pairAmp]

private theorem hit_vacuum_norm : ‖hitVacuum e he ho‖ = 1 := by
  have h : ‖hitVacuum e he ho‖ ^ 2 = 1 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hit_vacuum_inner e he ho]
    simp
  nlinarith [norm_nonneg (hitVacuum e he ho)]

private theorem hit_q_vacuum (n : ℕ) (a : Occupation d) :
    newtonHitQ n ((hitOccColumns e he ho).V a (hitVacuum e he ho)) =
      if level a ≤ n then (hitOccColumns e he ho).V a (hitVacuum e he ho) else 0 := by
  let T := hitOccColumns e he ho
  let S := completedSectors
  let r : QG.Scalar.Microscopic.RemainderAmplitude e := ⟨⟨0, zero_amplitude⟩, fun _ => by simp [pairAmp]⟩
  let x := T.V a (hitVacuum e he ho)
  have hBand : relativeEntry_countBandNumber (univ : Set Space3) MeasurableSet.univ =
      ShellObservable.number := by
    unfold relativeEntry_countBandNumber ShellObservable.number
    congr
    funext k p
    simp
  have hs : ∀ i, ∀ᵐ p ∂volume, p ∉ (univ : Set Space3) → e i p = 0 :=
    fun _ => ae_of_all _ fun _ hp => (hp (mem_univ _)).elim
  have hPhase (t : ℝ) : hitNumber.bounded (wave t) x = wave t (level a : ℝ) • x := by
    have hr : wickBand_phase_remainder e MeasurableSet.univ hs t r = r := by
      apply Subtype.ext
      apply Subtype.ext
      funext p
      simp [wickBand_phase_remainder, r, sharpMomentumPhase]
    have h := relativeEntry_wickOccupation_band_phase S e he ho MeasurableSet.univ hs t a r
    dsimp only at h
    rw [hBand, hr] at h
    exact h
  have hlaw : hitNumber.law x = Measure.dirac (level a : ℝ) := by
    let : IsFiniteMeasure (hitNumber.law x) := hitNumber.finite x
    apply waveDetermines
    intro t
    rw [integral_dirac, ← boundedDiag hitNumber (waveBB t) x, hPhase, inner_smul_right]
    change wave t (level a : ℝ) * ⟪T.V a (hitVacuum e he ho), T.V a (hitVacuum e he ho)⟫_ℂ =
      wave t (level a : ℝ)
    rw [(T.V a).inner_map_map, hit_vacuum_inner, mul_one]
  change hitNumber.P (Iic (n : ℝ)) x = if level a ≤ n then x else 0
  by_cases ha : level a ≤ n
  · rw [ite_eq_left ha]
    apply projectionFixed hitNumber measurableSet_Iic
    rw [hlaw]
    exact (ae_dirac_iff measurableSet_Iic).mpr (by exact_mod_cast ha)
  · rw [ite_eq_right ha]
    apply (lawZero hitNumber measurableSet_Iic x).mp
    rw [hlaw, Measure.dirac_apply' _ measurableSet_Iic]
    have hOutside : (level a : ℝ) ∉ Iic (n : ℝ) := fun h => ha (by exact_mod_cast mem_Iic.mp h)
    simp [hOutside]

private theorem hit_vacuum_column_eq {B : Op completedHilbert} (hB : B ∈ newtonHitMatrix e he ho)
    (k : ℕ) (a : Occupation d) :
    newtonHitQ k (B ((hitOccColumns e he ho).V a (hitVacuum e he ho))) =
      hitOccCut e he ho k (B ((hitOccColumns e he ho).V a (hitVacuum e he ho))) := by
  let v := hitVacuum e he ho
  let Q := newtonHitQ k
  let R := hitOccCut e he ho k
  have eq_on_span {F : Between (hitOccColumns e he ho).rem completedHilbert}
      (hF : F ∈ hitMatrixColumnSpan e he ho) : Q (F v) = R (F v) := by
    induction hF using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨b, rfl⟩ := hf
      change newtonHitQ k ((hitOccColumns e he ho).V b v) =
        hitOccCut e he ho k ((hitOccColumns e he ho).V b v)
      rw [hit_q_vacuum, newton_hit_occupation_cut_apply]
    | zero => simp
    | add f g _ _ hf hg =>
      rw [add_apply, map_add, map_add, hf, hg]
    | smul c f _ hf =>
      rw [smul_apply, map_smul, map_smul, hf]
  change Q ((B.comp (hitMatrixEmbedding e he ho a)) v) =
    R ((B.comp (hitMatrixEmbedding e he ho a)) v)
  exact eq_on_span (hit_matrix_columns e he ho hB a)

private theorem hit_cut_sum (n : ℕ) (v : completedHilbert.E) :
    hitOccCut e he ho n v = ∑ a : countMiddleOccupations (n := d) n,
      (hitOccColumns e he ho).V a.val ((hitMatrixEmbedding e he ho a.val).adjoint v) := by
  rw [Finset.sum_coe_sort (countMiddleOccupations n) (fun a : Occupation d =>
    (hitOccColumns e he ho).V a ((hitMatrixEmbedding e he ho a).adjoint v))]
  simp only [newton_hit_occupation_cut, wickOccupationCut, sum_apply, ContinuousLinearMap.comp_apply,
    countMiddleEmbedding, LinearIsometry.coe_toContinuousLinearMap]

private theorem hit_cut_matrix_bound {B : Op completedHilbert} (hB : B ∈ newtonHitMatrix e he ho)
    (n k : ℕ) (hk : k ≤ n) :
    ‖hitOccCut e he ho k * B * hitOccCut e he ho n‖ ≤
      ‖newtonHitQ k * (newtonHitQ n * B * newtonHitQ n)‖ := by
  let T := hitOccColumns e he ho
  let V := hitMatrixEmbedding e he ho
  let w := hitVacuum e he ho
  let I := ↥(countMiddleOccupations (n := d) n)
  let J := ↥(countMiddleOccupations (n := d) k)
  let R := hitOccCut e he ho k
  let Y := newtonHitQ k * (newtonHitQ n * B * newtonHitQ n)
  let D := R * B * hitOccCut e he ho n
  have hw : ‖w‖ = 1 := hit_vacuum_norm e he ho
  have hM (b : J) (a : I) : ∃ c : ℂ, ∀ u : T.rem.E,
      (V b.val).adjoint (B (T.V a.val u)) = c • u :=
    hit_matrix_scalar_block e he ho hB a.val b.val
  choose M hM using hM
  have hVI : OrthogonalFamily ℂ (fun _ : I => T.rem.E) (fun a => T.V a.val) :=
    fun a b hab u v => T.orthogonal a.val b.val (fun h => hab (Subtype.ext h)) u v
  have hVJ : OrthogonalFamily ℂ (fun _ : J => T.rem.E) (fun b => T.V b.val) :=
    fun a b hab u v => T.orthogonal a.val b.val (fun h => hab (Subtype.ext h)) u v
  have hCompute (u : I → T.rem.E) :
      R (B (∑ a, T.V a.val (u a))) = ∑ b : J, T.V b.val (∑ a, M b a • u a) := by
    change hitOccCut e he ho k (B (∑ a, T.V a.val (u a))) = _
    rw [hit_cut_sum]
    simp only [map_sum, V, hM, T]
    rfl
  let x (z : I → ℂ) := ∑ a, T.V a.val (z a • w)
  have hEmpty (z : I → ℂ) : Y (x z) = R (B (x z)) := by
    have hQ : newtonHitQ k * newtonHitQ n = newtonHitQ k := by
      change hitNumber.P (Iic (k : ℝ)) * hitNumber.P (Iic (n : ℝ)) = hitNumber.P (Iic (k : ℝ))
      rw [← hitNumber.inter _ _ measurableSet_Iic measurableSet_Iic,
        inter_eq_self_of_subset_left (Iic_subset_Iic.mpr (by exact_mod_cast hk))]
    have hY : Y = newtonHitQ k * B * newtonHitQ n := by
      dsimp only [Y]
      rw [← mul_assoc, ← mul_assoc, hQ]
    have hx : newtonHitQ n (x z) = x z := by
      dsimp only [x]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [map_smul, map_smul]
      change z a • newtonHitQ n ((hitOccColumns e he ho).V a.val (hitVacuum e he ho)) = _
      rw [hit_q_vacuum, ite_eq_left ((mem_countMiddleOccupations n a.val).mp a.property)]
    rw [hY]
    change newtonHitQ k (B (newtonHitQ n (x z))) = _
    rw [hx]
    dsimp only [x, R]
    simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun a _ =>
      congrArg (z a • ·) (hit_vacuum_column_eq e he ho hB k a.val)
  have hScalar (z : I → ℂ) : (∑ b, ‖∑ a, M b a * z a‖ ^ 2) ≤ ‖Y‖ ^ 2 * ∑ a, ‖z a‖ ^ 2 := by
    have hInput : ‖x z‖ ^ 2 = ∑ a, ‖z a‖ ^ 2 := by
      rw [hVI.norm_sum]
      simp only [norm_smul, hw, mul_one]
    have hOutput : ‖Y (x z)‖ ^ 2 = ∑ b, ‖∑ a, M b a * z a‖ ^ 2 := by
      rw [hEmpty]
      dsimp only [x]
      rw [hCompute, hVJ.norm_sum]
      simp only [smul_smul, ← Finset.sum_smul, norm_smul, hw, mul_one]
    calc
      _ = ‖Y (x z)‖ ^ 2 := hOutput.symm
      _ ≤ (‖Y‖ * ‖x z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (Y.le_opNorm _) _
      _ = _ := by rw [mul_pow, hInput]
  change ‖D‖ ≤ ‖Y‖
  apply D.opNorm_le_bound (norm_nonneg _)
  intro v
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  let u (a : I) := (V a.val).adjoint v
  have hD : D v = ∑ b : J, T.V b.val (∑ a, M b a • u a) := by
    change R (B (hitOccCut e he ho n v)) = _
    rw [hit_cut_sum e he ho n v]
    exact hCompute u
  rw [hD, hVJ.norm_sum, mul_pow]
  apply (hit_tensor_sq M (‖Y‖ ^ 2) hScalar u).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  change (∑ a : countMiddleOccupations (n := d) n, ‖(V a.val).adjoint v‖ ^ 2) ≤ ‖v‖ ^ 2
  rw [Finset.sum_coe_sort (countMiddleOccupations n) (fun a : Occupation d => ‖(V a).adjoint v‖ ^ 2)]
  exact countMiddle_bessel T (countMiddleOccupations n) v

/-- The output selected count cut on a total count square is bounded by the
output total count cut of the same matrix, with the full spectator present. -/
theorem newton_hit_matrix_transfer {B : Op completedHilbert} (hB : B ∈ newtonHitMatrix e he ho)
    (n k : ℕ) (hk : k ≤ n) :
    let X := newtonHitQ n * B * newtonHitQ n
    ‖newton_hit_occupation_cut completedSectors e he ho k * X‖ ≤ ‖newtonHitQ k * X‖ := by
  let Q := newtonHitQ n
  let R := hitOccCut e he ho k
  let R' := hitOccCut e he ho n
  let X := Q * B * Q
  let D := R * B * R'
  have hProj : IsStarProjection Q := ⟨hit_q_idem n,
    (hitNumber.symm (Iic (n : ℝ)) measurableSet_Iic).star_eq⟩
  have hQ : ‖Q‖ ≤ 1 := hProj.norm_le
  have hEq : R * X = Q * D * Q := calc
    R * X = (R * Q) * B * Q := by simp only [X, mul_assoc]
    _ = (Q * R) * B * Q := by rw [(hit_cut_commutes e he ho k n).eq]
    _ = Q * D * Q := by
      simp only [D, mul_assoc]
      rw [show R' * Q = Q from hit_selected_q e he ho n]
  change ‖R * X‖ ≤ ‖newtonHitQ k * X‖
  calc
    _ = ‖Q * D * Q‖ := congrArg norm hEq
    _ ≤ ‖Q * D‖ * ‖Q‖ := norm_mul_le _ _
    _ ≤ ‖Q * D‖ := mul_le_of_le_one_right (norm_nonneg _) hQ
    _ ≤ ‖Q‖ * ‖D‖ := norm_mul_le _ _
    _ ≤ ‖D‖ := mul_le_of_le_one_left (norm_nonneg _) hQ
    _ ≤ _ := hit_cut_matrix_bound e he ho hB n k hk

end QG.Scalar.Laboratory
