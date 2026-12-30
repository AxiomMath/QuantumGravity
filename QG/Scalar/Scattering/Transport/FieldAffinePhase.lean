import QG.Scalar.Scattering.Transport.FieldReserveRadial
import Mathlib.MeasureTheory.Measure.Haar.Disintegration

/-! Absolutely continuous phase distributions along dilation about a block average. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel

namespace QG.Scalar.Scattering

open private fieldRadialCross fieldRadial_continuous_cross fieldRadial_cross_ne
  fieldRadial_analytic_norm from QG.Scalar.Scattering.Transport.FieldRadialAnalytic
open private fieldPhase_ae_preimage_null from QG.Scalar.Scattering.Transport.FieldOrbitAbsolutelyContinuous

set_option autoImplicit false

variable {k : ℕ}

private def fieldShellSum (B : Finset (Fin k)) : Shell k →ₗ[ℝ] Space3 :=
  ∑ i ∈ B, LinearMap.proj i

private theorem fieldShellSum_apply (B : Finset (Fin k)) (q : Shell k) :
    fieldShellSum B q = ∑ i ∈ B, q i := by
  simp [fieldShellSum, LinearMap.sum_apply]

private def fieldCentre (B : Finset (Fin k)) : Shell k →ₗ[ℝ] Space3 :=
  (B.card : ℝ)⁻¹ • fieldShellSum B

/-- Dilate the selected legs about their common arithmetic mean. -/
def fieldCentredDilation (B : Finset (Fin k)) (q : Shell k) (r : ℝ) : Shell k :=
  fun i => if i ∈ B then fieldCentre B q + r • (q i - fieldCentre B q) else q i

theorem fieldCentredDilation_apply (B : Finset (Fin k)) (q : Shell k) (r : ℝ) (i : Fin k) :
    let M := (B.card : ℝ)⁻¹ • ∑ j ∈ B, q j
    fieldCentredDilation B q r i = if i ∈ B then M + r • (q i - M) else q i := by
  simp only [fieldCentredDilation, fieldCentre, LinearMap.smul_apply, fieldShellSum_apply]

private def affineIntercept (B G : Finset (Fin k)) : Shell k →ₗ[ℝ] Space3 :=
  ((G ∩ B).card : ℝ) • fieldCentre B + fieldShellSum (G \ B)

private def affineSlope (B G : Finset (Fin k)) : Shell k →ₗ[ℝ] Space3 :=
  fieldShellSum (G ∩ B) - ((G ∩ B).card : ℝ) • fieldCentre B

private theorem centredDilation_group_sum (B G : Finset (Fin k)) (q : Shell k) (r : ℝ) :
    (∑ i ∈ G, fieldCentredDilation B q r i) =
      affineIntercept B G q + r • affineSlope B G q := by
  have hDiff : G \ (G ∩ B) = G \ B := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hSplit := Finset.sum_sdiff (f := fun i => fieldCentredDilation B q r i)
    (Finset.inter_subset_left (s₁ := G) (s₂ := B))
  rw [hDiff] at hSplit
  rw [← hSplit]
  have hExternal : (∑ i ∈ G \ B, fieldCentredDilation B q r i) = ∑ i ∈ G \ B, q i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [fieldCentredDilation, (Finset.mem_sdiff.mp hi).2]
  have hInternal : (∑ i ∈ G ∩ B, fieldCentredDilation B q r i) =
      ∑ i ∈ G ∩ B, (fieldCentre B q + r • (q i - fieldCentre B q)) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [fieldCentredDilation, (Finset.mem_inter.mp hi).2]
  rw [hExternal, hInternal]
  simp only [affineIntercept, affineSlope, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, fieldShellSum_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, ← Finset.smul_sum]
  abel

private theorem pair_cross_ae :
    ∀ᵐ z ∂(volume : Measure Space3).prod (volume : Measure Space3), fieldRadialCross z.1 z.2 ≠ 0 := by
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun fieldRadial_continuous_cross.measurable measurable_const).compl).mpr
  filter_upwards [Measure.ae_ne (volume : Measure Space3) 0] with b hb
  exact (fieldRadial_ae_off_span b hb).mono fun v hv => fieldRadial_cross_ne hb hv

private theorem affinePair_surjective (B G : Finset (Fin k))
    (hTouch : (G ∩ B).Nonempty) (hProper : (B \ G).Nonempty) :
    Function.Surjective ((affineIntercept B G).prod (affineSlope B G)) := by
  classical
  obtain ⟨i, hi⟩ := hTouch
  obtain ⟨j, hj⟩ := hProper
  have hiG := (Finset.mem_inter.mp hi).1
  have hiB := (Finset.mem_inter.mp hi).2
  have hjB := (Finset.mem_sdiff.mp hj).1
  have hjG := (Finset.mem_sdiff.mp hj).2
  have hB : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨i, hiB⟩)
  have hC : ((G ∩ B).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨i, hi⟩)
  rintro ⟨b, v⟩
  let w := ((G ∩ B).card : ℝ)⁻¹ • b
  let t : Shell k := fun l => if l ∈ B then w else 0
  let u : Shell k := Pi.single i v - Pi.single j v
  have hSingle (A : Finset (Fin k)) (l : Fin k) :
      fieldShellSum A (Pi.single l v) = if l ∈ A then v else 0 := by
    rw [fieldShellSum_apply]
    simp only [Pi.single_apply]
    simp
  have hBsum : fieldShellSum B t = (B.card : ℝ) • w := by
    rw [fieldShellSum_apply]
    simp [t, ← Nat.cast_smul_eq_nsmul ℝ]
  have hBzero : fieldShellSum B u = 0 := by
    simp [u, hSingle, hiB, hjB]
  have hI : fieldShellSum (G ∩ B) t = ((G ∩ B).card : ℝ) • w := by
    rw [fieldShellSum_apply]
    calc
      (∑ l ∈ G ∩ B, t l) = ∑ _l ∈ G ∩ B, w := by
        apply Finset.sum_congr rfl
        intro l hl
        simp [t, (Finset.mem_inter.mp hl).2]
      _ = _ := by simp [← Nat.cast_smul_eq_nsmul ℝ]
  have hIv : fieldShellSum (G ∩ B) u = v := by
    simp [u, hSingle, hi, hjG]
  have hOutside (q : Shell k) (h : ∀ l, l ∉ B → q l = 0) :
      fieldShellSum (G \ B) q = 0 := by
    rw [fieldShellSum_apply]
    exact Finset.sum_eq_zero fun l hl => h l (Finset.mem_sdiff.mp hl).2
  have hOt : fieldShellSum (G \ B) t = 0 := hOutside t (fun l hl => ite_eq_right hl)
  have hOu : fieldShellSum (G \ B) u = 0 := by
    simp [u, hSingle, hiB, hjB]
  have hCentre : fieldCentre B (t + u) = w := by
    simp [fieldCentre, hBsum, hBzero, inv_smul_smul₀ hB]
  refine ⟨t + u, Prod.ext ?_ ?_⟩
  · change affineIntercept B G (t + u) = b
    simp [affineIntercept, hCentre, hOt, hOu, w, smul_inv_smul₀ hC]
  · change affineSlope B G (t + u) = v
    simp [affineSlope, hCentre, hI, hIv]

private theorem affinePair_cross_ae (B G : Finset (Fin k))
    (hTouch : (G ∩ B).Nonempty) (hProper : (B \ G).Nonempty) :
    ∀ᵐ q : Shell k ∂volume, fieldRadialCross (affineIntercept B G q) (affineSlope B G q) ≠ 0 := by
  let L := (affineIntercept B G).prod (affineSlope B G)
  exact (ae_comp_linearMap_mem_iff L (volume : Measure (Shell k))
    ((volume : Measure Space3).prod (volume : Measure Space3))
    (affinePair_surjective B G hTouch hProper)
    (measurableSet_eq_fun fieldRadial_continuous_cross.measurable measurable_const).compl).mpr
      pair_cross_ae

private theorem affineVec_ne {b v : Space3} (h : fieldRadialCross b v ≠ 0) (r : ℝ) :
    b + r • v ≠ 0 := by
  intro he
  have hv : b = (-r) • v := by
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left he
  apply h
  rw [hv]
  simp [fieldRadialCross, WithLp.ofLp_smul, map_smul, LinearMap.smul_apply]

private theorem affineSlope_ne {b v : Space3} (h : fieldRadialCross b v ≠ 0) : v ≠ 0 := by
  rintro rfl
  exact h (by simp [fieldRadialCross])

private theorem affineBlock_analytic (B G : Finset (Fin k)) (q : Shell k)
    (h : (G ∩ B).Nonempty → fieldRadialCross (affineIntercept B G q) (affineSlope B G q) ≠ 0) :
    AnalyticOnNhd ℝ (fun r : ℝ => ‖affineIntercept B G q + r • affineSlope B G q‖) univ := by
  intro r _
  by_cases hTouch : (G ∩ B).Nonempty
  · apply fieldRadial_analytic_norm
    · exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    · exact affineVec_ne (h hTouch) r
  · have hz : affineSlope B G q = 0 := by
      simp [affineSlope, Finset.not_nonempty_iff_eq_empty.mp hTouch, fieldShellSum]
    simpa only [hz, smul_zero, add_zero] using
      (analyticAt_const (v := ‖affineIntercept B G q‖) (x := r))

private theorem affineBlock_norm_atTop {b v : Space3} (hv : v ≠ 0) :
    Tendsto (fun r : ℝ => ‖b + r • v‖) atTop atTop := by
  rw [tendsto_atTop]
  intro C
  have h := (tendsto_mul_const_atTop_of_pos (norm_pos_iff.mpr hv)).mpr tendsto_id
  filter_upwards [eventually_ge_atTop (0 : ℝ), tendsto_atTop.mp h (C + ‖b‖)] with r hr hC
  have hTriangle := norm_sub_le (b + r • v) b
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr] at hTriangle
  change C + ‖b‖ ≤ r * ‖v‖ at hC
  linarith

set_option maxHeartbeats 1200000 in
/-- A positive signed phase with groups of at most two legs has an absolutely
continuous radial pushforward along centred dilation of any block of at least
three legs. The exceptional set lies in the ambient Cartesian shell. -/
theorem fieldCentredDilation_phase_ac (c : Constants) (B : Finset (Fin k))
    (hB : 3 ≤ B.card) {g : ℕ} (π : SignedPhasePartition k) (hπ : FieldBlocks g π)
    (hsize : ∀ a ∈ π, a.1.card ≤ 2) :
    ∀ᵐ q : Shell k ∂volume, ((volume : Measure ℝ).restrict (Ioi 0)).map
      (fun r => signedPhaseEnergy c π (fieldCentredDilation B q r)) ≪ volume := by
  classical
  have hAll : ∀ᵐ q : Shell k ∂volume, ∀ a ∈ π, (a.1 ∩ B).Nonempty →
      fieldRadialCross (affineIntercept B a.1 q) (affineSlope B a.1 q) ≠ 0 := by
    refine ae_all_iff.mpr fun a => ?_
    by_cases ha : a ∈ π
    · by_cases ht : (a.1 ∩ B).Nonempty
      · have hp : (B \ a.1).Nonempty := by
          by_contra! hn
          have hs : B ⊆ a.1 := Finset.sdiff_eq_empty_iff_subset.mp hn
          have hle := Finset.card_le_card hs
          have hSmall := hsize a ha
          omega
        exact (affinePair_cross_ae B a.1 ht hp).mono fun _ h _ _ => h
      · exact ae_of_all _ fun _ _ h => (ht h).elim
    · exact ae_of_all _ fun _ h _ => (ha h).elim
  filter_upwards [hAll] with q hq
  let E (r : ℝ) := signedPhaseEnergy c π (fieldCentredDilation B q r)
  have hE (r : ℝ) : E r =
      c.hbar * ∑ a ∈ π, ‖affineIntercept B a.1 q + r • affineSlope B a.1 q‖ := by
    unfold E signedPhaseEnergy
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    simp only [hπ.2.1 a ha, Bool.false_eq_true, ite_false, one_mul]
    rw [← Finset.smul_sum, centredDilation_group_sum, norm_smul, Real.norm_of_nonneg c.quantum.le]
  have hAnalytic : AnalyticOnNhd ℝ E univ := by
    rw [funext hE]
    intro r hr
    exact analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun a ha =>
      affineBlock_analytic B a.1 q (hq a ha) r hr)
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  obtain ⟨a, ⟨ha, hia⟩, _⟩ := hπ.1.2.1 i
  have ht : (a.1 ∩ B).Nonempty := ⟨i, Finset.mem_inter.mpr ⟨hia, hi⟩⟩
  have hGrow : Tendsto E atTop atTop := by
    refine tendsto_atTop_mono (f := fun r : ℝ => c.hbar *
      ‖affineIntercept B a.1 q + r • affineSlope B a.1 q‖) ?_
      ((tendsto_const_mul_atTop_of_pos c.quantum).mpr
        (affineBlock_norm_atTop (affineSlope_ne (hq a ha ht))))
    intro r
    rw [hE]
    let A (p : Finset (Fin k) × Bool) := ‖affineIntercept B p.1 q + r • affineSlope B p.1 q‖
    change c.hbar * A a ≤ c.hbar * ∑ p ∈ π, A p
    have hA : A a ≤ ∑ p ∈ π, A p := Finset.single_le_sum (f := A) (fun p _ => norm_nonneg _) ha
    exact mul_le_mul_of_nonneg_left hA c.quantum.le
  have hNonconstant : ∃ r, E r ≠ E 0 := by
    by_contra! h
    exact not_tendsto_const_atTop (E 0) atTop ((funext h) ▸ hGrow)
  have hDeriv : ∀ᵐ r : ℝ ∂volume, ∃ d : ℝ, d ≠ 0 ∧ HasStrictDerivAt E d r :=
    (fieldAnalytic_deriv_ae_ne_zero hAnalytic hNonconstant).mono fun r hr =>
      ⟨deriv E r, hr, (hAnalytic r (mem_univ r)).hasStrictDerivAt⟩
  apply Measure.AbsolutelyContinuous.mk
  intro N hNm hN
  have hM : Measurable E := (continuousOn_univ.mp hAnalytic.continuousOn).measurable
  rw [Measure.map_apply hM hNm]
  have hNull : (volume : Measure ℝ) {r | E r ∈ N} = 0 := by
    simpa only [ae_iff, not_not] using fieldPhase_ae_preimage_null hDeriv hN
  rw [Measure.restrict_apply (hM hNm)]
  exact measure_mono_null Set.inter_subset_left hNull

end QG.Scalar.Scattering
