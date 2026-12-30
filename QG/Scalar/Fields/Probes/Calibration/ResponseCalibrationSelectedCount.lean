import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationSpectatorMoments

/-! Bounded physical annulus counts in the existing occupation columns. -/

noncomputable section
open Filter Set MeasureTheory
open scoped BigOperators InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition
open private countMiddleOccupations mem_countMiddleOccupations countMiddleEmbedding
  countMiddle_bessel from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountMiddle

variable {H : Hilbert} {d : ℕ} (S : Sectors H)
  (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
  (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)

/-- A physical annulus includes both the selected and spectator counts.
A selected occupation above the physical count has zero coefficient for
every vector in that exact physical count sector. -/
theorem responseCalibration_selected_coeff_zero {ann : Set Space3} (ha : MeasurableSet ann)
    (hs : ∀ i, ∀ᵐ k ∂volume, k ∉ ann → e i k = 0)
    (n : ℕ) (v : H.E)
    (hv : ((relativeEntry_countBandNumber ann ha).spectral S).P {(n : ℝ)} v = v)
    (a : Oscillator.Occupation d) (hna : n < Oscillator.level a) :
    (countMiddleEmbedding (relativeEntry_wickOccupationColumns S e he ho) a).adjoint v = 0 := by
  let N := (relativeEntry_countBandNumber ann ha).spectral S
  let V := countMiddleEmbedding (relativeEntry_wickOccupationColumns S e he ho) a
  let P := N.P {(n : ℝ)}
  let Q := N.P (Ici (Oscillator.level a : ℝ))
  change P v = v at hv
  have hP : P.adjoint = P := N.symm _ (measurableSet_singleton _)
  have hEmpty : {(n : ℝ)} ∩ Ici (Oscillator.level a : ℝ) = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_singleton_iff, mem_Ici, notMem_empty, iff_false]
    rintro ⟨rfl, h⟩
    exact (not_le_of_gt hna) (by exact_mod_cast h)
  apply ext_inner_left ℂ
  intro w
  change ⟪w, V.adjoint v⟫_ℂ = ⟪w, 0⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
  have hQ : Q (V w) = V w := relativeEntry_wickOccupation_band_support S e he ho ha hs a w
  have hpw : P (V w) = 0 := calc
    _ = (P * Q) (V w) := by
      change P (V w) = P (Q (V w))
      rw [hQ]
    _ = N.P ∅ (V w) := by
      rw [← N.inter _ _ (measurableSet_singleton _) measurableSet_Ici, hEmpty]
    _ = 0 := (lawZero N MeasurableSet.empty _).mp measure_empty
  calc
    ⟪V w, v⟫_ℂ = ⟪V w, P v⟫_ℂ := by rw [hv]
    _ = ⟪P (V w), v⟫_ℂ := by rw [← ContinuousLinearMap.adjoint_inner_left, hP]
    _ = 0 := by rw [hpw, inner_zero_left]

/-- Coherent analysis over the selected columns of one exact physical
count. The cutoff is applied to the original annular count, while the
remainder of the Fock factor is unrestricted. -/
def responseCalibrationCountAnalysis (n : ℕ) (v : H.E) (z : Fin d → ℂ) :
    (relativeEntry_wickOccupationColumns S e he ho).rem.E :=
  responseCalibrationAnalysis (countMiddleOccupations n)
    (fun a => (countMiddleEmbedding (relativeEntry_wickOccupationColumns S e he ho) a).adjoint v) z

/-- The original annular count controls the Gaussian moment with its
unchanged mode dimension correction and the squared divided ladders. -/
theorem responseCalibration_count_radial_bound
    (n l : ℕ) (v : H.E) {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r) :
    let W (z : Fin d → ℂ) := ((s / r ^ 2) * responseCalibrationRadiusSq z) ^ l *
      ‖responseCalibrationCountAnalysis S e he ho n v z‖ ^ 2
    Integrable W ∧
      (∫ z, W z) ≤ Real.pi^d * ((s / r^2) * (n+d+l : ℕ))^l * ‖v‖ ^ 2 := by
  intro W
  let T := relativeEntry_wickOccupationColumns S e he ho
  let R := countMiddleOccupations (n := d) n
  let u (a : Oscillator.Occupation d) := (countMiddleEmbedding T a).adjoint v
  have hR (a : Oscillator.Occupation d) (ha : a ∈ R) : ∑ i, a i ≤ n :=
    (mem_countMiddleOccupations n a).mp ha
  have h := responseCalibration_divided_spectator_bound R u l n hR hs hr
  simp only [Fintype.card_fin] at h
  refine ⟨h.1, ?_⟩
  refine (h.2.trans (mul_le_mul_of_nonneg_left (countMiddle_bessel T R v) ?_))
  exact mul_nonneg (pow_nonneg Real.pi_pos.le _) (pow_nonneg
    (mul_nonneg (div_nonneg hs (sq_nonneg _)) (Nat.cast_nonneg _)) _)

private theorem responseCalibration_count_columns_norm {ann : Set Space3}
    (ha : MeasurableSet ann) (hs : ∀ i, ∀ᵐ k ∂volume, k ∉ ann → e i k = 0)
    (n : ℕ) (v : H.E)
    (hv : ((relativeEntry_countBandNumber ann ha).spectral S).P {(n : ℝ)} v = v) :
    let T := relativeEntry_wickOccupationColumns S e he ho
    ∑ a ∈ countMiddleOccupations n, ‖(countMiddleEmbedding T a).adjoint v‖ ^ 2 = ‖v‖ ^ 2 := by
  intro T
  let R := countMiddleOccupations (n := d) n
  let u (a : Oscillator.Occupation d) := (countMiddleEmbedding T a).adjoint v
  let y := ∑ a ∈ R, T.V a (u a)
  have hTotal : Total (fun p : Oscillator.Occupation d × T.rem.E => T.V p.1 p.2) := by
    rw [totalSpan]
    have heq : (⋃ a, Set.range (T.V a)) =
        Set.range (fun p : Oscillator.Occupation d × T.rem.E => T.V p.1 p.2) := by
      ext x
      constructor
      · intro hx
        obtain ⟨a, w, rfl⟩ := Set.mem_iUnion.mp hx
        exact ⟨(a,w), rfl⟩
      · rintro ⟨⟨a,w⟩, rfl⟩
        exact Set.mem_iUnion.mpr ⟨a,w,rfl⟩
    rw [← heq]
    exact T.total
  have hEq : innerSL ℂ y = innerSL ℂ v := by
    apply onTotal hTotal
    rintro ⟨a,w⟩
    change ⟪y, T.V a w⟫_ℂ = ⟪v, T.V a w⟫_ℂ
    have hEntry (b : Oscillator.Occupation d) :
        ⟪T.V b (u b), T.V a w⟫_ℂ = if b = a then ⟪u a,w⟫_ℂ else 0 := by
      by_cases h : b = a
      · subst b
        simpa only [ite_true] using (T.V a).inner_map_map (u a) w
      · rw [ite_eq_right h]
        exact T.orthogonal b a h _ _
    have hPair : ⟪v, T.V a w⟫_ℂ = ⟪u a,w⟫_ℂ := by
      exact (ContinuousLinearMap.adjoint_inner_left (countMiddleEmbedding T a) w v).symm
    simp only [y, sum_inner, hEntry, Finset.sum_ite_eq', hPair]
    by_cases h : a ∈ R
    · simp [h]
    · have hn : n < Oscillator.level a :=
        lt_of_not_ge fun hl => h ((mem_countMiddleOccupations n a).mpr hl)
      have hZero : u a = 0 := responseCalibration_selected_coeff_zero S e he ho ha hs n v hv a hn
      simp [h, hZero]
  have hy : y = v := by
    apply ext_inner_right ℂ
    exact fun w => DFunLike.congr_fun hEq w
  have hOrth : OrthogonalFamily ℂ (fun _ : Oscillator.Occupation d => T.rem.E) T.V :=
    fun _ _ h w₁ w₂ => T.orthogonal _ _ h w₁ w₂
  exact (hOrth.norm_sum u R).symm.trans (congrArg (fun x : H.E => ‖x‖^2) hy)

/-- The Gaussian resolution of the identity on the exact physical
annular count with its unrestricted complementary Fock carrier. -/
theorem responseCalibration_count_resolution {ann : Set Space3} (ha : MeasurableSet ann)
    (hs : ∀ i, ∀ᵐ k ∂volume, k ∉ ann → e i k = 0) (n : ℕ) (v : H.E)
    (hv : ((relativeEntry_countBandNumber ann ha).spectral S).P {(n : ℝ)} v = v) :
    (∫ z, ‖responseCalibrationCountAnalysis S e he ho n v z‖^2) = Real.pi^d * ‖v‖^2 := by
  let T := relativeEntry_wickOccupationColumns S e he ho
  let R := countMiddleOccupations (n := d) n
  let u (a : Oscillator.Occupation d) := (countMiddleEmbedding T a).adjoint v
  have h := (responseCalibration_spectator_radial_moment R u 0).2
  simp only [pow_zero, one_mul, Nat.ascFactorial_zero, Nat.cast_one, Fintype.card_fin] at h
  change (∫ z, ‖responseCalibrationAnalysis R u z‖^2) = _
  rw [h]
  exact congrArg (fun w : ℝ => Real.pi^d * w)
    (responseCalibration_count_columns_norm S e he ho ha hs n v hv)

end QG.Scalar.Fields
