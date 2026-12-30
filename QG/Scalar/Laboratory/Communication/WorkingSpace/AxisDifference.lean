import QG.Scalar.Laboratory.Communication.WorkingSpace.LevelDifference
import QG.Scalar.Laboratory.Communication.WorkingSpace.AxisUnits

/-! Telescope the exact level matrix units and identify them on the two
original occupation decompositions. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Approximation Oscillator Fields Canonical.InstalledSupply
open OccupationSeries (wt wt_ge_one matrixUnit)
open QG.Scalar.Binding.ReceiptPrecursorSwapComparison (vacuumProjection)

private theorem rowPairProduct_bounds {H : Hilbert} {E : Spectrum H} {U : Unitary H H}
    {n : ℕ} {M δ : ℝ} (hM : 0 ≤ M) (rows : List (Op H × Op H))
    (hRows : ∀ s ∈ rows, ‖s.1‖ ≤ M ∧ RowPrice E n n M s.2 ∧
      RowDifference E U n (M * δ) s.1 s.2) :
    ‖(rows.map Prod.fst).prod‖ ≤ M ^ rows.length ∧
      RowPrice E n n (M ^ rows.length) (rows.map Prod.snd).prod ∧
      RowDifference E U n ((rows.length : ℝ) * M ^ rows.length * δ)
        (rows.map Prod.fst).prod (rows.map Prod.snd).prod := by
  induction rows with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.length_nil, pow_zero, Nat.cast_zero, zero_mul]
    refine ⟨ContinuousLinearMap.norm_id_le, ?_, ?_⟩
    · intro v b hv
      simpa only [one_mul, one_apply_eq_self] using hv
    · intro v b hv
      simp only [one_apply_eq_self, sub_self, norm_zero, zero_mul, le_refl]
  | cons s rows ih =>
    obtain ⟨hL, hQ, hD⟩ := hRows s List.mem_cons_self
    obtain ⟨hLt, hQt, hDt⟩ := ih (fun t ht => hRows t (List.mem_cons_of_mem _ ht))
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    refine ⟨?_, ?_, ?_⟩
    · rw [pow_succ']
      exact (norm_mul_le _ _).trans (mul_le_mul hL hLt (norm_nonneg _) hM)
    · rw [pow_succ']
      exact hQ.mul hQt
    · refine (RowDifference.mul hL hQt hD hDt).mono_const ?_
      rw [Nat.cast_succ, pow_succ']
      ring_nf
      rfl

private theorem adjoint_list_prod {H : Hilbert} {ι : Type} (R : ι → Op H) (axes : List ι) :
    ((axes.map R).prod).adjoint = (axes.reverse.map fun i => (R i).adjoint).prod := by
  induction axes with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.reverse_nil, ← ContinuousLinearMap.star_eq_adjoint,
      star_one]
  | cons i axes ih =>
    have hAdj : (R i * (axes.map R).prod).adjoint = (axes.map R).prod.adjoint * (R i).adjoint :=
      ContinuousLinearMap.adjoint_comp _ _
    simp only [List.map_cons, List.prod_cons, List.prod_nil, hAdj, ih, List.reverse_cons,
      List.map_append, List.prod_append, List.map_nil, mul_one]

/-- The common coefficient can be chosen before the compared operators.
The price is linear in the input difference and polynomial in the
original right graph price and the two occupation weights. -/
theorem levelMatrixUnit_rowDifference (d : ℕ) :
    ∃ G : ℝ, 1 ≤ G ∧ ∀ {H : Hilbert} {ι : Type} [Fintype ι]
      (E : Spectrum H) (U : Unitary H H) (n : ℕ) (C δ : ℝ), 1 ≤ C → 0 ≤ δ →
      ∀ (A A' : ι → PlaneAction H (1 + 0)) (B : Resolution 1 0),
        (∀ i z, RowPrice E n n (C * (1 + ‖z‖)^d) (unitaryOp ((A' i).W z))) →
        (∀ i z, RowDifference E U n (δ * (1 + ‖z‖)^d)
          (unitaryOp ((A i).W z)) (unitaryOp ((A' i).W z))) →
        ∀ (axes : List ι) (a b : ι → ℕ), let m := 3 * axes.length
          RowDifference E U n ((m : ℝ) * (G * C)^m * wt a^((d + 1) * m) * wt b^((d + 1) * m) * δ)
            (levelMatrixUnit A B axes a b) (levelMatrixUnit A' B axes a b) := by
  obtain ⟨G, hG, hPlane⟩ := levelPlane_uniformDifference d
  refine ⟨G, hG, ?_⟩
  intro H ι _ E U n C δ hC hδ A A' B hW hDiff axes a b
  let X := wt a ^ (d + 1)
  let Y := wt b ^ (d + 1)
  let M := (G * C) * (X * Y)
  have hX : 1 ≤ X := one_le_pow₀ (wt_ge_one a)
  have hY : 1 ≤ Y := one_le_pow₀ (wt_ge_one b)
  have hGC : 0 ≤ G * C := mul_nonneg (zero_le_one.trans hG) (zero_le_one.trans hC)
  have hXY : 1 ≤ X * Y := one_le_mul_of_one_le_of_one_le hX hY
  have hM : 0 ≤ M := mul_nonneg hGC (zero_le_one.trans hXY)
  have hFactor (k : ι → ℕ) (i : ι) : (1 + (k i : ℝ))^(d + 1) ≤ wt k^(d + 1) := by
    apply pow_le_pow_left₀ (by positivity)
    have hCount : (k i : ℝ) ≤ ∑ j, (k j : ℝ) :=
      Finset.single_le_sum (fun j _ => Nat.cast_nonneg (k j)) (Finset.mem_univ i)
    dsimp only [OccupationSeries.wt]
    linarith only [hCount]
  have hScale {z : ℝ} (hz : z ≤ X * Y) : G * z * C ≤ M := by
    rw [mul_right_comm G z C]
    exact mul_le_mul_of_nonneg_left hz hGC
  have hEnlarge {R Q : Op H} {P : ℝ} (hPM : P * C ≤ M)
      (h : ‖R‖ ≤ P ∧ RowPrice E n n (P * C) Q ∧ RowDifference E U n (P * δ) R Q) :
      ‖R‖ ≤ M ∧ RowPrice E n n M Q ∧ RowDifference E U n (M * δ) R Q := by
    have hP : P ≤ M := (le_mul_of_one_le_right ((norm_nonneg _).trans h.1) hC).trans hPM
    exact ⟨h.1.trans hP, h.2.1.mono_const hPM,
      h.2.2.mono_const (mul_le_mul_of_nonneg_right hP hδ)⟩
  have hOne (i : ι) := hPlane E U n C δ hC hδ (A i) (A' i) B (hW i) (hDiff i)
  let raise := fun i => (levelRise (A i) B (a i), levelRise (A' i) B (a i))
  let ground := fun i => (vacuumProjection (A i), vacuumProjection (A' i))
  let lower := fun i => ((levelRise (A i) B (b i)).adjoint, (levelRise (A' i) B (b i)).adjoint)
  let rows := axes.map raise ++ axes.map ground ++ axes.reverse.map lower
  have hRows : ∀ s ∈ rows, ‖s.1‖ ≤ M ∧ RowPrice E n n M s.2 ∧
      RowDifference E U n (M * δ) s.1 s.2 := by
    intro s hs
    simp only [rows, List.mem_append, List.mem_map] at hs
    rcases hs with (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩
    · have hi := (hFactor a i).trans (le_mul_of_one_le_right (zero_le_one.trans hX) hY)
      exact hEnlarge (hScale hi) ((hOne i).1 (a i)).1
    · have hi : G * C ≤ M := le_mul_of_one_le_right hGC hXY
      exact hEnlarge hi (hOne i).2
    · have hi := (hFactor b i).trans (le_mul_of_one_le_left (zero_le_one.trans hY) hX)
      exact hEnlarge (hScale hi) ((hOne i).1 (b i)).2
  have hLength : rows.length = 3 * axes.length := by
    simp only [rows, List.length_append, List.length_map, List.length_reverse]
    omega
  have hLeft : (rows.map Prod.fst).prod = levelMatrixUnit A B axes a b := by
    simp only [rows, List.map_append, List.map_map, List.prod_append, Function.comp_def,
      raise, ground, lower, levelMatrixUnit, levelRiseProduct, levelVacuumProduct, adjoint_list_prod]
  have hRight : (rows.map Prod.snd).prod = levelMatrixUnit A' B axes a b := by
    simp only [rows, List.map_append, List.map_map, List.prod_append, Function.comp_def,
      raise, ground, lower, levelMatrixUnit, levelRiseProduct, levelVacuumProduct, adjoint_list_prod]
  have h := (rowPairProduct_bounds hM rows hRows).2.2
  rw [hLength, hLeft, hRight] at h
  simpa only [M, X, Y, mul_pow, ← pow_mul, mul_assoc] using h

/-- For two supplied canonical pairs, the bounds for their original
single-axis Weyl rows apply to the exact two occupation matrix units. -/
theorem axisOccupation_unitDifferences (d : ℕ) :
    ∃ G : ℝ, 1 ≤ G ∧ ∀ {c : Constants} {x : Realized c} {ι : Type} [Fintype ι]
      (E : Spectrum x.H) (U : Unitary x.H x.H) (n : ℕ) (C δ : ℝ), 1 ≤ C → 0 ≤ δ →
      ∀ (W W' : Amp → Unitary x.H x.H) (Φ Φ' : Amp → Spectrum x.H),
        (∀ f, Amplitude f → Stone (Φ f) fun t => W (t • f)) →
        (∀ f, Amplitude f → Stone (Φ' f) fun t => W' (t • f)) →
        (∀ {r : ℕ} {q p : Fin r → Amp}, Shift q p →
          ∃ A : PlaneAction x.H r, ∀ z, A.W z = W (planeAmp q p z)) →
        (∀ {r : ℕ} {q p : Fin r → Amp}, Shift q p →
          ∃ A : PlaneAction x.H r, ∀ z, A.W z = W' (planeAmp q p z)) →
        ∀ {q p q' p' : ι → Amp}, Shift q p → Shift q' p' →
          ∀ (D D' : Columns x.H (ι → ℕ)),
            (∀ i, ladderAt D (LinearIsometryEquiv.refl ℂ x.H.E) (Φ (q i)) (Φ (p i)) i) →
            (∀ i, ladderAt D' (LinearIsometryEquiv.refl ℂ x.H.E) (Φ' (q' i)) (Φ' (p' i)) i) →
            (∀ (i : ι) (z : PhaseSpace 1), RowPrice E n n (C * (1 + ‖z‖)^d)
              (unitaryOp (W' (planeAmp (fun _ : Fin 1 => q' i) (fun _ : Fin 1 => p' i) z)))) →
            (∀ (i : ι) (z : PhaseSpace 1), RowDifference E U n (δ * (1 + ‖z‖)^d)
              (unitaryOp (W (planeAmp (fun _ : Fin 1 => q i) (fun _ : Fin 1 => p i) z)))
              (unitaryOp (W' (planeAmp (fun _ : Fin 1 => q' i) (fun _ : Fin 1 => p' i) z)))) →
            ∀ (a b : ι → ℕ), let m := 3 * Fintype.card ι
              RowDifference E U n ((m : ℝ) * (G * C)^m * wt a^((d + 1) * m) * wt b^((d + 1) * m) * δ)
                (matrixUnit D a b) (matrixUnit D' a b) := by
  obtain ⟨G, hG, hMatrix⟩ := levelMatrixUnit_rowDifference d
  refine ⟨G, hG, ?_⟩
  intro c x ι _ E U n C δ hC hδ W W' Φ Φ' hStone hStone' hPlane hPlane'
    q p q' p' hShift hShift' D D' hD hD' hW hDiff a b
  obtain ⟨f, hf⟩ := dense_axes
  let B := splitResolution f hf 1 0
  let V : (oscillatorSpace 1).E ≃ₗᵢ[ℂ] Osc (1 + 0) := LinearIsometryEquiv.refl ℂ _
  let ht := hermiteKet_total one_pos B V
  obtain ⟨A, hA, hQ, hP⟩ := axisPlane_exists W Φ hStone hPlane hShift B
  obtain ⟨A', hA', hQ', hP'⟩ := axisPlane_exists W' Φ' hStone' hPlane' hShift' B
  let axes := (Finset.univ : Finset ι).toList
  have hAxes : axes.Nodup := Finset.nodup_toList _
  have hCover (i : ι) : i ∈ axes := Finset.mem_toList.mpr (Finset.mem_univ i)
  have hLength : axes.length = Fintype.card ι := Finset.length_toList _
  have hPrice (i : ι) (z : PhaseSpace (1 + 0)) :
      RowPrice E n n (C * (1 + ‖z‖)^d) (unitaryOp ((A' i).W z)) := by
    rw [hA']
    exact hW i z
  have hDifference (i : ι) (z : PhaseSpace (1 + 0)) :
      RowDifference E U n (δ * (1 + ‖z‖)^d) (unitaryOp ((A i).W z)) (unitaryOp ((A' i).W z)) := by
    rw [hA, hA']
    exact hDiff i z
  have h := hMatrix E U n C δ hC hδ A A' B hPrice hDifference axes a b
  dsimp only at h ⊢
  rw [levelMatrixUnit_eq D A B V ht hD hQ hP axes hAxes hCover a b,
    levelMatrixUnit_eq D' A' B V ht hD' hQ' hP' axes hAxes hCover a b, hLength] at h
  exact h

end QG.Scalar.Measurements.Laboratory
