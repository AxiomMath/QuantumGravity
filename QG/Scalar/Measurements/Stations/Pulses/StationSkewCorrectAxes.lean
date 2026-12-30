import QG.Scalar.Measurements.Stations.Pulses.StationSkewCorrect
import QG.Scalar.Measurements.Stations.Pulses.StationPrefixPerturb

/-! Apply the Frobenius skew correction to literal installed amplitudes. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.Boson
open QG.Canonical.StationFlags QG.Canonical.StationSources
open private prefixNorm_add prefixNorm_sum from QG.Scalar.Measurements.Stations.Pulses.StationPrefixPerturb
open private stationSkew_transpose from QG.Scalar.Measurements.Stations.Pulses.StationPortCoordinates
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

private theorem skewDifference_le {u v u₀ v₀ : Amp} {M η : ℝ}
    (hu : Amplitude u) (hv : Amplitude v) (hu₀ : Amplitude u₀) (hv₀ : Amplitude v₀)
    (hM : 0 ≤ M) (hη : 0 ≤ η) (hU : normAmp u₀ ≤ M) (hV : normAmp v₀ ≤ M)
    (heU : normAmp (u - u₀) ≤ η) (heV : normAmp (v - v₀) ≤ η) :
    |2 * (pairAmp u v).im - 2 * (pairAmp u₀ v₀).im| ≤ stationPrefixPerturbedSkew M η := by
  have huu := amplitude_sub hu hu₀
  have hvv := amplitude_sub hv hv₀
  have hV' : normAmp v ≤ M + η := by
    simpa only [sub_add_cancel, add_comm M] using
      ((prefixNorm_add hvv hv₀).trans (add_le_add heV hV))
  have hSplit : pairAmp u v = pairAmp (u - u₀) v + pairAmp u₀ (v - v₀) + pairAmp u₀ v₀ := by
    rw [add_assoc, ← pair_add_right hvv hv₀ hu₀, sub_add_cancel,
      ← pair_add_left huu hu₀ hv, sub_add_cancel]
  have hA : |(pairAmp (u-u₀) v).im| ≤ η * (M + η) :=
    ((Complex.abs_im_le_norm _).trans (pair_bound huu hv)).trans
      (mul_le_mul heU hV' (Real.sqrt_nonneg _) hη)
  have hB : |(pairAmp u₀ (v-v₀)).im| ≤ M * η :=
    ((Complex.abs_im_le_norm _).trans (pair_bound hu₀ hvv)).trans
      (mul_le_mul hU heV (Real.sqrt_nonneg _) hM)
  rw [hSplit, Complex.add_im, Complex.add_im, mul_add, add_sub_cancel_right,
    abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hA hB))
    (by norm_num)).trans_eq (by unfold stationPrefixPerturbedSkew; ring)

private theorem frobenius_of_entry_bound {α : Type} [Fintype α]
    {F : Matrix α α ℝ} {d : ℝ} (hd : 0 ≤ d) (h : ∀ i j, |F i j| ≤ d) :
    ‖F‖ ≤ (Fintype.card α : ℝ) * d := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two, Real.norm_eq_abs]
  have hs : (∑ i : α, ∑ j : α, |F i j| ^ 2) ≤ ∑ _i : α, ∑ _j : α, d ^ 2 :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      pow_le_pow_left₀ (abs_nonneg _) (h i j) 2
  have hv : (∑ _i : α, ∑ _j : α, d ^ 2) = ((Fintype.card α : ℝ) * d)^2 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hv] at hs
  exact (Real.sqrt_le_sqrt hs).trans_eq (Real.sqrt_sq (by positivity))

theorem stationCanonicalSkew_frobenius_le (ι : Type) [Fintype ι] :
    ‖canonicalSkew ι‖ ≤ (Fintype.card (AxisIndex ι) : ℝ) := by
  simpa only [mul_one] using
    (frobenius_of_entry_bound (F := canonicalSkew ι) (d := 1) (by norm_num) (fun i j => by
      unfold canonicalSkew
      split <;> (try split) <;> (try split) <;> norm_num))

private theorem abs_entry_le_frobenius {α : Type} [Fintype α] (F : Matrix α α ℝ) (i j : α) :
    |F i j| ≤ ‖F‖ := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two, Real.norm_eq_abs]
  apply Real.abs_le_sqrt
  calc
    (F i j)^2 = |F i j|^2 := (sq_abs _).symm
    _ ≤ ∑ q : α, |F i q|^2 := Finset.single_le_sum (f := fun q => |F i q|^2) (fun q _ => sq_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ p : α, ∑ q : α, |F p q|^2 :=
      Finset.single_le_sum (f := fun p => ∑ q : α, |F p q|^2)
        (fun p _ => Finset.sum_nonneg fun q _ => sq_nonneg _) (Finset.mem_univ i)

private theorem correctionColumn_error {α : Type} [Fintype α] [DecidableEq α] (f : α → Amp)
    (hf : ∀ j, Amplitude (f j)) (B : Matrix α α ℝ) {M ρ : ℝ}
    (hNorm : ∀ j, normAmp (f j) ≤ M) (hB : ‖B - 1‖ ≤ ρ) (i : α) :
    Amplitude ((∑ j, B j i • f j) - f i) ∧
      normAmp ((∑ j, B j i • f j) - f i) ≤ (Fintype.card α : ℝ) * M * ρ := by
  have he : (∑ j, (B-1) j i • f j) = (∑ j, B j i • f j) - f i := by
    simp [Matrix.one_apply, sub_smul, Finset.sum_sub_distrib, ite_smul]
  rw [← he]
  have hv : ∀ j, Amplitude ((B-1) j i • f j) := fun j => QG.Scalar.Fields.line_valid (hf j) _
  refine ⟨(stationAxis_sum f hf (fun j => (B-1) j i)).1, ?_⟩
  calc
    _ ≤ ∑ j, normAmp ((B-1) j i • f j) := prefixNorm_sum Finset.univ _ (fun j _ => hv j)
    _ ≤ ∑ _j : α, ρ * M := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [normAmp_real_smul _ (hf j)]
      exact mul_le_mul ((abs_entry_le_frobenius (B-1) j i).trans hB)
        (hNorm j) (Real.sqrt_nonneg _) ((norm_nonneg _).trans hB)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

private def correctionWeight (ω : Space3 → ℝ) : Amp →ₗ[ℝ] Amp where
  toFun a := weightedAmp a ω
  map_add' a b := by
    funext k
    exact smul_add (ω k) (a k) (b k)
  map_smul' x a := by
    funext k
    exact smul_comm (ω k) x (a k)

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
private theorem shift_of_skew {installed : AxisIndex ι → Amp}
    (hvalid : ∀ i, Amplitude (installed i))
    (hGram : stationSkew installed installed = canonicalSkew ι) :
    Shift (fun i => installed (i,false)) (fun i => installed (i,true)) := by
  refine ⟨fun i => ⟨hvalid _, hvalid _⟩, fun i j => ⟨?_, ?_, ?_⟩⟩
  · simpa [stationSkew, canonicalSkew] using congrFun (congrFun hGram (i,false)) (j,false)
  · simpa [stationSkew, canonicalSkew] using congrFun (congrFun hGram (i,true)) (j,true)
  · simpa [stationSkew, canonicalSkew] using congrFun (congrFun hGram (i,false)) (j,true)

set_option backward.isDefEq.respectTransparency true in
private theorem correctedAxis_error (ideal raw : AxisIndex ι → Amp)
    (B : Matrix (AxisIndex ι) (AxisIndex ι) ℝ) {b L M η ε ρ : ℝ}
    (hIdeal : ∀ i, Amplitude (ideal i)) (hRaw : ∀ i, Amplitude (raw i))
    (hNorm : ∀ i, normAmp (ideal i) ≤ M)
    (hEnergy : ∀ i,
      Amplitude (weightedAmp (ideal i) (fun p => Real.sqrt (b*L*‖p‖))) ∧
      normAmp (weightedAmp (ideal i) (fun p => Real.sqrt (b*L*‖p‖))) ≤ M)
    (hData : ∀ i, axisError b L η (raw i) (ideal i))
    (hB : ‖B - 1‖ ≤ ρ)
    (hError : η + (Fintype.card (AxisIndex ι) : ℝ) * (M + η) * ρ ≤ ε)
    (i : AxisIndex ι) :
    axisError b L ε (∑ j, B j i • raw j) (ideal i) := by
  let ω : Space3 → ℝ := fun p => Real.sqrt (b*L*‖p‖)
  let installed (i : AxisIndex ι) : Amp := ∑ j, B j i • raw j
  change axisError b L ε (installed i) (ideal i)
  have hRawNorm (i : AxisIndex ι) : normAmp (raw i) ≤ M + η := by
    simpa only [sub_add_cancel, add_comm M] using
      ((prefixNorm_add (hData i).1 (hIdeal i)).trans (add_le_add (hData i).2.1 (hNorm i)))
  have hWeightSub (i : AxisIndex ι) :
      weightedAmp (raw i - ideal i) ω + weightedAmp (ideal i) ω = weightedAmp (raw i) ω := by
    change correctionWeight ω (raw i - ideal i) + correctionWeight ω (ideal i) =
      correctionWeight ω (raw i)
    rw [← map_add, sub_add_cancel]
  have hWeightRaw (i : AxisIndex ι) :
      Amplitude (weightedAmp (raw i) ω) ∧ normAmp (weightedAmp (raw i) ω) ≤ M + η := by
    rw [← hWeightSub i]
    exact ⟨amplitude_add (hData i).2.2.1 (hEnergy i).1,
      (prefixNorm_add (hData i).2.2.1 (hEnergy i).1).trans
        ((add_le_add (hData i).2.2.2 (hEnergy i).2).trans_eq (add_comm _ _))⟩
  have hPlain : Amplitude (installed i - raw i) ∧
      normAmp (installed i - raw i) ≤ (Fintype.card (AxisIndex ι) : ℝ) * (M + η) * ρ :=
    correctionColumn_error raw hRaw B (M := M + η) (ρ := ρ) hRawNorm hB i
  have hWeighted := correctionColumn_error (α := AxisIndex ι) (fun j => weightedAmp (raw j) ω)
    (fun j => (hWeightRaw j).1) B (M := M + η) (ρ := ρ) (fun j => (hWeightRaw j).2) hB i
  have hi : installed i - ideal i = (installed i - raw i) + (raw i - ideal i) := by abel
  have hiw : weightedAmp (installed i - ideal i) ω =
      ((∑ j, B j i • weightedAmp (raw j) ω) - weightedAmp (raw i) ω) +
        weightedAmp (raw i - ideal i) ω := by
    change correctionWeight ω (installed i - ideal i) =
      ((∑ j, B j i • correctionWeight ω (raw j)) - correctionWeight ω (raw i)) +
        correctionWeight ω (raw i - ideal i)
    rw [hi, map_add, map_sub]
    simp only [installed, map_sum, map_smul]
  change Amplitude (installed i - ideal i) ∧ normAmp (installed i - ideal i) ≤ ε ∧
    Amplitude (weightedAmp (installed i - ideal i) ω) ∧
      normAmp (weightedAmp (installed i - ideal i) ω) ≤ ε
  rw [hiw, hi]
  exact ⟨amplitude_add hPlain.1 (hData i).1,
    (prefixNorm_add hPlain.1 (hData i).1).trans
      ((add_le_add hPlain.2 (hData i).2.1).trans (by rwa [add_comm])),
    amplitude_add hWeighted.1 (hData i).2.2.1,
    (prefixNorm_add hWeighted.1 (hData i).2.2.1).trans
      ((add_le_add hWeighted.2 (hData i).2.2.2).trans (by rwa [add_comm]))⟩

/-- The dimensional smallness conditions use the full number of real axes.
The same matrix is used for the L² and weighted comoving errors. -/
theorem stationSources_corrected_of_axisError (ideal raw : AxisIndex ι → Amp) {b L M η ε : ℝ}
    (hM : 0 ≤ M) (hη : 0 ≤ η) (hε : 0 < ε)
    (hShift : Shift (fun i => ideal (i,false)) (fun i => ideal (i,true)))
    (hNorm : ∀ i, normAmp (ideal i) ≤ M)
    (hEnergy : ∀ i,
      Amplitude (weightedAmp (ideal i) (fun p => Real.sqrt (b*L*‖p‖))) ∧
      normAmp (weightedAmp (ideal i) (fun p => Real.sqrt (b*L*‖p‖))) ≤ M)
    (hData : ∀ i, axisError b L η (raw i) (ideal i))
    (hSmall : 8 * (1 + ‖canonicalSkew ι‖)^3 *
      ((Fintype.card (AxisIndex ι) : ℝ) * stationPrefixPerturbedSkew M η) ≤ 1)
    (hMatrix : (1 + ‖canonicalSkew ι‖) *
      ((Fintype.card (AxisIndex ι) : ℝ) * stationPrefixPerturbedSkew M η) ≤ ε)
    (hError : η + (Fintype.card (AxisIndex ι) : ℝ) * (M + η) *
      ((1 + ‖canonicalSkew ι‖) *
        ((Fintype.card (AxisIndex ι) : ℝ) * stationPrefixPerturbedSkew M η)) ≤ ε) :
    ∃ installed, corrected b L ε ideal raw installed ∧
      Shift (fun i => installed (i,false)) (fun i => installed (i,true)) := by
  let J := canonicalSkew ι
  let E := skewMatrix raw - J
  let d : ℝ := (Fintype.card (AxisIndex ι) : ℝ) * stationPrefixPerturbedSkew M η
  let ρ := (1 + ‖J‖) * d
  have hIdealGram : stationSkew ideal ideal = J := by
    simpa only [J, stationCanonicalSkew_eq] using stationSkew_canonical hShift
  have hIdeal := stationAxis_valid hShift
  have hRaw (i : AxisIndex ι) : Amplitude (raw i) := by
    simpa only [sub_add_cancel] using amplitude_add (hData i).1 (hIdeal i)
  have hE : Eᵀ = -E := by
    change (stationSkew raw raw - J)ᵀ = -(stationSkew raw raw - J)
    rw [Matrix.transpose_sub, stationSkew_transpose, show Jᵀ = -J by
      simpa only [J, stationCanonicalSkew_eq] using station_symplectic_transpose ι]
    abel
  have hEbound : ‖E‖ ≤ d := by
    refine frobenius_of_entry_bound (by unfold stationPrefixPerturbedSkew; positivity) (fun i j => ?_)
    change |stationSkew raw raw i j - J i j| ≤ _
    rw [← hIdealGram]
    exact skewDifference_le (hRaw i) (hRaw j) (hIdeal i) (hIdeal j) hM hη
      (hNorm i) (hNorm j) (hData i).2.1 (hData j).2.1
  obtain ⟨B, hB, hGram⟩ := stationCanonicalSkew_correct E hE
    (le_trans (mul_le_mul_of_nonneg_left hEbound (by positivity)) hSmall)
  have hBρ : ‖B - 1‖ ≤ ρ := hB.trans (mul_le_mul_of_nonneg_left hEbound (by positivity))
  have hCongr : Bᵀ * stationSkew raw raw * B = J := by
    change Bᵀ * (J + E) * B = J at hGram
    have hSum : J + E = stationSkew raw raw := by
      change J + (stationSkew raw raw - J) = stationSkew raw raw
      abel
    simpa only [hSum] using hGram
  let installed (j : AxisIndex ι) : Amp := ∑ i, B i j • raw i
  have hAE (j) : installed j =ᵐ[volume] ∑ i, B i j • raw i := EventuallyEq.rfl
  have hInst (i) : Amplitude (installed i) := (stationAxis_sum raw hRaw (fun j => B j i)).1
  have hLeft := congrArg Matrix.transpose (stationPair_mul hRaw hRaw B hAE).2
  rw [Matrix.transpose_mul, stationSkew_transpose, stationSkew_transpose,
    Matrix.mul_neg, neg_inj] at hLeft
  have hInstGram : stationSkew installed installed = J := by
    rw [← (stationPair_mul hRaw hInst B hAE).2, ← hLeft]
    exact hCongr
  have hEta : η ≤ ε := by
    have hρ : 0 ≤ ρ := (norm_nonneg _).trans hBρ
    change η + (Fintype.card (AxisIndex ι) : ℝ) * (M + η) * ρ ≤ ε at hError
    linarith [show 0 ≤ (Fintype.card (AxisIndex ι) : ℝ) * (M + η) * ρ by positivity]
  refine ⟨installed, ⟨hε, fun i => ?_, B, hBρ.trans hMatrix, hCongr, hAE⟩,
    shift_of_skew hInst hInstGram⟩
  exact ⟨hIdeal i, hRaw i, ⟨(hData i).1, (hData i).2.1.trans hEta,
    (hData i).2.2.1, (hData i).2.2.2.trans hEta⟩,
    correctedAxis_error ideal raw B hIdeal hRaw hNorm hEnergy hData hBρ hError i⟩

end QG.Scalar.Measurements.Stations
