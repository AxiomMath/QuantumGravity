import QG.Boson.Cone
import QG.Boson.Diagonal
import QG.Scalar.Scattering.LowerClock.LowerClockGate
import QG.Spectral.Continuous
import QG.Spectral.Core

/-! The squared-momentum test at the two ends of a physical placement. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap

namespace QG.Scalar.Fields
open ScalarModel Recognition QG.Boson QG.Spectral
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate
open private boundedAdd from QG.Spectral.Continuous

/-- The cut-frame observable `Σ = dΓ(|k|²)` used by the placement test. -/
def responseSquareObservable : ShellObservable ℝ where
  value n k := ∑ j : Fin n, ‖k j‖ ^ (2 : ℕ)
  measurable _ := Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).norm.pow_const _
  perm _ σ k := Equiv.sum_comp σ (fun i => ‖k i‖ ^ (2 : ℕ))

/-- The sharp multiplier enclosing the displaced support at one
    placement end. Its threshold is in the physical cut frame. -/
def responseSquareCut {H : Hilbert} (S : Sectors H) (J : ℝ) : Op H :=
  (responseSquareObservable.spectral S).P (Ici J)

/-- The centered moment is a maximal spectral graph of the same `Σ`
    resolution as the sharp placement test. -/
def responseSquareMoment {H : Hilbert} (S : Sectors H) (a : ℝ) (k : ℕ) :
    PartialOp H :=
  (responseSquareObservable.spectral S).mult (fun e : ℝ => (((e-a)^k : ℝ) : ℂ))

private theorem response_squareMoment_measurable (a : ℝ) (k : ℕ) :
    Measurable (fun e : ℝ => (((e-a)^k : ℝ) : ℂ)) := by fun_prop

/-- Markov's inequality at the strict physical square gap. -/
theorem response_square_gap_bound {H : Hilbert} (S : Sectors H) {a J η : ℝ} (hη : 0 < η)
    (hGap : a + η ≤ J) (k : ℕ) {v z : H.E}
    (hz : Graph (responseSquareMoment S a k) v z) :
    ‖responseSquareCut S J v‖ ≤ (η ^ k)⁻¹ * ‖z‖ := by
  let spectrum := responseSquareObservable.spectral S
  let g (e : ℝ) : ℂ := (((e-a)^k : ℝ) : ℂ)
  have hg : Measurable g := response_squareMoment_measurable a k
  have hI := indBB (measurableSet_Ici (a := J))
  have hPos : 0 < η ^ k := pow_pos hη _
  have hDom : ∀ᵐ e ∂spectrum.law v, ‖ind (Ici J) e‖ ≤ (η ^ k)⁻¹ * ‖g e‖ := by
    refine ae_of_all _ fun e => ?_
    by_cases he : e ∈ Ici J
    · have hη' : η ≤ e - a := by linarith [show J ≤ e from he]
      have hPos' : 0 ≤ (e-a)^k := pow_nonneg (hη.le.trans hη') _
      simp only [ind, indicator_of_mem he, Pi.one_apply, norm_one, g, Complex.norm_real,
        Real.norm_of_nonneg hPos']
      calc
        1 = (η ^ k)⁻¹ * η ^ k := (inv_mul_cancel₀ hPos.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη.le hη' _) (by positivity)
    · simp only [ind, indicator_of_notMem he, norm_zero]
      positivity
  obtain ⟨w, hw, hwn⟩ := graphOfDomination hI.1 hg hz (inv_nonneg.mpr hPos.le) hDom
  rw [graphUnique hw (graphBounded spectrum hI v), boundedInd spectrum measurableSet_Ici] at hwn
  exact hwn

private theorem response_square_enclosure {H : Hilbert} (S : Sectors H) (J : ℝ) (v : H.E) :
    (responseSquareObservable.spectral S).P (Iio J) v + responseSquareCut S J v = v := by
  let spectrum := responseSquareObservable.spectral S
  have h : ind (Iio J) + ind (Ici J) = (1 : ℝ → ℂ) := by
    ext e
    by_cases he : e < J
    · simp [ind, he, not_le_of_gt he]
    · simp [ind, he, le_of_not_gt he]
  change spectrum.P (Iio J) v + spectrum.P (Ici J) v = v
  rw [← boundedInd spectrum measurableSet_Iio, ← boundedInd spectrum measurableSet_Ici,
    ← boundedAdd spectrum (indBB measurableSet_Iio) (indBB measurableSet_Ici),
    h, boundedOne]

/-- One installed low-square identity is sufficient for both signs of the
    same unitary. The centered moment is evaluated on the actual column. -/
theorem response_weak_placement_one_end {H : Hilbert} (S : Sectors H)
    (U : Unitary H H) {a J η : ℝ} (hη : 0 < η) (hGap : a + η ≤ J)
    (hFix : ∀ v, U ((responseSquareObservable.spectral S).P (Iio J) v) =
      (responseSquareObservable.spectral S).P (Iio J) v)
    (k : ℕ) {v z : H.E} (hz : Graph (responseSquareMoment S a k) v z) :
    ‖U v - v‖ ≤ 2 * (η ^ k)⁻¹ * ‖z‖ ∧
      ‖U.symm v - v‖ ≤ 2 * (η ^ k)⁻¹ * ‖z‖ := by
  have hTail := response_square_gap_bound S hη hGap k hz
  have hLow := response_square_enclosure S J v
  have hOne (V : Unitary H H)
      (hV : V ((responseSquareObservable.spectral S).P (Iio J) v) =
        (responseSquareObservable.spectral S).P (Iio J) v) :
      ‖V v - v‖ ≤ 2 * (η ^ k)⁻¹ * ‖z‖ := by
    have hEq : V v - v = V (responseSquareCut S J v) - responseSquareCut S J v := by
      conv_lhs => rw [← hLow, map_add, hV]
      abel
    rw [hEq]
    calc
      _ ≤ ‖V (responseSquareCut S J v)‖ + ‖responseSquareCut S J v‖ := norm_sub_le _ _
      _ = 2 * ‖responseSquareCut S J v‖ := by rw [V.norm_map, two_mul]
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hTail (by norm_num)
  exact ⟨hOne U (hFix v), hOne U.symm (U.symm_apply_eq.mpr (hFix v).symm)⟩

private theorem response_square_le_energy {c : Constants} {n : ℕ} (k : Shell n) :
    responseSquareObservable.value n k ≤ ((freeTotal c.hbar k).1 / c.hbar)^2 := by
  have he : (freeTotal c.hbar k).1 = c.hbar * ∑ i : Fin n, ‖k i‖ := by
    unfold freeTotal
    simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, Finset.mul_sum]
  rw [he, mul_div_cancel_left₀ _ c.quantum.ne']
  exact Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i : Fin n => ‖k i‖)
    fun i _ => norm_nonneg (k i)

/-- An undisplaced retained free-energy column strictly below the square
    gap has no selector leakage. There is no loss in the cap. -/
theorem response_square_cut_zero_of_boundedEnergy {c : Constants} {x : Realized c}
    {S : Sectors x.H} (hF : x.F = S.fock c.hbar) {J R : ℝ}
    (hR : (R/c.hbar)^2 < J) {v : x.H.E} (hv : boundedEnergy x R v) :
    responseSquareCut S J v = 0 := by
  apply S.ext
  intro n
  have he := energy_wave (x := x) (measurableSet_Iic (a := R)) n v
  rw [hv, hF] at he
  filter_upwards [responseSquareObservable.spectral_event S _ measurableSet_Ici n v, he,
    S.wave_smul n (0 : ℂ) (0 : x.H.E)] with k hs he h0
  have hw : S.wave n (0 : x.H.E) k = 0 := by simpa using h0
  change S.wave n ((responseSquareObservable.spectral S).P (Ici J) v) k = S.wave n 0 k
  rw [hs, hw]
  by_cases hk : responseSquareObservable.value n k ∈ Ici J
  · have hEn : ¬ (freeTotal c.hbar k).1 ∈ Iic R := by
      intro hE
      have hNonnegative : 0 ≤ (freeTotal c.hbar k).1 := by
        rw [freeTotal_time]
        exact Finset.sum_nonneg fun i _ => mul_nonneg c.quantum.le (norm_nonneg (k i))
      have hMono := pow_le_pow_left₀ (div_nonneg hNonnegative c.quantum.le)
        (div_le_div_of_nonneg_right hE c.quantum.le) 2
      exact (not_lt_of_ge (hk.trans ((response_square_le_energy (c := c) k).trans hMono))) hR
    rw [ite_eq_left hk]
    simpa only [Fock.wave, Sectors.fock, ite_eq_right hEn] using he
  · rw [ite_eq_right hk]

/-- The retained low-energy column is fixed in both orientations of the
    same placement. The cut-frame gap is strict at the top of the cap. -/
theorem response_weak_placement_low_identity {c : Constants} {x : Realized c}
    {S : Sectors x.H} (hF : x.F = S.fock c.hbar) (U : Unitary x.H x.H)
    {J R : ℝ} (hR : (R / c.hbar)^2 < J)
    (hFix : ∀ v, U ((responseSquareObservable.spectral S).P (Iio J) v) =
      (responseSquareObservable.spectral S).P (Iio J) v)
    {v : x.H.E} (hv : boundedEnergy x R v) : U v = v ∧ U.symm v = v := by
  have hLow := response_square_enclosure S J v
  rw [response_square_cut_zero_of_boundedEnergy hF hR hv, add_zero] at hLow
  have hForward := hFix v
  rw [hLow] at hForward
  exact ⟨hForward, U.symm_apply_eq.mpr hForward.symm⟩

/-- The two ends in the face bound, also valid for a bounded derivative letter on a
retained band. Each end uses its own centered moment. -/
theorem response_weak_placement_two_ends {H : Hilbert} (S : Sectors H)
    (U : Unitary H H) (B : Op H) {a₁ a₂ J η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (hGap₁ : a₁ + η₁ ≤ J) (hGap₂ : a₂ + η₂ ≤ J)
    (hFix : ∀ v, U ((responseSquareObservable.spectral S).P (Iio J) v) =
      (responseSquareObservable.spectral S).P (Iio J) v)
    (k₁ k₂ : ℕ) {v z₁ z₂ : H.E}
    (hz₁ : Graph (responseSquareMoment S a₁ k₁) v z₁)
    (hz₂ : Graph (responseSquareMoment S a₂ k₂) (B v) z₂) :
    ‖U.symm (B (U v)) - B v‖ ≤
      ‖B‖ * (2 * (η₁ ^ k₁)⁻¹ * ‖z₁‖) + 2 * (η₂ ^ k₂)⁻¹ * ‖z₂‖ := by
  have h₁ := (response_weak_placement_one_end S U hη₁ hGap₁ hFix k₁ hz₁).1
  have h₂ := (response_weak_placement_one_end S U hη₂ hGap₂ hFix k₂ hz₂).2
  have hEq : U.symm (B (U v)) - B v =
      U.symm (B (U v - v)) + (U.symm (B v) - B v) := by
    rw [map_sub, map_sub]
    abel
  rw [hEq]
  refine (norm_add_le _ _).trans (add_le_add ?_ h₂)
  rw [U.symm.norm_map]
  exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))

/-- The two ends for a generator or field insertion. Graph membership
    at the original and placed inputs gives membership for their difference.
    The incoming error is measured after the probe and the outgoing error
    uses the centered square moment of the unplaced probe output. -/
theorem response_weak_placement_probe {H : Hilbert} (S : Sectors H)
    (U : Unitary H H) (B : PartialOp H) {a J η : ℝ} (hη : 0 < η) (hGap : a + η ≤ J)
    (hFix : ∀ v, U ((responseSquareObservable.spectral S).P (Iio J) v) =
      (responseSquareObservable.spectral S).P (Iio J) v)
    (k : ℕ) {v b placed z : H.E} (hb : Graph B v b) (hPlaced : Graph B (U v) placed)
    (hz : Graph (responseSquareMoment S a k) b z) :
    Graph B (U v - v) (placed - b) ∧
      ‖U.symm placed - b‖ ≤ ‖placed - b‖ + 2 * (η ^ k)⁻¹ * ‖z‖ := by
  refine ⟨graphSub hPlaced hb, ?_⟩
  have hout := (response_weak_placement_one_end S U hη hGap hFix k hz).2
  have hEq : U.symm placed - b = U.symm (placed - b) + (U.symm b - b) := by
    rw [map_sub]
    abel
  rw [hEq]
  exact (norm_add_le _ _).trans (add_le_add (le_of_eq (U.symm.norm_map _)) hout)

/-- Uniform centered-moment decay on both actual ends gives every inverse
    power for a contractive wait. The polynomial prefactor exponent is
    independent of the moment order, while its constant may depend on it. -/
theorem response_weak_placement_rapid {H : Hilbert} {ι : Type*} (S : Sectors H)
    (L : ι → ℝ) (hL : ∀ i, 1 ≤ L i) (U : ι → Unitary H H) (B : ι → Op H)
    (hB : ∀ i, ‖B i‖ ≤ 1) (a₁ a₂ J : ι → ℝ) {η δ p : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) (hGap₁ : ∀ i, a₁ i + η ≤ J i)
    (hGap₂ : ∀ i, a₂ i + η ≤ J i)
    (hFix : ∀ i v, U i ((responseSquareObservable.spectral S).P (Iio (J i)) v) =
      (responseSquareObservable.spectral S).P (Iio (J i)) v)
    (v : ι → H.E) (C : ℕ → ℝ) (hC : ∀ k, 0 ≤ C k)
    (hMoments : ∀ k i, ∃ z₁ z₂,
      Graph (responseSquareMoment S (a₁ i) k) (v i) z₁ ∧
      Graph (responseSquareMoment S (a₂ i) k) (B i (v i)) z₂ ∧
      ‖z₁‖ ≤ C k * L i ^ (p - δ * k) ∧ ‖z₂‖ ≤ C k * L i ^ (p - δ * k)) :
    ∀ m : ℝ, ∃ K ≥ 0, ∀ i, ‖(U i).symm (B i (U i (v i))) - B i (v i)‖ ≤
      K * L i ^ (-m) := by
  intro m
  obtain ⟨k, hk⟩ := exists_nat_gt ((p + m) / δ)
  have hExponent : p - δ * (k : ℝ) ≤ -m := by
    have h := (div_lt_iff₀ hδ).mp hk
    linarith
  let D := 2 * (η ^ k)⁻¹
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨2 * D * C k, mul_nonneg (mul_nonneg (by norm_num) hD) (hC k), fun i => ?_⟩
  obtain ⟨z₁, z₂, hz₁, hz₂, hNorm₁, hNorm₂⟩ := hMoments k i
  have hTail := response_weak_placement_two_ends S (U i) (B i) hη hη
    (hGap₁ i) (hGap₂ i) (hFix i) k k hz₁ hz₂
  change ‖(U i).symm (B i (U i (v i))) - B i (v i)‖ ≤
    ‖B i‖ * (D * ‖z₁‖) + D * ‖z₂‖ at hTail
  refine hTail.trans ?_
  have hScale := Real.rpow_le_rpow_of_exponent_le (hL i) hExponent
  have hFirst := mul_le_mul_of_nonneg_left
    (hNorm₁.trans (mul_le_mul_of_nonneg_left hScale (hC k))) hD
  have hSecond := mul_le_mul_of_nonneg_left
    (hNorm₂.trans (mul_le_mul_of_nonneg_left hScale (hC k))) hD
  have hOp : ‖B i‖ * (D * ‖z₁‖) ≤ D * ‖z₁‖ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hB i) (mul_nonneg hD (norm_nonneg _))
  exact (add_le_add (hOp.trans hFirst) hSecond).trans_eq (by ring)

end QG.Scalar.Fields
