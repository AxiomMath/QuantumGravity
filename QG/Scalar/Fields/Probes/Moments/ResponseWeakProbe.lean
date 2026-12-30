import QG.Scalar.Fields.Probes.Moments.ResponseWeakPlacement
import QG.Scalar.Fields.Probes.Moments.ResponseCutStonePrice

/-! The exact cut Stone insertion on the incoming placement error. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

/-- A strongly summed placement difference supported on the upper
    squared-momentum projection fixes the strict lower cut. -/
theorem response_weak_placement_low_of_blocks {H : Hilbert} {ι : Type*}
    (S : Sectors H) (U : Unitary H H) {J : ℝ} (term : ι → Op H)
    (hSum : ∀ v, HasSum (fun i => term i v) (U v - v))
    (hInput : ∀ i v, term i (responseSquareCut S J v) = term i v) (v : H.E) :
    U ((responseSquareObservable.spectral S).P (Iio J) v) =
      (responseSquareObservable.spectral S).P (Iio J) v := by
  let E := responseSquareObservable.spectral S
  let u := E.P (Iio J) v
  have hDisjoint : Ici J ∩ Iio J = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro e ⟨he, he'⟩
    exact (not_lt_of_ge (show J ≤ e from he)) (show e < J from he')
  have hZero : responseSquareCut S J u = 0 := by
    change E.P (Ici J) (E.P (Iio J) v) = 0
    rw [← mul_apply_eq_comp, ← E.inter _ _ measurableSet_Ici measurableSet_Iio, hDisjoint]
    exact (lawZero E MeasurableSet.empty v).mp measure_empty
  have hTerm (i : ι) : term i u = 0 :=
    (hInput i u).symm.trans (by rw [hZero, map_zero])
  have h : HasSum (fun _ : ι => (0 : H.E)) (U u - u) := by
    simpa only [hTerm] using hSum u
  exact sub_eq_zero.mp (h.unique hasSum_zero)

/-- Splitting the free-energy symbol at weight `M` transfers norm
    precision to the graph of the actual order-one Stone price. -/
private theorem response_power_one_of_high_graph {H : Hilbert} (E : Spectrum H)
    (hE : E.nonnegative) {q M : ℝ} (hq : 1 ≤ q) (hM : 1 ≤ M)
    {v y : H.E} (hy : Graph (E.power q) v y) :
    E.graphBound 1 v (M * ‖v‖ + M ^ (1-q) * ‖y‖) := by
  have hMp : 0 < M := zero_lt_one.trans_le hM
  let t : ℝ := M ^ (1-q)
  have ht : 0 ≤ t := Real.rpow_nonneg hMp.le _
  let f : ℝ → ℂ := fun e => (M : ℂ) + (t : ℂ) * powerSymbol q e
  have hf : Measurable f := measurable_const.add (measurable_const.mul (powerMeas q))
  have hg : Graph (E.mult f) v ((M : ℂ) • v + (t : ℂ) • y) :=
    graphAdd measurable_const (measurable_const.mul (powerMeas q))
      (graphConst E v (M : ℂ)) (graphSmul (powerMeas q) hy (t : ℂ))
  have hd : ∀ᵐ e ∂E.law v, ‖powerSymbol 1 e‖ ≤ 1 * ‖f e‖ := by
    filter_upwards [positiveAE hE v] with e he
    have he' : 0 < 1 + e := by linarith
    have hPow : 0 ≤ (1 + e) ^ q := Real.rpow_nonneg he'.le _
    have hSum : 0 ≤ M + t * (1 + e) ^ q := add_nonneg hMp.le (mul_nonneg ht hPow)
    simp only [f, powerSymbol, Real.rpow_one, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      one_mul, Complex.norm_real, Real.norm_of_nonneg he'.le, Real.norm_of_nonneg hSum]
    rcases le_or_gt (1 + e) M with hlow | hhigh
    · exact hlow.trans (le_add_of_nonneg_right (mul_nonneg ht hPow))
    · have hRatio : (1+e) ^ (1-q) ≤ t :=
        Real.rpow_le_rpow_of_nonpos hMp hhigh.le (sub_nonpos.mpr hq)
      have hWeight : 1 + e = (1+e) ^ (1-q) * (1+e) ^ q := by
        rw [← Real.rpow_add he', sub_add_cancel, Real.rpow_one]
      calc
        _ ≤ t * (1+e) ^ q := hWeight.trans_le (mul_le_mul_of_nonneg_right hRatio hPow)
        _ ≤ M + t * (1+e) ^ q := le_add_of_nonneg_left hMp.le
  obtain ⟨z, hz, hzn⟩ := graphOfDomination (powerMeas 1) hf hg zero_le_one hd
  refine ⟨z, hz, hzn.trans ?_⟩
  rw [one_mul]
  exact (norm_add_le _ _).trans_eq (by
    simp only [norm_smul, Complex.norm_real, Real.norm_of_nonneg hMp.le, Real.norm_of_nonneg ht, t])

/-- The squared-momentum enclosure gives a true incoming Stone graph,
    with a tunable intermediate free-energy weight. The polynomial term
    uses the high graph of the same difference on which the probe acts. -/
theorem response_weak_placement_cut_stone {c : Constants} {H : Hilbert}
    (S : Sectors H) (a : Shear c) (B : WhiteBasis) {f : Amp} (hf : Amplitude f)
    (h₁ : Amplitude (weightAmp (labelWeight 1) f))
    (h₀ : Amplitude (weightAmp (labelWeight 0) f)) :
    ∃ C ≥ (0 : ℝ), ∀ (U : Unitary H H) {α J η q M : ℝ}, 0 < η → α + η ≤ J →
      1 ≤ q → 1 ≤ M →
      (∀ v, U ((responseSquareObservable.spectral S).P (Iio J) v) =
        (responseSquareObservable.spectral S).P (Iio J) v) →
      ∀ (k : ℕ) {v z y : H.E}, Graph (responseSquareMoment S α k) v z →
        Graph ((S.fock c.hbar).energy.power q) (U v - v) y →
        ∃ d, Graph (generators a S B f).1.operator (U v - v) d ∧
          ‖d‖ ≤ C * (M * (2 * (η ^ k)⁻¹ * ‖z‖) + M ^ (1-q) * ‖y‖) := by
  obtain ⟨C, hC, hStone⟩ := response_cut_stone_price a S B hf h₁ h₀
  refine ⟨C, hC, ?_⟩
  intro U α J η q M hη hGap hq hM hFix k v z y hz hy
  have hGapNorm := (response_weak_placement_one_end S U hη hGap hFix k hz).1
  have hE := (S.energyScale c.quantum).nonnegative
  obtain ⟨w, hw, hwn⟩ := response_power_one_of_high_graph _ hE hq hM hy
  obtain ⟨d, hd, hdn⟩ := hStone _ _ hw
  refine ⟨d, hd, hdn.trans (mul_le_mul_of_nonneg_left (hwn.trans ?_) hC)⟩
  exact add_le_add (mul_le_mul_of_nonneg_left hGapNorm (zero_le_one.trans hM)) le_rfl

/-- The complete two-end estimate for a genuine Stone insertion. The
    higher free-energy graph is tested on each input, and the outgoing
    squared-momentum moment is tested on the actual unplaced Stone output. -/
theorem response_weak_placement_cut_stone_two_ends {c : Constants} {H : Hilbert}
    (S : Sectors H) (a : Shear c) (B : WhiteBasis) {f : Amp} (hf : Amplitude f)
    (h₁ : Amplitude (weightAmp (labelWeight 1) f))
    (h₀ : Amplitude (weightAmp (labelWeight 0) f)) :
    ∃ C ≥ (0 : ℝ), ∀ (U : Unitary H H) {α β J η₁ η₂ q M : ℝ},
      0 < η₁ → 0 < η₂ → α + η₁ ≤ J → β + η₂ ≤ J →
      1 ≤ q → 1 ≤ M →
      (∀ v, U ((responseSquareObservable.spectral S).P (Iio J) v) =
        (responseSquareObservable.spectral S).P (Iio J) v) →
      ∀ (k₁ k₂ : ℕ) {v b z₁ z₂ y y' : H.E},
        Graph ((S.fock c.hbar).energy.power q) v y →
        Graph ((S.fock c.hbar).energy.power q) (U v) y' →
        Graph (generators a S B f).1.operator v b →
        Graph (responseSquareMoment S α k₁) v z₁ →
        Graph (responseSquareMoment S β k₂) b z₂ →
        ∃ b', Graph (generators a S B f).1.operator (U v) b' ∧
          ‖U.symm b' - b‖ ≤
            C * (M * (2 * (η₁ ^ k₁)⁻¹ * ‖z₁‖) + M ^ (1-q) * (‖y'‖ + ‖y‖)) +
              2 * (η₂ ^ k₂)⁻¹ * ‖z₂‖ := by
  obtain ⟨C, hC, hStone⟩ := response_weak_placement_cut_stone S a B hf h₁ h₀
  refine ⟨C, hC, ?_⟩
  intro U α β J η₁ η₂ q M hη₁ hη₂ hGap₁ hGap₂ hq hM hFix k₁ k₂ v b z₁ z₂ y y' hy hy' hb hz₁ hz₂
  obtain ⟨d, hd, hdn⟩ := hStone U hη₁ hGap₁ hq hM hFix k₁ hz₁ (graphSub hy' hy)
  have hAdd := graphMem.mpr ((generators a S B f).1.operator.graph.add_mem
    (graphMem.mp hd) (graphMem.mp hb))
  have hPlaced : Graph (generators a S B f).1.operator (U v) (d + b) := by
    simpa only [Prod.fst_add, Prod.snd_add, sub_add_cancel] using hAdd
  refine ⟨d + b, hPlaced, ?_⟩
  have hProbe := (response_weak_placement_probe S U (generators a S B f).1.operator
    hη₂ hGap₂ hFix k₂ hb hPlaced hz₂).2
  rw [add_sub_cancel_right] at hProbe
  refine hProbe.trans (add_le_add ?_ le_rfl)
  refine hdn.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hC)
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.rpow_nonneg (zero_le_one.trans hM) _)

/-- Transport the exact two-end bound by the installed field map. The
    outgoing square moment is evaluated on the physical probe output
    pulled back to the cut coordinates. The constant is unchanged. -/
theorem response_weak_placement_physical_stone_two_ends {c : Constants} {x : Realized c}
    (w : Field x) (S : Sectors x.H) (a : Shear c) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) {f : Amp} (hf : Amplitude f)
    (h₁ : Amplitude (weightAmp (labelWeight 1) f))
    (h₀ : Amplitude (weightAmp (labelWeight 0) f)) :
    ∃ C ≥ (0 : ℝ), ∀ (U : Unitary x.H x.H) {α β J η₁ η₂ q M : ℝ},
      0 < η₁ → 0 < η₂ → α + η₁ ≤ J → β + η₂ ≤ J →
      1 ≤ q → 1 ≤ M →
      (∀ v, U ((responseSquareObservable.spectral S).P (Iio J) v) =
        (responseSquareObservable.spectral S).P (Iio J) v) →
      ∀ (k₁ k₂ : ℕ) {v b z₁ z₂ y y' : x.H.E},
        Graph ((S.fock c.hbar).energy.power q) v y →
        Graph ((S.fock c.hbar).energy.power q) (U v) y' →
        Graph (w.Φ f).operator (x.J v) b →
        Graph (responseSquareMoment S α k₁) v z₁ →
        Graph (responseSquareMoment S β k₂) (x.J.symm b) z₂ →
        ∃ b', Graph (w.Φ f).operator (x.J (U v)) b' ∧
          ‖x.J (U.symm (x.J.symm b')) - b‖ ≤
            C * (M * (2 * (η₁ ^ k₁)⁻¹ * ‖z₁‖) + M ^ (1-q) * (‖y'‖ + ‖y‖)) +
              2 * (η₂ ^ k₂)⁻¹ * ‖z₂‖ := by
  obtain ⟨C, hC, hStone⟩ := response_weak_placement_cut_stone_two_ends S a B hf h₁ h₀
  refine ⟨C, hC, ?_⟩
  intro U α β J η₁ η₂ q M hη₁ hη₂ hGap₁ hGap₂ hq hM hFix k₁ k₂ v b z₁ z₂ y y' hy hy' hb hz₁ hz₂
  have hCut : Graph (generators a S B f).1.operator v (x.J.symm b) := by
    apply (field_graph x a S B hx w hf freqMeas _ _).mpr
    rw [x.J.apply_symm_apply]
    exact hb
  obtain ⟨b', hb', hbn⟩ := hStone U hη₁ hη₂ hGap₁ hGap₂ hq hM hFix k₁ k₂ hy hy' hCut hz₁ hz₂
  have hPhys : Graph (w.Φ f).operator (x.J (U v)) (x.J b') :=
    (field_graph x a S B hx w hf freqMeas _ _).mp hb'
  refine ⟨x.J b', hPhys, ?_⟩
  rw [x.J.symm_apply_apply, ← x.J.apply_symm_apply b, ← map_sub, x.J.norm_map]
  exact hbn

end QG.Scalar.Fields
