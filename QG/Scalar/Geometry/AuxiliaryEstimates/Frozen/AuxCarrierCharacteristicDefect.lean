import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierProductLimit
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCompressionDefect
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierAccelerationPrice

/-! The actual velocity equation converges to the pointwise reduced
velocity equation at the low jet orders used by the characteristics. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private cutDensity_measurable cutWeightBound weightedCut_enorm weightedCut_memLp from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderSource
open private cylinderWeightedMode_measurable_of_pair from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCutReadoutTail
open private evalMode_add from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxResidualModes

private theorem eLpNorm_cylinderWeightedEnvelopeJet_le {d : ℕ}
    (I : Fin d → Index) (S : Finset (Fin d)) (hS : S.card ≤ 2)
    {f : PhaseFrequency → ℂ} (hf : Measurable f) :
    eLpNorm (cylinderWeightedMode 2 (fun l k => cylinderEnvelopeJet I S f (l,k))) 2 phaseFrequencyMeasure ≤
      eLpNorm (cylinderWeightedMode 3 (fun l k => f (l,k))) 2 phaseFrequencyMeasure := by
  apply eLpNorm_mono (cylinderWeightedMode_measurable_of_pair 2
    (cylinderEnvelopeJet_measurable I S hf)).aestronglyMeasurable
  intro p
  let A : ℝ := 1 + (p.1 : ℝ)^2 + ‖p.2‖^2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hj := norm_cylinderEnvelopeJet_le I S (s := 1) hS f p
  change ‖((A ^ 2 : ℝ) : ℂ) * cylinderEnvelopeJet I S f p‖ ≤ ‖((A ^ (2+1) : ℝ) : ℂ) * f p‖
  rw [norm_mul, pow_add, Complex.ofReal_mul, mul_assoc, norm_mul]
  exact mul_le_mul_of_nonneg_left hj (norm_nonneg _)

/-- A single constant converts the cutoff L² norm to the physical value
and low ordinary envelope derivatives. The cutoff loss is explicit. -/
theorem exists_evalMode_cylinderCut_lowJets_le : ∃ K : ℝ≥0∞, K < ∞ ∧
    ∀ {d : ℕ} (I : Fin d → Index) (S : Finset (Fin d)) (_hS : S.card ≤ 2)
      (n : ℕ) (v : CylinderL2) (Q θ : ℝ) (x : Space3),
      let F (l : ℤ) (k : Space3) := cylinderEnvelopeJet I S (cylinderCut n v) (l,k)
      ‖evalMode Q F θ x‖ₑ ≤ K * ‖cutWeightBound 3 n‖ₑ * ‖v‖ₑ := by
  obtain ⟨K,hK,hb⟩ := exists_developedSource_cylinderL2_constant
  let C := ‖(auxFourierNormalization : ℂ)‖ₑ
  refine ⟨C*K, ENNReal.mul_lt_top enorm_lt_top hK, ?_⟩
  intro d I S hS n v Q θ x F
  have hf : Measurable (⇑(cylinderCut n v)) := (Lp.stronglyMeasurable (cylinderCut n v)).measurable
  have hg (l : ℤ) : Measurable (F l) := (cylinderEnvelopeJet_measurable I S hf).comp
    (measurable_const.prodMk measurable_id)
  refine (evalMode_enorm_le (s := 0) Q θ x (fun l => (hg l).aestronglyMeasurable)).trans ?_
  refine (mul_le_mul' le_rfl ((le_max_left _ _).trans (hb 0 hg))).trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul' le_rfl (mul_le_mul' le_rfl
    ((eLpNorm_cylinderWeightedEnvelopeJet_le I S hS hf).trans (weightedCut_enorm 3 n v)))

/-- For each common order-eight acceleration bound, the actual time
compression error has arbitrarily small value and first envelope
derivatives. The cutoff threshold is independent of spatial position,
phase, and the particular reached state. -/
theorem eventually_evalMode_timeCompression_lowJets_le {η : ℝ} (hη : 0 < η)
    {G : ℝ≥0∞} (hG : G < ∞) :
    ∀ᶠ n : ℕ in atTop, ∀ (a : CylinderL1) (f : CylinderL2),
      ‖a‖ ≤ 1/2 →
      eLpNorm (cylinderWeightedMode 4 (fun l k => f (l,k))) 2 phaseFrequencyMeasure ≤ G →
      ∀ {d : ℕ} (I : Fin d → Index) (S : Finset (Fin d)), S.card ≤ 2 →
        ∀ Q θ x,
        let P := cylinderCut n
        let e := Ring.inverse (cylinderTimeBlock n a) (P (f + cylinderConvolution a f)) - P f
        ‖evalMode Q (fun l k => cylinderEnvelopeJet I S e (l,k)) θ x‖ₑ ≤ ENNReal.ofReal η := by
  obtain ⟨K,hK,hb⟩ := exists_evalMode_cylinderCut_lowJets_le
  let b (n : ℕ) : ℝ := 1 + (n : ℝ)^2
  have hbase : Tendsto b atTop atTop :=
    tendsto_atTop_add_const_left _ 1 ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun n => (8 * K.toReal * G.toReal) * (b n)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hbase).const_mul (8 * K.toReal * G.toReal)
  filter_upwards [hlim.eventually_lt_const hη] with n hn
  intro a f ha hf d I S hS Q θ x P e
  obtain ⟨hProj,_⟩ := cylinderTimeBlock_inverse_projected n a (ha.trans_lt (by norm_num))
    (f + cylinderConvolution a f)
  have he : P e = e := by
    dsimp only [e, P]
    rw [map_sub, hProj, cylinderCut_idem]
  have hNorm := (enorm_cylinderTimeBlock_inverse_undivided_sub_cut_le n 4 a ha f).trans
    (mul_le_mul' le_rfl hf)
  have hRead := hb I S hS n e Q θ x
  change ‖evalMode Q (fun l k => cylinderEnvelopeJet I S (P e) (l,k)) θ x‖ₑ ≤ _ at hRead
  rw [he] at hRead
  refine hRead.trans ((mul_le_mul' le_rfl hNorm).trans ?_)
  have hb₀ : 0 < b n := by dsimp [b]; positivity
  have hW : ‖cutWeightBound 3 n‖ ≤ 8 * (b n)^3 := by
    rw [cutWeightBound, Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ (2 * b n)^3 := pow_le_pow_left₀ (by positivity) (by dsimp [b]; linarith) 3
      _ = _ := by ring
  have hCancel : cutWeightBound 3 n * (((1 + (n : ℝ)^2)^4)⁻¹) ≤ 8 * (b n)⁻¹ := by
    have h := mul_le_mul_of_nonneg_right hW (inv_nonneg.mpr (pow_nonneg hb₀.le 4))
    rw [Real.norm_of_nonneg (by dsimp [cutWeightBound]; positivity)] at h
    have heq : 8 * b n ^ 3 * (b n ^ 4)⁻¹ = 8 * (b n)⁻¹ := by field_simp
    exact h.trans_eq heq
  have hFin : K * ‖cutWeightBound 3 n‖ₑ *
      (ENNReal.ofReal (((1 + (n : ℝ)^2)^4)⁻¹) * G) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hK.ne enorm_ne_top)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG.ne)
  have hreal : (K * ‖cutWeightBound 3 n‖ₑ *
      (ENNReal.ofReal (((1 + (n : ℝ)^2)^4)⁻¹) * G)).toReal ≤ η := by
    simp only [ENNReal.toReal_mul, toReal_enorm,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ (((1 + (n : ℝ)^2)^4)⁻¹))]
    rw [Real.norm_of_nonneg (by dsimp [cutWeightBound]; positivity)]
    calc
      _ = (K.toReal * G.toReal) * (cutWeightBound 3 n * (((1 + (n : ℝ)^2)^4)⁻¹)) := by ring
      _ ≤ (K.toReal * G.toReal) * (8 * (b n)⁻¹) := mul_le_mul_of_nonneg_left hCancel (by positivity)
      _ = (8 * K.toReal * G.toReal) * (b n)⁻¹ := by ring
      _ ≤ η := hn.le
  simpa only [ENNReal.ofReal_toReal hFin] using ENNReal.ofReal_le_ofReal hreal

/-- The full characteristic error includes the discarded outer Fourier
tail as well as the time-compression error. Both are small in physical
low jets with one cutoff threshold over all reached inputs and times. -/
theorem eventually_evalMode_compressedVelocity_error_lowJets_le {η : ℝ} (hη : 0 < η)
    {G : ℝ≥0∞} (hG : G < ∞) :
    ∀ᶠ n : ℕ in atTop, ∀ (a : CylinderL1) (f : CylinderL2),
      ‖a‖ ≤ 1/2 →
      eLpNorm (cylinderWeightedMode 4 (fun l k => f (l,k))) 2 phaseFrequencyMeasure ≤ G →
      ∀ {d : ℕ} (I : Fin d → Index) (S : Finset (Fin d)), S.card ≤ 2 →
        ∀ Q θ x,
        let P := cylinderCut n
        let e := Ring.inverse (cylinderTimeBlock n a) (P (f + cylinderConvolution a f)) - f
        ‖evalMode Q (fun l k => cylinderEnvelopeJet I S e (l,k)) θ x‖ₑ ≤ ENNReal.ofReal η := by
  obtain ⟨K,hK,hTail⟩ := exists_evalMode_cylinderCut_jet_tail_bound
  let b (n : ℕ) : ℝ := 1 + (n : ℝ)^2
  have hbase : Tendsto b atTop atTop :=
    tendsto_atTop_add_const_left _ 1 ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun n => (K.toReal * G.toReal) * (b n)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using (tendsto_inv_atTop_zero.comp hbase).const_mul (K.toReal * G.toReal)
  filter_upwards [eventually_evalMode_timeCompression_lowJets_le (half_pos hη) hG,
    hlim.eventually_lt_const (half_pos hη)] with n hn1 hn2
  intro a f ha hf d I S hS Q θ x P e
  let u := Ring.inverse (cylinderTimeBlock n a) (P (f + cylinderConvolution a f))
  let D := u - P f
  let V := P f - f
  let jet (w : CylinderL2) (l : ℤ) (k : Space3) := cylinderEnvelopeJet I S w (l,k)
  have hmeas (w : CylinderL2) (l : ℤ) : Measurable (jet w l) :=
    (cylinderEnvelopeJet_measurable I S (Lp.stronglyMeasurable w).measurable).comp
      (measurable_const.prodMk measurable_id)
  have hD : ‖evalMode Q (jet D) θ x‖ₑ ≤ ENNReal.ofReal (η/2) := hn1 a f ha hf I S hS Q θ x
  have hV : ‖evalMode Q (jet V) θ x‖ₑ ≤ ENNReal.ofReal (η/2) := by
    have hTailB := (hTail I S 1 1 n hS f Q θ x).trans
      (mul_le_mul' le_rfl hf)
    simp only [pow_one] at hTailB
    change ‖evalMode Q (jet V) θ x‖ₑ ≤ K * ENNReal.ofReal ((b n)⁻¹) * G at hTailB
    have hFin : K * ENNReal.ofReal ((b n)⁻¹) * G ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top hK.ne ENNReal.ofReal_ne_top) hG.ne
    refine hTailB.trans ?_
    rw [← ENNReal.ofReal_toReal hFin]
    apply ENNReal.ofReal_le_ofReal
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by dsimp [b]; positivity : 0 ≤ (b n)⁻¹),
      mul_right_comm] using hn2.le
  obtain ⟨hProj,_⟩ := cylinderTimeBlock_inverse_projected n a (ha.trans_lt (by norm_num))
    (f + cylinderConvolution a f)
  have hP : P D = D := by
    dsimp only [D, u, P]
    rw [map_sub, hProj, cylinderCut_idem]
  have hfinD : eLpNorm (cylinderWeightedMode 3 (fun l k => D (l,k))) 2 phaseFrequencyMeasure < ∞ := by
    rw [← hP]
    exact (weightedCut_memLp 3 n D).eLpNorm_lt_top
  have hfinV : eLpNorm (cylinderWeightedMode 3 (fun l k => V (l,k))) 2 phaseFrequencyMeasure < ∞ :=
    (eLpNorm_cylinderWeightedMode_cut_sub_le n 3 1 f).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hf.trans_lt hG))
  have hfinW (w : CylinderL2)
      (h : eLpNorm (cylinderWeightedMode 3 (fun l k => w (l,k))) 2 phaseFrequencyMeasure < ∞) :
      modeSourceNorm 0 1 (jet w) < ∞ := (developedSource_prices_finite_of_cylinderL2 0 (hmeas w)
    ((eLpNorm_cylinderWeightedEnvelopeJet_le I S hS (Lp.stronglyMeasurable w).measurable).trans_lt h)).1
  have he : e = D + V := by dsimp [e, D, V, u]; abel
  have hAE (l : ℤ) : jet e l =ᵐ[volume] (jet D + jet V) l := by
    rw [he]
    apply cylinder_ae_section (f := fun p => jet (D+V) p.1 p.2) (g := fun p => (jet D + jet V) p.1 p.2)
    filter_upwards [Lp.coeFn_add D V] with p hp
    simp only [jet, cylinderEnvelopeJet, hp, Pi.add_apply, mul_add]
  change ‖evalMode Q (jet e) θ x‖ₑ ≤ _
  rw [evalMode_congr_ae Q θ x hAE, evalMode_add Q θ x (fun l => (hmeas D l).aestronglyMeasurable)
    (fun l => (hmeas V l).aestronglyMeasurable) (hfinW D hfinD) (hfinW V hfinV)]
  refine (enorm_add_le _ _).trans ((add_le_add hD hV).trans_eq ?_)
  rw [← ENNReal.ofReal_add (half_pos hη).le (half_pos hη).le, add_halves]

set_option maxHeartbeats 1500000 in
/-- At fixed carrier and envelope scale a uniform higher rate price gives
one cutoff threshold for the low jets of the actual compressed velocity
defect. The threshold is taken before the initial configuration, state,
component, and physical readout coordinates. -/
theorem exists_eventually_cylinderCompressedField_velocity_error_lowJets_le {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {s : ℕ} (hs : 8 ≤ s) :
    ∃ δ > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (Q B : ℝ), 0 ≤ B →
      ∀ {η : ℝ}, 0 < η →
      ∀ᶠ n : ℕ in atTop, ∀ (a : ReducedComponent → HarmonicLp 1)
        (u : CylinderReducedState) (j : ReducedComponent),
        let A := configurationSources s n a u
        ‖A‖ < δ → ‖cylinderMassSource M s A‖ ≤ 1/2 →
        (∀ k, eLpNorm (cylinderRescaledMode ε (s+3) (fun l ξ => u (.inr k) (l,ξ)))
          2 phaseFrequencyMeasure ≤ ENNReal.ofReal B) →
        ∀ {d : ℕ} (I : Fin d → Index) (S : Finset (Fin d)), S.card ≤ 2 →
          ∀ q θ x,
          let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
          let e := cylinderCompressedField P M s n Q a u (.inr (0,j)) - f
          ‖evalMode q (fun l k => cylinderEnvelopeJet I S e (l,k)) θ x‖ₑ ≤ ENNReal.ofReal η := by
  obtain ⟨δ,L,K,hδ,_,_,hacc⟩ :=
    exists_carrierOrdinaryWeightedNorm_flatForcing_rescaled_le P (m := 4) hs
  refine ⟨δ,hδ,?_⟩
  intro ε hε hε₁ Q B hB η hη
  let E := K * (ε ^ (2*(s+2)))⁻¹ * B
  let G := ENNReal.ofReal (L * ((ε⁻¹ + |Q|)*E + E^2))
  filter_upwards [eventually_evalMode_compressedVelocity_error_lowJets_le hη
    (G := G) ENNReal.ofReal_lt_top] with n hn
  intro a u j A hA hM hRate d I S hS q θ x f e
  exact hn (cylinderMassSource M s A) f hM (hacc hε hε₁ Q B hB n a u j hA hRate).1
    I S hS q θ x

end QG.Scalar.Geometry.AuxiliaryPrice
