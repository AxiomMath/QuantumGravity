import QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
import QG.Scalar.Fields.Returns.Closing.RareReturnWickCost

/-! Radial support and norm estimates for the linear coefficients from the closing shear. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson
open private riesz riesz_apply from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit
open private hitsAnnulus ballMajorant ballMajorant_sq restricted_shear_contraction
  from QG.Scalar.Fields.Returns.Closing.RareReturnWickCost

private def outsideBand (r R : ℝ) : Set Space3 :=
  {k | r ≤ ‖k‖ ∧ ‖k‖ ≤ R}ᶜ

private theorem measurable_outsideBand (r R : ℝ) : MeasurableSet (outsideBand r R) :=
  ((measurableSet_le measurable_const continuous_norm.measurable).inter
    (measurableSet_le continuous_norm.measurable measurable_const)).compl

private theorem outsideBand_real (r R : ℝ) {f : Amp} (hf : RealSection f) :
    RealSection ((outsideBand r R).indicator f) := by
  classical
  refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
  · convert (hf.1.1 i).indicator (measurable_outsideBand r R).nullMeasurableSet using 1
    funext k
    by_cases hk : k ∈ outsideBand r R <;> simp [hk]
  · filter_upwards [hf.1.2] with k hk
    by_cases h : k ∈ outsideBand r R
    · simpa only [Set.indicator_of_mem h] using hk
    · simpa only [Set.indicator_of_notMem h] using screen_zero k
  · filter_upwards [hf.2] with k hk
    have hn : -k ∈ outsideBand r R ↔ k ∈ outsideBand r R := by
      simp only [outsideBand, Set.mem_compl_iff, Set.mem_ofPred_eq, norm_neg]
    funext i
    by_cases h : k ∈ outsideBand r R
    · simpa only [realMate, Set.indicator_of_mem h, Set.indicator_of_mem (hn.mpr h)]
        using congrFun hk i
    · simp only [realMate, Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hn.mp h),
        Pi.zero_apply, map_zero]

private theorem riesz_support {r R : ℝ} (F : WhiteLinear)
    (hF : ∀ v : realFrameSpace,
      (∀ᵐ k ∂volume, r ≤ ‖k‖ ∧ ‖k‖ ≤ R → frameRep v k = 0) → F v = 0) :
    ∀ᵐ k ∂volume, ¬(r ≤ ‖k‖ ∧ ‖k‖ ≤ R) → frameRep (riesz F : realFrameSpace) k = 0 := by
  classical
  let u : realFrameSpace := riesz F
  let f := (outsideBand r R).indicator (frameRep u)
  have hf : RealSection f := outsideBand_real r R (frameRep_real u)
  let v := realFrameOfAmp f hf
  have hv := realFrameOfAmp_rep f hf
  have hfv : F v = 0 := by
    apply hF
    filter_upwards [hv] with k hk hb
    rw [hk]
    exact Set.indicator_of_notMem (show k ∉ outsideBand r R by simpa [outsideBand]) _
  have hPair : pairAmp (frameRep u) (frameRep v) = pairAmp (frameRep v) (frameRep v) := by
    apply integral_congr_ae
    filter_upwards [hv] with k hk
    by_cases hb : k ∈ outsideBand r R
    · rw [hk, show f k = frameRep u k from Set.indicator_of_mem hb _]
    · rw [hk, show f k = 0 from Set.indicator_of_notMem hb _]
      simp
  have hInner : ⟪u,v⟫_ℝ = ⟪v,v⟫_ℝ := by
    rw [realFrame_inner_rep, realFrame_inner_rep, hPair]
  have hz : v = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    exact hInner.symm.trans ((riesz_apply (F : realFrameSpace →L[ℝ] ℝ) v).trans hfv)
  filter_upwards [hv, realFrame_rep_zero] with k hk hzero hkBand
  have hh : frameRep v k = 0 := by
    rw [hz]
    exact hzero
  rwa [hk, show f k = frameRep u k from Set.indicator_of_mem hkBand _] at hh

private theorem drift_support {r R : ℝ} (P : WickForm) (t : ℝ)
    (hP : ∀ v : realFrameSpace,
      (∀ᵐ k ∂volume, r ≤ ‖k‖ ∧ ‖k‖ ≤ R → frameRep v k = 0) → P.L v = 0) :
    ∀ᵐ k ∂volume, ¬(r ≤ ‖k‖ ∧ ‖k‖ ≤ R) → frameRep (P.drift t) k = 0 := by
  let u : realFrameSpace := riesz P.L
  filter_upwards [riesz_support P.L hP, frameRep_real_smul (-t) u] with k hk hd h
  have hz : frameRep u k = 0 := hk h
  calc
    _ = (-t) • frameRep u k := hd
    _ = 0 := by rw [hz, smul_zero]

private theorem norm_drift_le (P : WickForm) (t : ℝ) : ‖P.drift t‖ ≤ |t| * ‖P.L‖ := by
  let q : realFrameSpace := riesz P.L
  have hInner : ⟪q,q⟫_ℝ = P.L q := riesz_apply (P.L : realFrameSpace →L[ℝ] ℝ) q
  have hsq : ‖q‖ ^ 2 ≤ ‖P.L‖ * ‖q‖ := by
    have h := P.L.le_opNorm q
    rw [← hInner, real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _)] at h
    exact h
  have hq : ‖q‖ ≤ ‖P.L‖ := by
    rcases (norm_nonneg q).eq_or_lt with h | h
    · rw [← h]
      exact ContinuousLinearMap.opNorm_nonneg _
    · exact le_of_mul_le_mul_right (by simpa only [pow_two] using hsq) h
  change ‖(-t) • q‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_neg]
  exact mul_le_mul_of_nonneg_left hq (abs_nonneg _)

set_option maxHeartbeats 900000 in
/-- If the first white leg lies in the incident annulus, the form gains the
annular inverse-scale cost. A test function vanishing throughout the enlarged
annulus on the last leg gives a zero contraction. -/
theorem rareReturn_annular_linear_contraction {c : Constants} (A : Shear c)
    {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) :
    ∃ C > (0 : ℝ), ∀ {L : ℝ}, 0 < L → ∀ (d : realFrameSpace) (_B : WhiteBasis),
      (∀ᵐ k ∂volume, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → frameRep d k = 0) →
      let H := rareReturn_annularLog δ L
      let r := δ / (2*L*H)
      let R := 2*(1+M)*H/L
      (∀ u v : realFrameSpace, ‖A.A d u v‖ ≤ C * H^4 / L * ‖d‖ * ‖u‖ * ‖v‖) ∧
      ∀ u v : realFrameSpace,
        (∀ᵐ k ∂volume, r ≤ ‖k‖ ∧ ‖k‖ ≤ R → frameRep v k = 0) →
        A.A d u v = 0 := by
  obtain ⟨J, K, hJ, hK, hKperm, hRatio, _, hZero, hEval⟩ := rareReturn_supported_shear A
  let N : ℝ := Fintype.card (Spins 3)
  let X := N^2 * (3*J)^2 * (4*Real.pi/3) * 8 * (2*(1+M))^5 / (δ/2)^3
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hX : 0 < X := by dsimp only [X]; positivity [Real.pi_pos]
  refine ⟨Real.sqrt X, Real.sqrt_pos_of_pos hX, ?_⟩
  intro L hL d B hd
  let H := rareReturn_annularLog δ L
  have hH : 0 < H := zero_lt_one.trans_le (le_max_left _ _)
  let r := δ / (2*L*H)
  let R := 2*(1+M)*H/L
  have hr : 0 < r := by dsimp only [r]; positivity
  have hR : 0 < R := by dsimp only [R]; positivity
  have hs (k : Shell 3) (hk : k ∈ hitsAnnulus (δ/L) (M/L)) (hz : A.cut.weight k ≠ 0) :
      ∀ i, r ≤ ‖k i‖ ∧ ‖k i‖ ≤ R := by
    obtain ⟨j, hj⟩ := hk
    exact rareReturn_cutoff_annular_scale A.cut hδ hM hL k hz j hj
  refine ⟨?_, ?_⟩
  · let W := ballMajorant (3 * J * R / Real.sqrt (r^3)) (2*R)
    let D := N * Real.sqrt (∫ k, W k^2)
    have hD : 0 ≤ D := by dsimp only [D]; positivity
    have hOp := (restricted_shear_contraction A hr hR hJ.le hs hK hKperm hRatio hZero
      hEval d hd B).2
    have hDsq : D^2 = X * (H^4 / L)^2 := by
      have hI : 0 ≤ ∫ k, W k^2 := integral_nonneg fun _ => sq_nonneg _
      dsimp only [D, W] at hI ⊢
      rw [mul_pow, Real.sq_sqrt hI, ballMajorant_sq _ (by positivity),
        div_pow, Real.sq_sqrt (pow_nonneg hr.le _)]
      dsimp only [r, R, X]
      field_simp [hL.ne', hδ.ne', hH.ne']
      ring
    have hDe : D = Real.sqrt X * H^4 / L := by
      have hRhs : 0 ≤ Real.sqrt X * H^4 / L := by positivity
      have hRsq : (Real.sqrt X * H^4 / L)^2 = X * (H^4 / L)^2 := by
        rw [mul_div_assoc, mul_pow, Real.sq_sqrt hX.le]
      exact (sq_eq_sq₀ hD hRhs).mp (hDsq.trans hRsq.symm)
    rw [← hDe]
    exact hOp
  · intro u v hv
    rw [hEval]
    suffices h : ∀ i : Spins 3, (∫ p, spinTriple (i 0) (i 1) (i 2) (fun k => K k i)
        (frameRep d) (frameRep u) (frameRep v) p) = 0 by
      simp only [h, Finset.sum_const_zero, Complex.zero_re]
    intro i
    refine (integral_congr_ae (g := fun _ : Space3 × Space3 => (0 : ℂ)) ?_).trans (integral_zero _ _)
    filter_upwards [(plane_leg_quasiMeasurePreserving 0).ae hd,
      (plane_leg_quasiMeasurePreserving 2).ae hv] with p hdp hvp
    let k := planeTriple p
    change K k i * frameRep d (k 0) (i 0) * frameRep u (k 1) (i 1) * frameRep v (k 2) (i 2) = 0
    by_cases hk : k ∈ hitsAnnulus (δ/L) (M/L)
    · by_cases hz : A.cut.weight k = 0
      · rw [hZero k i hz, zero_mul, zero_mul, zero_mul]
      · rw [show frameRep v (k 2) = 0 from hvp (hs k hk hz 2)]
        simp
    · rw [show frameRep d (k 0) = 0 from hdp (fun hb => hk ⟨0,hb⟩)]
      simp

/-- The linear parts of the ordinary Wick twist and the translated quadratic
both have their Riesz label in the enlarged annulus. Translation needs no
support hypothesis on the translating vector. -/
theorem rareReturn_annular_drift {c : Constants} (A : Shear c)
    {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) :
    ∃ C > (0 : ℝ), ∀ {L : ℝ}, 0 < L → ∀ (d : realFrameSpace) (_B : WhiteBasis),
      (∀ᵐ k ∂volume, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → frameRep d k = 0) →
      let H := rareReturn_annularLog δ L
      let r := δ / (2*L*H)
      let R := 2*(1+M)*H/L
      ∀ (t : ℝ) (u : realFrameSpace), let P := A.form d
        let Q := P.quadraticPart.translated u
        ((∀ᵐ k ∂volume, ¬(r ≤ ‖k‖ ∧ ‖k‖ ≤ R) → frameRep (P.drift t) k = 0) ∧
          ‖P.drift t‖ ≤ 3 * (C * H^4 / L) * |t| * ‖d‖^2) ∧
        ((∀ᵐ k ∂volume, ¬(r ≤ ‖k‖ ∧ ‖k‖ ≤ R) → frameRep (Q.drift t) k = 0) ∧
          ‖Q.drift t‖ ≤ 6 * (C * H^4 / L) * |t| * ‖d‖ * ‖u‖) := by
  obtain ⟨C, hC, hc⟩ := rareReturn_annular_linear_contraction A hδ hM
  refine ⟨C, hC, ?_⟩
  intro L hL d B hd
  obtain ⟨hCost, hZero⟩ := hc hL d B hd
  dsimp only
  intro t u
  let H := rareReturn_annularLog δ L
  let D := C * H^4 / L
  let P := A.form d
  let Q := P.quadraticPart.translated u
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hP (v : realFrameSpace) : P.L v = 3 * A.A d d v := A.form_L d v
  have hQ (v : realFrameSpace) : Q.L v = 6 * A.A d u v := by
    change (0 + (2 : ℝ) • P.B u) v = _
    simp only [zero_add, smul_apply, smul_eq_mul, P, A.form_B]
    ring
  refine ⟨⟨drift_support P t (fun v hv => by rw [hP, hZero d v hv, mul_zero]), ?_⟩,
    ⟨drift_support Q t (fun v hv => by rw [hQ, hZero u v hv, mul_zero]), ?_⟩⟩
  · have hNorm : ‖P.L‖ ≤ 3 * D * ‖d‖ ^ 2 := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro v
      rw [hP, norm_mul, Real.norm_of_nonneg (by norm_num : 0 ≤ (3 : ℝ))]
      exact (mul_le_mul_of_nonneg_left (hCost d v) (by norm_num)).trans_eq (by dsimp [D, H]; ring)
    exact (norm_drift_le P t).trans
      ((mul_le_mul_of_nonneg_left hNorm (abs_nonneg _)).trans_eq (by dsimp [D, H]; ring))
  · have hNorm : ‖Q.L‖ ≤ 6 * D * ‖d‖ * ‖u‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro v
      rw [hQ, norm_mul, Real.norm_of_nonneg (by norm_num : 0 ≤ (6 : ℝ))]
      exact (mul_le_mul_of_nonneg_left (hCost u v) (by norm_num)).trans_eq (by dsimp [D, H]; ring)
    exact (norm_drift_le Q t).trans
      ((mul_le_mul_of_nonneg_left hNorm (abs_nonneg _)).trans_eq (by dsimp [D, H]; ring))

end QG.Scalar.Fields
