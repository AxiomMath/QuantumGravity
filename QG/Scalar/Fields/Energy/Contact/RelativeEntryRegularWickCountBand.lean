import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountScale
import QG.Scalar.Fields.Returns.Closing.RareReturnWickComoving
import QG.Scalar.Fields.Returns.Closing.RareReturnWickLinearBand

/-! The annular shear quadratic and affine drift on the actual joint graph. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Removal
open private hitsAnnulus measurable_hitsAnnulus ratio_bound frame_normAmp
  from QG.Scalar.Fields.Returns.Closing.RareReturnWickCost
open private affinePart affine_action riesz riesz_apply from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit
open private weighted_configuration_band undilated_configuration_support
  from QG.Scalar.Fields.Returns.Closing.RareReturnWickLinearBand

set_option maxHeartbeats 1350000 in
/-- The pulled-back quadratic from an actual annular shear contraction has
uniform graph costs. For a label of size `L`, each fixed graph cost grows
only as a fixed power of the annular logarithm. -/
theorem relativeEntry_annular_quadratic_jointGraph {H : Hilbert} {c : Constants}
    (A : Shear c) (S : Sectors H) {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) :
    ∃ C : ℕ → ℝ, (∀ m, 0 < C m) ∧ ∀ {L : ℝ} (hL : 0 < L) (d : realFrameSpace) (B : WhiteBasis),
      (∀ᵐ k ∂volume, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → frameRep d k = 0) →
      let hlog := rareReturn_annularLog δ L
      let r := δ / (2*hlog)
      let R := 2*(1+M)*hlog
      ((A.form d).quadraticPart.pullback (dilationFrame hL)).GraphControl S B (S.jointEnergy c.hbar 1)
        (fun m => C m * ((1+R)^(m+1) * (1+r^(-1/2 : ℝ)))^2 *
          Real.sqrt ((4*Real.pi/3) * (R+1)^3) * R / (L * Real.sqrt (r^3)) * ‖d‖) := by
  classical
  obtain ⟨J, K, hJ, hK, _, hRatio, _, hZero, hEval⟩ := rareReturn_supported_shear A
  obtain ⟨C, hC, hControl⟩ := WickForm.graphControl_of_weighted_planes_on_scale c.quantum S (S.jointScale c.quantum zero_le_one)
  refine ⟨fun m => C m * (9*J), fun m => by positivity [hC m], ?_⟩
  intro L hL d B hd
  let hlog := rareReturn_annularLog δ L
  let r := δ / (2*hlog)
  let R := 2*(1+M)*hlog
  have hlogPos : 0 < hlog := zero_lt_one.trans_le (le_max_left _ _)
  have hr : 0 < r := by dsimp [r]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  let j := 9*J*R / (L * Real.sqrt (r^3))
  have hj : 0 ≤ j := by dsimp [j]; positivity
  let g := dilate L⁻¹ (frameRep d)
  have hg : Amplitude g := dilate_valid (inv_pos.mpr hL) (frameRep_real d).1
  let K₀ (i : Spins 3) (k : Shell 3) := if k ∈ hitsAnnulus (δ/L) (M/L) then (3 : ℂ) * K k i else 0
  let K₁ (i : Spins 3) := rareReturn_dilatedShell L (K₀ i)
  let F (i : Spins 3) := firstLeg (i 0) (K₁ i) g
  have hK₀ (i : Spins 3) : Measurable (K₀ i) :=
    Measurable.ite (measurable_hitsAnnulus _ _) (measurable_const.mul (hK i)) measurable_const
  have hCut (i : Spins 3) (k : Shell 3) (hk : K₀ i k ≠ 0) :
      ∀ a, r/L ≤ ‖k a‖ ∧ ‖k a‖ ≤ R/L := by
    have ha : k ∈ hitsAnnulus (δ/L) (M/L) := by
      by_contra hn
      exact hk (by simp [K₀, hn])
    obtain ⟨a, ha⟩ := ha
    have hz : A.cut.weight k ≠ 0 := by
      intro hz
      exact hk (by simp [K₀, hZero k i hz])
    intro b
    have h := rareReturn_cutoff_annular_scale A.cut hδ hM hL k hz a ha b
    have hLower : r/L = δ / (2*L*hlog) := by
      rw [show r = δ/(2*hlog) from rfl, div_div]
      ring_nf
    rw [hLower]
    exact h
  have hSupport (i : Spins 3) (k : Shell 3) (hk : K₁ i k ≠ 0) :
      (r ≤ ‖k 1‖ ∧ ‖k 1‖ ≤ R) ∧ (r ≤ ‖k 2‖ ∧ ‖k 2‖ ≤ R) := by
    let q (a : Fin 3) := L⁻¹ • k a
    have hq : K₀ i q ≠ 0 := by
      intro hz
      exact hk (by simp [K₁, rareReturn_dilatedShell, q, hz])
    have hn (a : Fin 3) : ‖q a‖ = ‖k a‖ / L := by
      rw [show q a = L⁻¹ • k a from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le),
        div_eq_mul_inv, mul_comm]
    have hb (a : Fin 3) : r ≤ ‖k a‖ ∧ ‖k a‖ ≤ R := by
      simpa only [hn, div_le_div_iff_of_pos_right hL] using hCut i q hq a
    exact ⟨hb 1, hb 2⟩
  have hBound (i : Spins 3) (k : Shell 3) : ‖K₁ i k‖ ≤ j := by
    let q (a : Fin 3) := L⁻¹ • k a
    by_cases hz : K₀ i q = 0
    · simpa [K₁, rareReturn_dilatedShell, q, hz] using hj
    have ha : q ∈ hitsAnnulus (δ/L) (M/L) := by
      by_contra hn
      exact hz (by simp [K₀, hn])
    have hRatio' := (hRatio q i).trans (ratio_bound (div_pos hr hL) hJ.le q (hCut i q hz))
    have hPow : Real.sqrt (L^3) = L^(3/2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hL.le]
      norm_num
    change ‖(L ^ (-3/2 : ℝ) : ℝ) * K₀ i q‖ ≤ j
    simp only [K₀, ite_eq_left ha, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hL.le _), Complex.norm_ofNat]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRatio' (by norm_num))
      (Real.rpow_nonneg hL.le _)).trans_eq ?_
    rw [show (-3/2 : ℝ) = -(3/2) by ring, Real.rpow_neg hL.le, div_pow,
      Real.sqrt_div (by positivity), hPow]
    dsimp only [j]
    field_simp [hL.ne', (Real.rpow_pos_of_pos hL (3/2 : ℝ)).ne',
      (Real.sqrt_pos.2 (pow_pos hr 3)).ne']
    ring
  let D (m : ℕ) := j * (((1+R)^(m+1)) * (1+r^(-1/2 : ℝ)))^2 *
    Real.sqrt ((4*Real.pi/3) * (R+1)^3) * ‖d‖
  have hD (m : ℕ) : 0 ≤ D m := by dsimp [D]; positivity
  have hCosts (m : ℕ) (i : Spins 3) := rareReturn_weighted_firstLeg_bound (m+1) (i 0)
    hr hR.le hj (rareReturn_dilatedShell_measurable L (hK₀ i)) (hBound i) (hSupport i) hg
  let P := (A.form d).quadraticPart.pullback (dilationFrame hL)
  have hP (u v : realFrameSpace) : P.B u v = ∑ i : Spins 3, (∫ p, F i p *
      frameRep u p.1 (i 1) * frameRep v p.2 (i 2)).re := by
    change (A.form d).B (dilationFrame hL u) (dilationFrame hL v) = _
    rw [A.form_B, hEval, Complex.re_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← rareReturn_dilated_pair_symbol hL (K₀ i) (i 0) (i 1) (i 2) (frameRep d) u v]
    have he : (∫ p, spinTriple (i 0) (i 1) (i 2) (K₀ i) (frameRep d)
        (frameRep (dilationFrame hL u)) (frameRep (dilationFrame hL v)) p) =
        (3 : ℂ) * ∫ p, spinTriple (i 0) (i 1) (i 2) (fun k => K k i) (frameRep d)
          (frameRep (dilationFrame hL u)) (frameRep (dilationFrame hL v)) p := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [(plane_leg_quasiMeasurePreserving 0).ae hd] with p hp
      by_cases hk : planeTriple p ∈ hitsAnnulus (δ/L) (M/L)
      · simp only [spinTriple, K₀, ite_eq_left hk]
        ring
      · have hz : frameRep d p.1 = 0 := hp (fun ha => hk ⟨0, ha⟩)
        simp [spinTriple, K₀, hk, hz]
    rw [he]
    simp [Complex.mul_re]
  have hNorm : normAmp g = ‖d‖ := by
    change Real.sqrt (pairAmp g g).re = ‖d‖
    rw [show pairAmp g g = pairAmp (frameRep d) (frameRep d) from dilate_pair (inv_pos.mpr hL) _ _]
    exact frame_normAmp d
  have hSq (m : ℕ) (i : Spins 3) : (∫ p, ‖costPlane (m+1) (F i) p‖ ^ 2) ≤ (D m)^2 := by
    refine (hCosts m i).2.2.trans_eq ?_
    rw [hNorm]
    dsimp only [D]
    simp only [mul_pow, Real.sq_sqrt (show 0 ≤ (4*Real.pi/3) * (R+1)^3 by positivity)]
  have h := hControl B P F D (by simp [P, WickForm.pullback, WickForm.quadraticPart]) rfl
    hD hP (fun i => (hCosts 0 i).1) (fun m i => (hCosts m i).2.1) hSq
  convert h using 2
  dsimp only [D, j, R, r, hlog]
  ring

/-- The displacement of a white label in a physical annulus costs the
size of that label times the signed strength in the comoving joint energy and number graph.
The input may be any vector on the specified maximal graph. -/
theorem relativeEntry_annular_comoving_joint_displacement {H : Hilbert} {h : ℝ} (S : Sectors H) (hh : 0 < h) :
    ∃ C : ℕ → ℝ, (∀ m, 0 < C m) ∧ ∀ (_B : WhiteBasis) {L r R : ℝ}
      (_hL : 0 < L) (_hr : 0 < r) (_hR : 0 ≤ R) (d : realFrameSpace),
      (∀ᵐ k ∂volume, ¬(r/L ≤ ‖k‖ ∧ ‖k‖ ≤ R/L) → frameRep d k = 0) →
      ∀ (m : ℕ) (t : ℝ) {v u : H.E},
        Graph ((S.jointEnergy h 1).power ((m+1 : ℕ) : ℝ)) v u →
        let K := C m * ((1+R)^(m+1) * (1 + r ^ (-3/4 : ℝ))) * ‖d‖
        (S.jointEnergy h 1).graphBound m
          ((S.scaling L).symm (S.M (t • d) (S.scaling L v)) - v)
          (|t| * Real.exp (K * |t|) * K * ‖u‖) := by
  obtain ⟨C, hC, hControl⟩ := WickForm.linear_graphControl_on_scale S hh (S.jointScale hh zero_le_one)
  refine ⟨C, hC, ?_⟩
  intro B L r R hL hr hR d hd m t v u hv
  let U := dilationFrame hL
  let z := U.symm d
  let P := affinePart ((InnerProductSpace.toDual ℝ realFrameSpace) (-z)) 0
  have hP : P.drift 1 = z := by
    have hz : (riesz P.L : realFrameSpace) = -z := by
      apply ext_inner_right ℝ
      intro x
      exact riesz_apply (P.L : realFrameSpace →L[ℝ] ℝ) x
    calc
      P.drift 1 = (-1 : ℝ) • (-z) :=
        congrArg ((-1 : ℝ) • ·) hz
      _ = z := (neg_one_smul ℝ (-z)).trans (neg_neg z)
  have hSupport := undilated_configuration_support hL hd
  have hCosts (n : ℕ) := weighted_configuration_band (n+1) hr hR hSupport
  have hG := hControl B P rfl rfl (fun n => by rw [hP]; exact (hCosts n).1)
  have hAct : P.action S B t v = S.M (t • z) v := by
    have ha : P.action S B t v = Recognition.wave t 0 • S.M (P.drift t) v :=
      affine_action S B _ 0 t v
    have hD : P.drift t = t • P.drift 1 := by
      simp only [WickForm.drift, smul_smul, mul_neg, mul_one]
    rw [ha, hD, hP]
    simp only [Recognition.wave, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]
  have hCov : (S.scaling L).symm (S.M (t • d) (S.scaling L v)) = S.M (t • z) v := by
    have hz : U (t • z) = t • d := by rw [map_smul, U.apply_symm_apply]
    rw [← hz, ← S.scaling_M hL (t • z) v, LinearIsometryEquiv.symm_apply_apply]
  let K := C m * ((1+R)^(m+1) * (1 + r ^ (-3/4 : ℝ))) * ‖d‖
  let A := C m * normAmp (weightAmp (labelWeight (m+1)) (configuration (P.drift 1)))
  have hAK : A ≤ K := by
    have h := (hCosts m).2
    rw [show ‖(dilationFrame hL).symm d‖ = ‖d‖ from U.symm.norm_map d] at h
    dsimp only [A, K]
    rw [hP]
    exact (mul_le_mul_of_nonneg_left h (hC m).le).trans_eq (by ring)
  obtain ⟨w, hw, hn⟩ := hG.action_sub_bound (S.joint_nonnegative hh zero_le_one) m t hv
  refine ⟨w, ?_, ?_⟩
  · simpa only [hAct, hCov] using hw
  · have hexp : Real.exp (A * |t|) ≤ Real.exp (K * |t|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hAK (abs_nonneg t))
    have hA : 0 ≤ A := hG.nonneg m
    exact hn.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hexp (abs_nonneg _)) hAK hA
        (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))) (norm_nonneg _))

end QG.Scalar.Fields
