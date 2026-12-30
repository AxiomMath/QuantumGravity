import QG.Scalar.Fields.Probes.Moments.ResponseWeightedHomogeneous
import QG.Scalar.Fields.Probes.Moments.ResponseWeightedShearSuffix

/-! The homogeneous weighted shear estimate on the exact signed suffix. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel QG.Boson QG.Boson.Removal WhiteSymbol
open private response_shear_symbol_agrees from QG.Scalar.Fields.Probes.Moments.ResponseWeightedShear
open private realPlane_support from QG.Boson.Removal.Pair.Plane
open private firstLeg_support from QG.Boson.Removal.Spin
open private responseActualMarkLetters from QG.Scalar.Fields.Probes.Moments.ResponseWordSlope
open private response_unweighted_modes_measurable response_pairLift_support
  from QG.Scalar.Fields.Probes.Moments.ResponseWeightedShearSuffix

set_option maxHeartbeats 1000000 in
private theorem response_homogeneous_shear_supported (c : Constants) :
    ∃ C > (0 : ℝ), ∀ A : Shear c, ∃ K : Shell 3 → Spins 3 → ℂ,
      (∀ k a i, ‖K k a‖ ≤ C * shellMajorant A.cut.first (k i)) ∧
      (∀ d u v : realFrameSpace, A.A d u v = (∑ a : Spins 3,
        ∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => K k a)
          (frameRep d) (frameRep u) (frameRep v) p).re) ∧
      ∀ f : Amp, Amplitude f → Amplitude (weightAmp responseContractedWeight f) → ∀ a : Spins 3,
        let L := firstLeg (a 0) (fun k => K k a) (frameRep (shift f))
        MemLp (responseWeightedPlane L) 2 volume ∧
          (∫ p, ‖responseWeightedPlane L p‖ ^ 2) ≤ C * normAmp (weightAmp responseContractedWeight f) ^ 2 := by
  obtain ⟨T, C, hC, hm, hT⟩ := cubic_symbol c
  obtain ⟨B, hB, hp⟩ := response_scaledSymbol_bound c hC (fun k hk => (hT k hk).2)
  obtain ⟨D, hD, hdyadic⟩ := dyadic_bound
  obtain ⟨D₀, hD₀, hdy⟩ := scaledSymbol_bound c hC hD (fun k hk => (hT k hk).2) hdyadic
  obtain ⟨N, hN, hfirst⟩ := response_firstLeg_weighted_homogeneous
  let C₀ := max D₀ ((N * B ^ 2) * 4)
  refine ⟨C₀, hD₀.trans_le (le_max_left _ _), fun A => ?_⟩
  let K := average (scaledSymbol c A.cut T)
  refine ⟨K, fun k a i => ?_, response_shear_symbol_agrees A hm (fun k hk => (hT k hk).1) (hdy A.cut), ?_⟩
  · exact (average_bound (M := fun q => D₀ * shellMajorant A.cut.first q) (hdy A.cut) k a i).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (shellMajorant_nonneg _ _))
  intro f hf hw a
  let g := frameRep (shift f)
  have hg : Amplitude g := (frameRep_real (shift f)).1
  obtain ⟨hwg, hnorm⟩ := weighted_shift_bound responseContractedWeight
    responseContractedWeight_even hf hw
  have hKm : Measurable (fun k => K k a) :=
    measurable_average (fun b => measurable_scaledSymbol c A.cut hm b) a
  have hKb (k : Shell 3) (hk : ∑ j, k j = 0) : ‖K k a‖ ≤ B / Real.sqrt (responseMinRadius k) :=
    response_average_bound (hp A.cut) k a hk
  obtain ⟨hL, hLnorm⟩ := hfirst hB.le hKm hKb hg hwg (a 0)
  refine ⟨hL, hLnorm.trans ?_⟩
  calc
    _ ≤ (N * B ^ 2) * (2 * normAmp (weightAmp responseContractedWeight f)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm 2) (by positivity)
    _ = ((N * B ^ 2) * 4) * normAmp (weightAmp responseContractedWeight f) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

set_option maxHeartbeats 1000000 in
/-- Each reflected spin term of the actual shear is bounded on the marked
    suffix by the two transported moment-graph norms. This estimate is
    uniform over the shear cutoff and all `20`, `11`, and `02` splits.
    The contracted leg has its exact dilation price `L^(23/15)`. -/
theorem response_installed_shear_dilated_suffix (c : Constants) :
    ∃ C > (0 : ℝ), ∀ A : Shear c, ∃ K : Shell 3 → Spins 3 → ℂ,
      (∀ d u v : realFrameSpace, A.A d u v = (∑ a : Spins 3,
        ∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => K k a)
          (frameRep d) (frameRep u) (frameRep v) p).re) ∧
      ∀ {x : Realized c} (w : Field x) (S : Sectors x.H) (s : TestsAtMarks) (L b : ℝ),
        0 < L → ∀ {front rear : List (ResponseLetter x)} {f : Amp},
        let g := L • dilate L f
        responseExperimentLetters w L s = front ++ Sum.inr g :: rear →
        Amplitude f → Amplitude (weightAmp responseContractedWeight f) →
        ∀ (i : Spins 3) {d e : ℕ} (h : d + e = 2) (r t : Bool),
          let F := firstLeg (i 0) (fun k => K k i) (frameRep (shift g))
          let P := fun p => realPlane F (reflectPair r t p) * legPhase r (i 1) * legPhase t (i 2)
          let Q := pairLift h (i 1) (i 2) P
          ∃ front' rear' : List (ResponseLetter x),
            s.flatMap (responseActualMarkLetters w L) = front' ++ Sum.inr g :: rear' ∧
            rear = rear' ++ [Sum.inl (x.F.scaling L)] ∧
            ∀ {v u z y : x.H.E}, ResponseMomentGraph S d (x.J.symm v) z →
              ResponseMomentGraph S e (x.J.symm (responseWordUnitary w b rear' (x.F.scaling L u))) y →
              ‖Removal.normal S Q (x.J.symm v) (x.J.symm (responseWordUnitary w b rear u))‖ ≤
                (C * (L ^ (23 / 15 : ℝ) * normAmp (weightAmp responseContractedWeight f))) *
                  ‖z‖ * ‖y‖ := by
  obtain ⟨D, hD, hSym⟩ := response_homogeneous_shear_supported c
  let C := 9 * responseEdgeFactor ^ 2 * Real.sqrt D
  have hC : 0 < C := by unfold C responseEdgeFactor; positivity
  refine ⟨C, hC, fun A => ?_⟩
  obtain ⟨K, hK, hEq, hW⟩ := hSym A
  refine ⟨K, hEq, fun {x} w S s L b hL {front rear f} hs hf hw i {d e} h r t => ?_⟩
  let g := L • dilate L f
  have hg : Amplitude g := line_valid (dilate_valid hL hf) L
  obtain ⟨hwg, hscale⟩ := response_contracted_dilate hL hw
  let F := firstLeg (i 0) (fun k => K k i) (frameRep (shift g))
  let P := fun p => realPlane F (reflectPair r t p) * legPhase r (i 1) * legPhase t (i 2)
  have hF := hW g hg hwg i
  obtain ⟨hQ, hQnorm⟩ := response_weighted_pairLift h r t (i 1) (i 2) hF.1
  have hFsupport : ∀ p, (2 < ‖p.1‖ ∨ 2 < ‖p.2‖) → F p = 0 :=
    firstLeg_support (fun k j => hK k i j) (frameRep (shift g)) (i 0)
  have hPsupport (p : MomentumPair) (hp : 2 < ‖p.1‖ ∨ 2 < ‖p.2‖) : P p = 0 := by
    have hp' : 2 < ‖(reflectPair r t p).1‖ ∨ 2 < ‖(reflectPair r t p).2‖ := by
      simpa only [reflectPair_apply, norm_reflectLeg] using hp
    simp only [P, realPlane_support hFsupport _ hp', zero_mul]
  obtain ⟨front', rear', hl, hr, hb⟩ := response_normal_signed_suffix w S s L b hs h
    (response_unweighted_modes_measurable hQ) (response_pairLift_support h (i 1) (i 2) hPsupport) hQ
  refine ⟨front', rear', hl, hr, fun {v u z y} hv hy => (hb hv hy).trans ?_⟩
  have hn := hQnorm.trans hF.2
  have hsq := Real.sqrt_le_sqrt hn
  have hgnon : 0 ≤ normAmp (weightAmp responseContractedWeight g) := Real.sqrt_nonneg _
  rw [Real.sqrt_mul hD.le, Real.sqrt_sq hgnon, hscale] at hsq
  have hc : 0 ≤ 9 * responseEdgeFactor ^ 2 := by positivity
  have hcost := mul_le_mul_of_nonneg_left hsq hc
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by simpa only [C, mul_assoc] using hcost) (norm_nonneg z))
    (norm_nonneg y)

end QG.Scalar.Fields
