import QG.Scalar.Measurements.NullFaces.Operators.FaceHighBandPairs
import QG.Scalar.Measurements.NullFaces.Operators.FaceDyadicEnergy

/-! The incident slot of the replacing cubic sees only the correction
to a selected profile supported below the swap threshold. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Boson QG.Boson.Removal

open private momenta momenta_preserving spinLift spinSet pairJoin_preserving
  from QG.Boson.Removal.Pair.Lift
open private phasedPlane from QG.Boson.Removal.Pair

/-- The dyadic band of a selected profile lies in the physical low band
as soon as its upper band label is at most the selection threshold. -/
theorem faceBandwise_below_threshold (c : Constants) {R : ℝ} {m : ℤ} {f : Amp}
    (hm : R * (2 : ℝ) ^ m ≤ R)
    (hBand : ∀ᵐ k ∂volume, c.hbar * ‖k‖ ∉ Ioc (R * (2 : ℝ) ^ (m-1)) (R * (2 : ℝ) ^ m) →
      f k = 0) : ∀ᵐ k ∂volume, R < c.hbar * ‖k‖ → f k = 0 := by
  filter_upwards [hBand] with k hb hk
  exact hb (fun hh => (not_lt_of_ge (hh.2.trans hm)) hk)

/-- Changing a displacement by a low-band profile leaves its high-band
real white shift unchanged almost everywhere on that band. -/
theorem faceHighBand_shift_sub {h : Space3 → ℝ} (he : ∀ k, h (-k) = h k) (R : ℝ)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (hLow : ∀ᵐ k ∂volume, R < h k → f k = 0) :
    ∀ᵐ k ∂volume, R < h k → frameRep (shift (g-f)) k = frameRep (shift g) k := by
  filter_upwards [hLow, (Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving.ae hLow,
    shift_rep (amplitude_sub hg hf), shift_rep hg] with k h₁ h₂ hs hd hk
  have hf₁ : f k = 0 := h₁ hk
  have hf₂ : f (-k) = 0 := h₂ (by rwa [he k])
  rw [hs, hd]
  funext i
  simp only [Pi.smul_apply, shiftAmp, rotateScalar, realMate, signAmp, undoScalar, Pi.sub_apply, hf₁, hf₂,
    Pi.zero_apply, sub_zero]

private theorem faceHighBand_firstLeg_congr {h : Space3 → ℝ} (R L : ℝ)
    (K : Shell 3 → Spins 3 → ℂ) (a : Spins 3) {u v : Amp}
    (hEq : ∀ᵐ k ∂volume, R < h k → u k = v k) :
    firstLeg (a 0) (fun k => faceHighBandSymbol h R L K k a) u =ᵐ[volume]
      firstLeg (a 0) (fun k => faceHighBandSymbol h R L K k a) v := by
  have hT : MeasurePreserving (fun p : MomentumPair => (-p.1-p.2,p.1)) volume volume :=
    plane_pair 2 0 (by decide)
  filter_upwards [hT.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae hEq)]
    with p hp
  by_cases hk : ∀ j, R < h (planeTriple (-p.1-p.2,p.1) j)
  · have hx := congrFun (hp (hk 0)) (a 0)
    simp only [firstLeg, hx]
  · simp only [firstLeg, faceHighBandSymbol, ite_eq_right hk, zero_mul]

private theorem facePhasedPlane_congr (r s : Bool) (a b : Component) {F G : MomentumPair → ℂ}
    (hEq : F =ᵐ[volume] G) : phasedPlane r s a b F =ᵐ[volume] phasedPlane r s a b G := by
  let T := (reflectPair_preserving r s).quasiMeasurePreserving
  filter_upwards [T.ae hEq, T.ae ((reflectPair_preserving true true).quasiMeasurePreserving.ae hEq)]
    with p h₁ h₂
  simp only [phasedPlane, realPlane, h₁, h₂]

private theorem facePairLift_congr {d e : ℕ} (de : d + e = 2) (a b : Component)
    {F G : MomentumPair → ℂ} (hEq : F =ᵐ[volume] G) :
    pairLift de a b F =ᵐ[(dm d).prod (dm e)] pairLift de a b G := by
  have hf : ∀ᵐ p ∂dm 2, F (momenta p.1) = G (momenta p.1) := by
    rw [dm]
    exact Measure.quasiMeasurePreserving_fst.ae (momenta_preserving.quasiMeasurePreserving.ae hEq)
  filter_upwards [(pairJoin_preserving de).quasiMeasurePreserving.ae hf] with p hp
  by_cases h : pairJoin de p ∈ spinSet a b
  · simpa only [pairLift, spinLift, Function.comp_apply, Set.indicator_of_mem h] using hp
  · simp only [pairLift, spinLift, Function.comp_apply, Set.indicator_of_notMem h]

/-- The maintained momentum-spin kernel depends only on the incident
amplitude above the threshold, for all three normal orderings. -/
theorem faceHighBandPair_incident_congr {d e : ℕ} (de : d + e = 2) (h : Space3 → ℝ) (R L : ℝ)
    (K : Shell 3 → Spins 3 → ℂ) {u v : Amp} (hEq : ∀ᵐ k ∂volume, R < h k → u k = v k) :
    faceHighBandPairKernel de h R L K u =ᵐ[(dm d).prod (dm e)]
      faceHighBandPairKernel de h R L K v := by
  have hSpin (a : Spins 3) : faceHighBandSpinPair de h R L K a u =ᵐ[(dm d).prod (dm e)]
      faceHighBandSpinPair de h R L K a v :=
    facePairLift_congr de _ _ (facePhasedPlane_congr _ _ _ _
      (faceHighBand_firstLeg_congr R L K a hEq))
  filter_upwards [ae_all_iff.mpr hSpin] with p hp
  exact Finset.sum_congr rfl fun a _ => hp a

/-- On arbitrary input and test vectors the projected quadratic is
unchanged if its incident shift is taken from the actual correction. -/
theorem faceHighBandNormal_incident_sub {H : Hilbert} (S : Sectors H)
    {d e : ℕ} (de : d + e = 2) {h : Space3 → ℝ} (he : ∀ k, h (-k) = h k)
    (R L : ℝ) (K : Shell 3 → Spins 3 → ℂ) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) (hLow : ∀ᵐ k ∂volume, R < h k → f k = 0)
    (x y : H.E) :
    normal S (faceHighBandPairKernel de h R L K (frameRep (shift (g-f)))) y x =
      normal S (faceHighBandPairKernel de h R L K (frameRep (shift g))) y x := by
  have hEq := faceHighBandPair_incident_congr de h R L K (faceHighBand_shift_sub he R hf hg hLow)
  unfold normal
  apply tsum_congr
  intro n
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hEq] with p hp
  simp only [entry, hp]

end QG.Scalar.Laboratory
