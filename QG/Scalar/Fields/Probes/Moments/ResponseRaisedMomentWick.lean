import QG.Scalar.Fields.Probes.Moments.ResponseRaisedMomentWickKernel
import QG.Scalar.Fields.Probes.Moments.ResponseIncomingShear
import QG.Scalar.Fields.Returns.Closing.RareReturnWickControl

/-! The literal cut Wick quadratic propagates the maximal clipped-moment
graph. The input kernel estimate is on the physical label and the original
momentum measure. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel QG.Boson QG.Boson.Removal QG.Spectral Recognition
open private clipSpectrum clipSpectrum_nonnegative clipSpectrum_core clipMomentGraph_iff
  clip_kernel_realizes from QG.Scalar.Fields.Probes.Moments.ResponseRaisedMomentWickKernel
open private response_homogeneous_shear_supported from QG.Scalar.Fields.Probes.Moments.ResponseDilatedShearSuffix
open private response_pairLift_support from QG.Scalar.Fields.Probes.Moments.ResponseWeightedShearSuffix
open private response_plane_unweight from QG.Scalar.Fields.Probes.Moments.ResponseIncomingShear
open private phasedPlane legValue phasedPlane_eval from QG.Boson.Removal.Pair
open private realPlane_memLp realPlane_support from QG.Boson.Removal.Pair.Plane
open private integral_firstLeg firstLeg_support from QG.Boson.Removal.Spin
open private quadratic_difference from QG.Boson.Removal.Quadratic

variable {H : Hilbert} {c : Constants}

private theorem clip_reflected_realizes (S : Sectors H) {d e : ℕ} (h : d + e = 2)
    (r t : Bool) (a b : Component) {F : MomentumPair → ℂ}
    (hF : MemLp (responseWeightedPlane F) 2 volume)
    (hs : ∀ p, (2 < ‖p.1‖ ∨ 2 < ‖p.2‖) → F p = 0) :
    ∃ C ≥ (0 : ℝ), Realizes S (graphInverse (clipSpectrum S)) 1
      (fun u v => symbol (pairLift h a b (phasedPlane r t a b F))
        (configuration u) (configuration v)) C := by
  have hP (p : MomentumPair) (hp : 2 < ‖p.1‖ ∨ 2 < ‖p.2‖) : phasedPlane r t a b F p = 0 := by
    have hp' : 2 < ‖(reflectPair r t p).1‖ ∨ 2 < ‖(reflectPair r t p).2‖ := by
      simpa only [reflectPair_apply, norm_reflectLeg] using hp
    simp only [phasedPlane, realPlane_support hs _ hp', zero_mul]
  apply clip_kernel_realizes S h
  · exact pairLift_memLp h a b ((((realPlane_memLp (response_plane_unweight hF hs)).comp_measurePreserving
      (reflectPair_preserving r t)).mul_const _).mul_const _)
  · exact response_pairLift_support h a b hP
  · exact (response_weighted_pairLift h r t a b hF).1

private theorem clip_spin_realizes (S : Sectors H) (a b : Component) {F : MomentumPair → ℂ}
    (hF : MemLp (responseWeightedPlane F) 2 volume)
    (hs : ∀ p, (2 < ‖p.1‖ ∨ 2 < ‖p.2‖) → F p = 0) :
    let q (u v : realFrameSpace) : ℂ :=
      ((∫ p, F p * frameRep u p.1 a * frameRep v p.2 b).re : ℂ)
    ∃ C ≥ (0 : ℝ), Realizes S (graphInverse (clipSpectrum S)) 1
      (fun u v => q u u - 2 * q u v + q v v) C := by
  intro q
  obtain ⟨C₂₀, _, h₂₀⟩ := clip_reflected_realizes S (rfl : 2 + 0 = 2) true true a b hF hs
  obtain ⟨C₁₁, _, h₁₁⟩ := clip_reflected_realizes S (rfl : 1 + 1 = 2) true false a b hF hs
  obtain ⟨C₀₂, _, h₀₂⟩ := clip_reflected_realizes S (rfl : 0 + 2 = 2) false false a b hF hs
  have hPlain := response_plane_unweight hF hs
  have e₂₀ (u v : realFrameSpace) : symbol (pairLift (rfl : 2 + 0 = 2) a b (phasedPlane true true a b F))
      (configuration u) (configuration v) = q u u := by
    simp_rw [symbol_pairLift, pairJoin_symm_20]
    simpa [q, legValue, modeProd, Fin.prod_univ_two, mul_assoc] using
      phasedPlane_eval true true a b hPlain u u
  have e₁₁ (u v : realFrameSpace) : symbol (pairLift (rfl : 1 + 1 = 2) a b (phasedPlane true false a b F))
      (configuration u) (configuration v) = q u v := by
    simp_rw [symbol_pairLift, pairJoin_symm_11]
    simpa [q, legValue, modeProd, Fin.prod_univ_one] using phasedPlane_eval true false a b hPlain u v
  have e₀₂ (u v : realFrameSpace) : symbol (pairLift (rfl : 0 + 2 = 2) a b (phasedPlane false false a b F))
      (configuration u) (configuration v) = q v v := by
    simp_rw [symbol_pairLift, pairJoin_symm_02]
    simpa [q, legValue, modeProd, Fin.prod_univ_two, mul_assoc] using
      phasedPlane_eval false false a b hPlain v v
  let C := C₂₀ + ‖(-2 : ℂ)‖ * C₁₁ + C₀₂
  have hSum : Realizes S (graphInverse (clipSpectrum S)) 1
      (fun u v => q u u - 2 * q u v + q v v) C := by
    convert (h₂₀.add (h₁₁.smul (-2))).add h₀₂ using 1
    funext u v
    rw [e₂₀, e₁₁, e₀₂]
    ring
  have hC : 0 ≤ C := by
    obtain ⟨T, _, _, hT, _⟩ := hSum
    exact (norm_nonneg T).trans hT
  exact ⟨C, hC, hSum⟩

set_option maxHeartbeats 1000000 in
/-- The pure quadratic of the cut Wick twist preserves the first shifted
clipped moment, uniformly over the input vector for each fixed label. -/
theorem response_quadratic_clipped_moment (S : Sectors H) (a : Shear c) (B : WhiteBasis)
    {f : Amp} (hf : Amplitude f) (hw : Amplitude (weightAmp responseContractedWeight f))
    (t : ℝ) :
    ∃ C ≥ (1 : ℝ), ∀ {v y : H.E}, ResponseMomentGraph S 2 v y →
      ∃ q, ResponseMomentGraph S 2 ((a.form (shift f)).quadraticPart.action S B t v) q ∧
        ‖q‖ ≤ C * ‖y‖ := by
  let P := (a.form (shift f)).quadraticPart
  let M := clipSpectrum S
  obtain ⟨_, _, hShear⟩ := response_homogeneous_shear_supported c
  obtain ⟨K, hK, hEq, hW⟩ := hShear a
  let q (i : Spins 3) (u v : realFrameSpace) : ℂ := ((∫ k,
    spinTriple (i 0) (i 1) (i 2) (fun k => K k i) (frameRep (shift f)) (frameRep u) (frameRep v) k).re : ℂ)
  have hEach (i : Spins 3) : ∃ C ≥ (0 : ℝ), Realizes S (graphInverse M) 1
      (fun u v => q i u u - 2 * q i u v + q i v v) C := by
    obtain ⟨C, hC, hReal⟩ := clip_spin_realizes S (i 1) (i 2) (hW f hf hw i).1
      (firstLeg_support (fun k j => hK k i j) (frameRep (shift f)) (i 0))
    have hi (u v : realFrameSpace) := integral_firstLeg (i 0) (i 1) (i 2)
      (fun k => K k i) (frameRep (shift f)) (frameRep u) (frameRep v)
    refine ⟨C, hC, ?_⟩
    convert hReal using 1
    funext u v
    simp only [q, hi u u, hi u v, hi v v]
  choose C _ hR using hEach
  have hSum (u v : realFrameSpace) : ∑ i, q i u v = (a.A (shift f) u v : ℂ) := by
    rw [hEq, Complex.re_sum, Complex.ofReal_sum]
  have hSymbol (u v : realFrameSpace) :
      (P.r : ℂ) - Complex.I * P.L (v-u) - P.B (v-u) (v-u) =
      (-3 : ℂ) * ∑ i, (q i u u - 2 * q i u v + q i v v) := by
    simp only [P, WickForm.quadraticPart, zero_apply, Complex.ofReal_zero, mul_zero, sub_zero, zero_sub,
      Shear.form_B, Complex.ofReal_mul, Complex.ofReal_ofNat, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, hSum]
    have hDiff := quadratic_difference a (shift f) u v
    have hDiff' : (a.A (shift f) (v-u) (v-u) : ℂ) =
        (a.A (shift f) u u : ℂ) - 2 * a.A (shift f) u v + a.A (shift f) v v := by
      exact_mod_cast (show a.A (shift f) (v-u) (v-u) = _ by linarith only [hDiff])
    rw [hDiff']
    ring
  have hR' := (realizes_sum hR).smul (-3 : ℂ)
  have hE := clipSpectrum_nonnegative S
  obtain ⟨T, _, Q, _, _, _, hT, _, hQ⟩ :=
    extend_realization (X := P.stoneSpectrum S B) c.quantum hE (clipSpectrum_core S c.quantum) hR'
      (fun v => by
        obtain ⟨z, hz, hn⟩ := P.coherent_graph S B v
        exact ⟨z, hz, fun u => by rw [hn, hSymbol]⟩)
  refine ⟨Real.exp (‖Q‖ * |t|), Real.one_le_exp (by positivity), fun {v y} hy => ?_⟩
  have hv := (graphInverse_iff hE 1 v y).mp (by
    simpa only [Nat.cast_one] using (clipMomentGraph_iff S v y).mp hy)
  obtain ⟨z, hz, hzn⟩ := propagate_inverse hE (P.stone_action S B) (P.group S B)
    1 Nat.one_pos T Q hT hQ t y
  rw [← hv] at hz
  refine ⟨z, (clipMomentGraph_iff S _ _).mpr ?_, hzn⟩
  simpa only [Nat.cast_one] using (graphInverse_iff hE 1 _ _).mpr hz

end QG.Scalar.Fields
