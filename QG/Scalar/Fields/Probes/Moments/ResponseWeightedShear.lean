import QG.Scalar.Fields.Probes.Moments.ResponseWeightedPairLift
import QG.Scalar.Fields.Returns.Sharp.SharpReturnShearKernel

/-! The weighted symbols represent the quadratic form of the installed shear,
using uniqueness of symmetric polarization. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Fields
open QG.Boson ScalarModel WhiteSymbol Removal
open private integral_diagonal_average from QG.Boson.WhiteSymbol
open private trilinear_eq_of_diagonal from QG.Scalar.Fields.Returns.Sharp.SharpReturnShearKernel

set_option maxHeartbeats 1000000 in
private theorem response_shear_symbol_agrees {c : Constants} (A : Shear c)
    {T : Shell 3 → Spins 3 → ℂ} {C : ℝ}
    (hm : ∀ a, Measurable (fun k => T k a))
    (hT : ∀ k, (∀ j, k j ≠ 0) → ∀ f : Amp,
      cubicKernel c f k = ∑ a, T k a * spinProduct f k a)
    (hb : ∀ k a i, ‖scaledSymbol c A.cut T k a‖ ≤ C * shellMajorant A.cut.first (k i)) :
    ∀ d u v : realFrameSpace, A.A d u v = (∑ a : Spins 3,
      ∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => average (scaledSymbol c A.cut T) k a)
        (frameRep d) (frameRep u) (frameRep v) p).re := by
  let G := scaledSymbol c A.cut T
  let K := average G
  let M (k : Space3) := C * shellMajorant A.cut.first k
  have hG : ∀ a, Measurable (fun k => G k a) := measurable_scaledSymbol c A.cut hm
  have hM : MemLp M 2 volume := (shellMajorant_mem A.cut.first).const_mul C
  obtain ⟨U, hU, hU₁, hU₂, _⟩ :=
    spin_form (measurable_average hG) (average_invariant G) hM (average_bound hb)
  have hdiag (u : realFrameSpace) : A.A u u u = U u u u := by
    let f := frameRep u
    have hf : Amplitude f := (frameRep_real u).1
    have hI (a : Spins 3) : Integrable (spinTriple (a 0) (a 1) (a 2) (fun k => G k a) f f f) :=
      spinTriple_integrable (a 0) (a 1) (a 2) (hG a) hM (fun k => hb k a 1) hf hf hf
    have hR (σ : Equiv.Perm (Fin 3)) (a : Spins 3) :
        Integrable (spinTriple (a 0) (a 1) (a 2) (fun k => rotate G σ k a) f f f) :=
      spinTriple_integrable (a 0) (a 1) (a 2) (measurable_rotate hG σ a) hM
        (fun k => rotate_bound hb σ k a 1) hf hf hf
    have hE : cutDensity c A.cut (white c.hbar f) = fun p => ∑ a : Spins 3,
      spinTriple (a 0) (a 1) (a 2) (fun k => G k a) f f f p :=
      funext (cutDensity_scaledSymbol c A.cut hT f)
    have hInt : (∫ p, cutDensity c A.cut (white c.hbar f) p) = ∑ a : Spins 3,
        ∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => G k a) f f f p := by
      rw [hE]
      exact integral_finsetSum _ fun a _ => hI a
    calc
      _ = primitive c A.cut (white c.hbar f) := (A.diagonal u).symm
      _ = (∑ a : Spins 3, ∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => G k a) f f f p).re :=
        congrArg Complex.re hInt
      _ = (∑ a : Spins 3, ∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => K k a) f f f p).re :=
        congrArg Complex.re (integral_diagonal_average G f hI hR).symm
      _ = _ := (hU u u u).symm
  have heq : A.A = U := trilinear_eq_of_diagonal A.A U hdiag A.swap₁ A.swap₂ hU₁ hU₂
  intro d u v
  rw [heq]
  exact hU d u v

set_option maxHeartbeats 1000000 in
/-- Uniform weighted mode kernels for the actual installed trilinear form.
    Its symmetric polarization identifies the picked Fourier presentation
    with the installed form for any shear of the given cutoff. -/
theorem response_installed_shear_weighted (c : Constants) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Shear c, ∃ K : Shell 3 → Spins 3 → ℂ,
      (∀ d u v : realFrameSpace, A.A d u v = (∑ a : Spins 3,
        ∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => K k a)
          (frameRep d) (frameRep u) (frameRep v) p).re) ∧
      ∀ (f : Amp), Amplitude f → Amplitude (weightAmp (labelWeight 0) f) →
        ∀ (a : Spins 3) {d e : ℕ} (h : d + e = 2) (r s : Bool),
          let L := firstLeg (a 0) (fun k => K k a) (frameRep (shift f))
          let P := fun p => realPlane L (reflectPair r s p) * legPhase r (a 1) * legPhase s (a 2)
          let Q := responseWeightedModes (pairLift h (a 1) (a 2) P)
          MemLp Q 2 ((dm d).prod (dm e)) ∧
            (∫ p, ‖Q p‖ ^ 2 ∂(dm d).prod (dm e)) ≤ C * normAmp (weightAmp (labelWeight 0) f) ^ 2 := by
  obtain ⟨T, C, hC, hm, hT⟩ := cubic_symbol c
  obtain ⟨B, hB, hp⟩ := response_scaledSymbol_bound c hC (fun k hk => (hT k hk).2)
  obtain ⟨D, hD, hdyadic⟩ := dyadic_bound
  obtain ⟨_, _, hdy⟩ := scaledSymbol_bound c hC hD (fun k hk => (hT k hk).2) hdyadic
  obtain ⟨J, hJ, hfirst⟩ := response_firstLeg_weighted
  refine ⟨(J * B ^ 2) * 4, by positivity, fun A => ?_⟩
  let K := average (scaledSymbol c A.cut T)
  refine ⟨K, response_shear_symbol_agrees A hm (fun k hk => (hT k hk).1) (hdy A.cut), ?_⟩
  intro f hf hw a d e h r s
  let g := frameRep (shift f)
  have hg : Amplitude g := (frameRep_real (shift f)).1
  obtain ⟨hwg, hnorm⟩ := weighted_shift_bound (labelWeight 0)
    (fun k => by simp only [labelWeight, norm_neg]) hf hw
  have hKm : Measurable (fun k => K k a) :=
    measurable_average (fun b => measurable_scaledSymbol c A.cut hm b) a
  have hKb (k : Shell 3) (hk : ∑ j, k j = 0) : ‖K k a‖ ≤ B / Real.sqrt (responseMinRadius k) :=
    response_average_bound (hp A.cut) k a hk
  obtain ⟨hL, hLnorm⟩ := hfirst hB.le hKm hKb hg hwg (a 0)
  obtain ⟨hQ, hQnorm⟩ := response_weighted_pairLift h r s (a 1) (a 2) hL
  refine ⟨hQ, (hQnorm.trans hLnorm).trans ?_⟩
  calc
    _ ≤ (J * B ^ 2) * (2 * normAmp (weightAmp (labelWeight 0) f)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm 2) (by positivity)
    _ = _ := by ring

end QG.Scalar.Fields
