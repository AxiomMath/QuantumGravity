import QG.Scalar.Fields.Operators.LabelDual
import QG.Scalar.Fields.Reconstruction.ReadingBasis

/-! Riesz representation for bounded real forms on annular amplitudes. -/

open MeasureTheory QG.ScalarModel QG.Boson
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Fields (screenSpace screen_valid screen_rep)
open private extend_form dual_vector from QG.Scalar.Fields.Operators.LabelDual
open private annular_zero annular_add annular_const_smul from QG.Scalar.Fields.Reconstruction.ReadingBasis

set_option autoImplicit false

/-- A bounded real-linear annular reading has a transverse amplitude
representative in the physical pairing convention. -/
theorem stationWardRiesz {L : Amp → ℝ}
    (lin : ∀ f, Annular f → ∀ g, Annular g → ∀ t : ℝ,
      L (f + t • g) = L f + t * L g)
    {K : ℝ} (hK : 0 ≤ K) (price : ∀ f, Annular f → |L f| ≤ K * normAmp f) :
    ∃ a : Amp, Amplitude a ∧ ∀ f, Annular f → L f = 2 * (pairAmp f a).im := by
  let V : Submodule ℝ Amp := {
    carrier := {f | Annular f}
    zero_mem' := annular_zero
    add_mem' := annular_add
    smul_mem' t _ hf := annular_const_smul (t : ℂ) hf }
  have annular (f : V) : Annular (f : Amp) := f.property
  let T : V →ₗ[ℝ] screenSpace := {
    toFun f := ⟨ampLp f, by
      have hf := (annular f).1
      change ∀ᵐ k ∂volume, Screen k (frameRep (ampLp f) k)
      filter_upwards [frameRep_ampLp hf, hf.2] with k he hk
      rwa [he]⟩
    map_add' f g := Subtype.ext (ampLp_add (annular f).1 (annular g).1)
    map_smul' t f := Subtype.ext (ampLp_smul (t : ℂ) (annular f).1) }
  have hZero : L 0 = 0 := by simpa using price 0 annular_zero
  let F : V →ₗ[ℝ] ℝ := {
    toFun f := L f
    map_add' f g := by
      change L ((f : Amp) + (g : Amp)) = L f + L g
      simpa only [one_smul, one_mul] using lin f (annular f) g (annular g) 1
    map_smul' t f := by
      change L (t • (f : Amp)) = t * L f
      simpa only [zero_add, hZero] using lin 0 annular_zero f (annular f) t }
  obtain ⟨G, -, hF⟩ := extend_form T F hK (fun f => by
    change ‖L (f : Amp)‖ ≤ K * ‖ampLp (f : Amp)‖
    rw [Real.norm_eq_abs, ampLp_norm (annular f).1]
    exact price f (annular f))
  obtain ⟨v, -, hInner⟩ := dual_vector (E := ↥screenSpace) G
  let s : ℂ := ((2 : ℝ)⁻¹ : ℂ) * Complex.I
  have hv := screen_valid v
  refine ⟨s • frameRep v, amplitude_smul s hv, ?_⟩
  intro f hf
  have hRe : (pairAmp f (frameRep v)).re = L f := by
    rw [← ampLp_inner hf.1 hv, screen_rep]
    have he := hInner (T ⟨f, hf⟩)
    rw [real_inner_comm] at he
    exact he.trans (hF ⟨f, hf⟩)
  rw [pair_smul_right]
  dsimp only [s]
  rw [mul_assoc, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.I_mul_im, hRe]
  ring

end QG.Scalar.Measurements.Stations
