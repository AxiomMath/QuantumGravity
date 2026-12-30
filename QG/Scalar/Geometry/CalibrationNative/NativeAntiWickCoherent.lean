import QG.Scalar.Geometry.CalibrationNative.NativeAperture
import QG.Boson.AmpSpace

/-! The diagonal of the native finite-rank anti-Wick contract on the
normalized Fock displacement column. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace QG.Scalar.Geometry.NativeAntiWickCoherent
open ScalarModel Boson

abbrev MeshSpace (P : DS.Modes) := EuclideanSpace ℂ (Fin P.d)

def label (P : DS.Modes) (f : Amp) : MeshSpace P :=
  WithLp.toLp 2 (fun i => pairAmp (P.b i) f)

open private amplitude_sum from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement

private theorem vector_valid (P : DS.Modes) (z : MeshSpace P) : Amplitude (P.vector z) :=
  amplitude_sum _ _ fun i _ => amplitude_smul _ (P.valid i)

private theorem pair_vector (P : DS.Modes) {f : Amp} (hf : Amplitude f)
    (z : MeshSpace P) : pairAmp f (P.vector z) = ⟪label P f, z⟫_ℂ := by
  classical
  have h (t : Finset (Fin P.d)) :
      pairAmp f (∑ i ∈ t, z i • P.b i) = ∑ i ∈ t, z i * conj (pairAmp (P.b i) f) := by
    induction t using Finset.induction_on with
    | empty => simp [pairAmp]
    | insert i t hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, pair_add_right _ _ hf, ih,
        pair_smul_right, pair_conj]
      · exact amplitude_smul _ (P.valid i)
      · exact amplitude_sum _ _ fun l _ => amplitude_smul _ (P.valid l)
  exact h _

theorem label_vector (P : DS.Modes) (z : MeshSpace P) : label P (P.vector z) = z := by
  ext i
  change pairAmp (P.b i) (P.vector z) = z i
  rw [pair_vector P (P.valid i), EuclideanSpace.inner_eq_star_dotProduct]
  simp [label, dotProduct, P.ortho, Pi.star_apply]

private theorem pair_project (P : DS.Modes) {f : Amp} (hf : Amplitude f) :
    pairAmp f (DS.Modes.project P f) = ((‖label P f‖ ^ 2 : ℝ) : ℂ) := by
  change pairAmp f (P.vector (label P f)) = _
  rw [pair_vector P hf, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

private theorem pair_sub_project (P : DS.Modes) {f : Amp} (hf : Amplitude f) :
    pairAmp f (f - DS.Modes.project P f) =
      pairAmp f f - ((‖label P f‖ ^ 2 : ℝ) : ℂ) := by
  change pairAmp f (f - P.vector (label P f)) = _
  rw [sub_eq_add_neg, pair_add_right hf (amplitude_neg (vector_valid P (label P f))) hf]
  have he : (-P.vector (label P f)) = (-1 : ℂ) • P.vector (label P f) := by simp
  rw [he, pair_smul_right, show P.vector (label P f) = DS.Modes.project P f from rfl, pair_project P hf]
  ring

private theorem diagonalExponent (P : DS.Modes) {f : Amp} (hf : Amplitude f) (z : MeshSpace P) :
    -(↑(‖label P f‖ ^ 2 : ℝ) : ℂ) +
      (pairAmp f (P.vector z) + pairAmp (P.vector z) f - (‖z‖ ^ 2 : ℝ)) =
        -((‖z - label P f‖ ^ 2 : ℝ) : ℂ) := by
  have h := pair_vector P hf z
  rw [← pair_conj f (P.vector z), h, norm_sub_sq (𝕜 := ℂ), inner_re_symm]
  rw [show ⟪label P f,z⟫_ℂ + conj ⟪label P f,z⟫_ℂ =
    ((2 * (⟪label P f,z⟫_ℂ).re : ℝ) : ℂ) by
      apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im,
          Complex.ofReal_re, Complex.ofReal_im] <;> ring]
  change -(↑(‖label P f‖ ^ 2 : ℝ) : ℂ) + ((↑(2 * (⟪label P f,z⟫_ℂ).re : ℝ) : ℂ) -
    ↑(‖z‖ ^ 2 : ℝ)) = -(↑(‖z‖ ^ 2 - 2 * (⟪label P f,z⟫_ℂ).re + ‖label P f‖ ^ 2 : ℝ) : ℂ)
  push_cast
  ring

/-- The same middle anti-Wick operator has its ordinary Gaussian
convolution on the normalized coherent diagonal. The Gaussian is in
the mesh coefficient space with Lebesgue volume. -/
theorem antiWick_coherent_diagonal {H : Hilbert} (F : Fock H 1) (P : DS.Modes)
    {B : Amp → ℝ} {T : Op H} (hT : DS.antiWick F P B T) {f : Amp} (hf : Amplitude f) :
    (⟪F.D f F.o,T (F.D f F.o)⟫_ℂ).re =
      ∫ ξ : MeshSpace P, B (P.vector (ξ + label P f)) *
        Real.exp (-‖ξ‖ ^ 2) / Real.pi ^ P.d := by
  have h := (hT.2 f f hf hf).2
  have hz : pairAmp f 0 = 0 := by simp [pairAmp]
  have hColumn : F.D f F.o = Complex.exp (-pairAmp f f / 2) • F.expVec f := by
    rw [Fock.o, F.ordinary f 0 hf zero_amplitude, hz, sub_zero, add_zero]
  rw [hColumn, map_smul, inner_smul_left, inner_smul_right, h, pair_sub_project P hf]
  have hNeg : conj (Complex.exp (-pairAmp f f / 2)) = Complex.exp (-pairAmp f f / 2) := by
    rw [← Complex.exp_conj, map_div₀, map_neg, pair_conj]
    rw [map_ofNat]
  rw [hNeg, ← mul_assoc, ← Complex.exp_add, ← mul_assoc, ← Complex.exp_add]
  have hCancel : -pairAmp f f / 2 + -pairAmp f f / 2 +
      (pairAmp f f - (↑(‖label P f‖ ^ 2 : ℝ) : ℂ)) = -(↑(‖label P f‖ ^ 2 : ℝ) : ℂ) := by ring
  rw [hCancel, ← integral_const_mul]
  have hInt : (∫ z : MeshSpace P,
      Complex.exp (-(↑(‖label P f‖ ^ 2 : ℝ) : ℂ)) *
        ((B (P.vector z) : ℂ) * Complex.exp
          (pairAmp f (P.vector z) + pairAmp (P.vector z) f - (‖z‖ ^ 2 : ℝ)) /
            (Real.pi : ℂ) ^ P.d)) =
      ∫ z : MeshSpace P, (↑(B (P.vector z) * Real.exp (-‖z - label P f‖ ^ 2) /
        Real.pi ^ P.d) : ℂ) := by
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_exp]
      have he := diagonalExponent P hf z
      push_cast at he
      rw [← mul_div_assoc, mul_left_comm, ← mul_assoc, mul_assoc _ (Complex.exp _) (Complex.exp _),
        ← Complex.exp_add, he]
  change Complex.re _ = _
  rw [hInt, integral_complex_ofReal, Complex.ofReal_re]
  let g (z : MeshSpace P) := B (P.vector z) * Real.exp (-‖z - label P f‖ ^ 2) / Real.pi ^ P.d
  rw [← integral_add_right_eq_self (μ := (volume : Measure (MeshSpace P))) g (label P f)]
  simp [g]

end QG.Scalar.Geometry.NativeAntiWickCoherent
