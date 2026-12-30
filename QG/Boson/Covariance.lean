import QG.Boson.Cut
import QG.Boson.Invariance
import QG.Boson.FreeFlight

/-! Action of spatial translations, scalar parity and the antiunitary
momentum reversal on the cut field, for any choice of white basis. -/

noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace QG.Boson

open ScalarModel

namespace Sectors
variable {H : Hilbert} (S : Sectors H)

theorem space_vac {h : ℝ} (hh : 0 < h) (x : Space3) :
    (freeOrbit (S.fock h) hh).V (0,x) S.vac = S.vac := by
  rw [(freeOrbit (S.fock h) hh).spectral]
  exact vacuum_character (S.fock h) (0,x)

theorem sign_vac : S.sign S.vac = S.vac := by
  rw [vac, S.onSign zero_amplitude]
  congr 1
  funext k i
  simp [signAmp]

theorem mate_vac : S.mate S.vac = S.vac := by
  rw [vac, S.onMate _ zero_amplitude]
  congr 1
  funext k i
  simp [realMate]

end Sectors

namespace Shear
variable {c : Constants} {H : Hilbert} (a : Shear c) (S : Sectors H) (b : WhiteBasis)

theorem fourier_invariant {O : realFrameSpace ≃ₗᵢ[ℝ] realFrameSpace} (h : a.Invariant O)
    (d u : realFrameSpace) : (a.form d).fourier u = (a.form (O d)).fourier (O u) := by
  have hl : a.A (O d) (O d) (O u) = a.A d d u := by
    exact (a.swap₂ _ _ _).trans ((a.swap₁ _ _ _).trans ((h u d).trans
      ((a.swap₁ _ _ _).trans (a.swap₂ _ _ _))))
  have hr : (a.form (O d)).r = (a.form d).r := h d d
  have hL : (a.form (O d)).L (O u) = (a.form d).L u := congrArg (3 * ·) hl
  have hb : (a.form (O d)).B (O u) (O u) = (a.form d).B u u := congrArg (3 * ·) (h d u)
  simp only [WickForm.fourier, gaussFactor, O.norm_map, hr, hL, hb]

theorem fourier_neg (d u : realFrameSpace) :
    conj (Complex.I * (a.form d).fourier u) = Complex.I * (a.form (-d)).fourier u := by
  obtain ⟨hb,hl,hr⟩ := a.moment_coeff (-1) d u u
  rw [neg_one_smul ℝ d] at hb hr hl
  simp only [WickForm.fourier, gaussFactor, hb, hl, hr, smul_apply,
    smul_eq_mul, map_mul, map_sub, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_conj,
    map_div₀, map_neg, map_ofNat]
  push_cast
  ring

theorem space_W (x : Space3) {f : Amp} (hf : Amplitude f) (v : H.E) :
    (freeOrbit (S.fock c.hbar) c.quantum).V (0,x) (a.W S b f v) =
      a.W S b (spaceAmp x f) ((freeOrbit (S.fock c.hbar) c.quantum).V (0,x) v) := by
  rw [W_apply, W_apply, S.space_displacement c.quantum x hf, shift_space x hf]
  exact congrArg (S.displacement _) ((a.form (shift f)).action_unitary S b b _ _
    _ (S.space_vac c.quantum x) (S.space_M c.quantum x)
    (a.fourier_invariant (a.space_invariant x) (shift f)) _ v)

theorem sign_W (z : Label) (v : H.E) :
    S.sign ((a.cutField S b).W z v) = (a.cutField S b).W (scalarLabel z) (S.sign v) := by
  let f := amplitude c.hbar z
  have hf := amplitude_valid c.quantum z
  change S.sign (a.W S b f v) = a.W S b (amplitude c.hbar (scalarLabel z)) (S.sign v)
  rw [W_apply, W_apply, amplitude_scalarLabel, S.sign_displacement hf, shift_sign hf]
  exact congrArg (S.displacement _) ((a.form (shift f)).action_unitary S b b _ _ _
    S.sign_vac S.sign_M (a.fourier_invariant a.sign_invariant (shift f)) _ v)

theorem mate_W (z : Label) (v : H.E) :
    S.mate ((a.cutField S b).W z v) = (a.cutField S b).W (reverseLabel z) (S.mate v) := by
  let f := amplitude c.hbar z
  have hf := amplitude_valid c.quantum z
  change S.mate (a.W S b f v) = a.W S b (amplitude c.hbar (reverseLabel z)) (S.mate v)
  rw [W_apply, W_apply, amplitude_reverseLabel, S.mate_displacement hf, shift_mate hf]
  let P := a.form (shift f)
  let T (t : ℝ) : Unitary H H := S.mateEquiv.trans ((P.action S b t).trans S.mateEquiv)
  refine congrArg (S.displacement _) (P.action_covariant S b b
    (a.form (-signFrame (shift f))) signFrame S.mate T Complex.conjCLE.toContinuousLinearMap
    S.mateEquiv.surjective S.mateEquiv.isometry S.mate_vac S.mate_M S.anti ?_ ?_ _ v)
  · intro t w
    change S.mate (P.action S b t (S.mate (S.mate w))) = _
    rw [S.mate_sq]
  intro u
  change conj (Complex.I * (a.form (shift f)).fourier u) = _
  rw [a.fourier_invariant a.sign_invariant, a.fourier_neg]

end Shear
end QG.Boson
