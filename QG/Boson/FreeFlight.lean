import QG.Boson.WhiteActions
import QG.Boson.Labels

/-! Free waits on exponential vectors and the two reflection laws. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace QG.Boson
open ScalarModel Recognition

variable {f : Amp}

theorem freeFlight_valid (t : ℝ) (hf : Amplitude f) : Amplitude (freeFlight t f) := by
  refine ⟨fun a => ?_, ?_⟩
  · have h : Continuous (fun k : Space3 => Complex.exp (-Complex.I * (t * ‖k‖ : ℝ))) := by
      fun_prop
    refine (hf.1 a).congr_norm (h.aestronglyMeasurable.mul (hf.1 a).aestronglyMeasurable) ?_
    exact ae_of_all _ fun k => by
      simp [freeFlight, Complex.norm_exp, Complex.mul_re]
  · filter_upwards [hf.2] with k hk
    exact screen_smul _ hk

private theorem freeFlight_sign (t : ℝ) (f : Amp) :
    signAmp (freeFlight t f) = freeFlight t (signAmp f) := by
  funext k i
  by_cases hi : i = sc <;> simp [signAmp, freeFlight, hi]

private theorem freeFlight_mate (t : ℝ) (f : Amp) :
    realMate (freeFlight t f) = freeFlight (-t) (realMate f) := by
  funext k i
  simp [realMate, freeFlight, ← Complex.exp_conj]

private theorem time_character_product {h : ℝ} (hh : 0 < h)
    (t : ℝ) {n : ℕ} (k : Shell n) :
    character h (-t, 0) (freeTotal h k) =
      ∏ j, Complex.exp (-Complex.I * (t * ‖k j‖ : ℝ)) := by
  have he : (-t * (freeTotal h k).1 - ⟪(0 : Space3),(freeTotal h k).2⟫_ℝ) / h =
      -(∑ j, t * ‖k j‖) := by
    rw [inner_zero_left, sub_zero, freeTotal_time, ← Finset.mul_sum, ← Finset.mul_sum]
    field_simp [hh.ne']
  rw [character]
  change Complex.exp (Complex.I * (((-t * (freeTotal h k).1 -
    ⟪(0 : Space3),(freeTotal h k).2⟫_ℝ) / h : ℝ) : ℂ)) = _
  rw [he, Complex.ofReal_neg, mul_neg, ← neg_mul, Complex.ofReal_sum,
    Finset.mul_sum, Complex.exp_sum]

namespace Sectors

variable {H : Hilbert} (S : Sectors H) {h : ℝ}

theorem onFreeFlight (hh : 0 < h) (t : ℝ) (hf : Amplitude f) :
    (S.fock h).free t (S.expVec f) = S.expVec (freeFlight t f) := by
  rw [← QG.Spectral.translations_time (S.fock h) t,
    QG.Spectral.translations_spectral]
  apply S.ext
  intro n
  filter_upwards [S.charge_bounded (charBB h (-t, 0)) n (S.expVec f),
    S.exponential hf n, S.exponential (freeFlight_valid t hf) n] with k hc hf' ht
  rw [hc, hf', ht]
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, exponentialSector, freeFlight, Finset.prod_mul_distrib,
    time_character_product hh, mul_div_assoc]

theorem sign_free (hh : 0 < h) (t : ℝ) (v : H.E) :
    S.sign ((S.fock h).free t v) = (S.fock h).free t (S.sign v) := by
  let U := QG.Spectral.translations (S.fock h).charge h (-t, 0)
  have hU (v : H.E) : U v = (S.fock h).free t v := QG.Spectral.translations_time (S.fock h) t v
  have he : U.trans S.sign = S.sign.trans U := by
    apply unitaryOnTotal S.total
    rintro ⟨f, hf⟩
    change S.sign (U (S.expVec f)) = U (S.sign (S.expVec f))
    simp only [hU, S.onFreeFlight hh t hf, S.onSign hf,
      S.onSign (freeFlight_valid t hf), S.onFreeFlight hh t (sign_valid hf), freeFlight_sign]
  have hv := DFunLike.congr_fun he v
  change S.sign (U v) = U (S.sign v) at hv
  simpa only [hU] using hv

theorem mate_free (hh : 0 < h) (t : ℝ) (v : H.E) :
    S.mate ((S.fock h).free t v) = (S.fock h).free (-t) (S.mate v) := by
  let U (u : ℝ) := QG.Spectral.translations (S.fock h).charge h (-u, 0)
  have hU (u : ℝ) (v : H.E) : U u v = (S.fock h).free u v :=
    QG.Spectral.translations_time (S.fock h) u v
  let V : H.E ≃ₛₗᵢ[starRingEnd ℂ] H.E := (U t).trans S.mateEquiv
  have he : S.mateEquiv.trans V = U (-t) := by
    apply unitaryOnTotal S.total
    rintro ⟨f, hf⟩
    change S.mate (U t (S.mate (S.expVec f))) = U (-t) (S.expVec f)
    rw [hU, hU, S.onMate f hf, S.onFreeFlight hh t (mate_valid hf),
      S.onMate _ (freeFlight_valid t (mate_valid hf)), freeFlight_mate,
      mate_involutive, S.onFreeFlight hh (-t) hf]
  have hv := DFunLike.congr_fun he (S.mate v)
  change S.mate (U t (S.mate (S.mate v))) = U (-t) (S.mate v) at hv
  simpa only [S.mate_sq v, hU] using hv

end Sectors

/-- Flip the scalar component of the position and momentum slices. -/
def scalarLabel (z : Label) : Label := ((z.1.1, -z.1.2), (z.2.1, -z.2.2))

/-- Reverse the momentum slice. -/
def reverseLabel (z : Label) : Label := (z.1, -z.2)

private theorem fourierSlice_scalar (s : Slice) :
    fourierSlice (s.1, -s.2) = signAmp (fourierSlice s) := by
  funext k i
  rcases i with i | i
  · simp [fourierSlice, signAmp, sc]
  · cases i
    simp only [signAmp, sc, ↓reduceIte]
    change transform (-s.2) k = -transform s.2 k
    calc
      _ = Labels.transformSchwartz (-s.2) k := (Labels.transformSchwartz_apply (-s.2) k).symm
      _ = _ := by rw [map_neg, neg_apply, Labels.transformSchwartz_apply]

theorem amplitude_scalarLabel (h : ℝ) (z : Label) :
    amplitude h (scalarLabel z) = signAmp (amplitude h z) := by
  funext k i
  have hpos : fourierSlice (scalarLabel z).1 = signAmp (fourierSlice z.1) := fourierSlice_scalar _
  have hmom : fourierSlice (scalarLabel z).2 = signAmp (fourierSlice z.2) := fourierSlice_scalar _
  by_cases hi : i = sc <;> simp [amplitude, hpos, hmom, signAmp, hi]
  ring

theorem amplitude_reverseLabel (h : ℝ) (z : Label) :
    amplitude h (reverseLabel z) = realMate (amplitude h z) := by
  funext k i
  have hmate (s : Slice) : conj (fourierSlice s (-k) i) = fourierSlice s k i :=
    congrFun (congrFun (fourierSlice_mate s) k) i
  have hneg (s : Slice) : fourierSlice (-s) = -fourierSlice s := by
    rw [← neg_one_smul ℝ s, Labels.fourierSlice_smul, neg_one_smul]
  simp only [reverseLabel, realMate, amplitude, hneg, Pi.neg_apply, map_div₀, map_add, map_mul,
    Complex.conj_ofReal, Complex.conj_I, norm_neg, hmate]
  ring

end QG.Boson
