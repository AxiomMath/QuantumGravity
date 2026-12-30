import QG.Boson.FreeFlight

/-! The representation laws on the completed Fock space. The boost
composition descends through the null quotient on both tensor indices.
Translation parameters use the positive-time spectral character. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace
namespace QG.Boson
open ScalarModel Recognition

def translateAmp (a : Four) (f : Amp) : Amp :=
  fun k i => Complex.exp (-Complex.I * (minkowski a (nullVec k) : ℂ)) * f k i

theorem translateAmp_eq (a : Four) (f : Amp) :
    translateAmp a f = freeFlight (-a.1) (spaceAmp a.2 f) := by
  funext k i
  simp only [translateAmp, freeFlight, spaceAmp, minkowski, nullVec, ← mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf

theorem translate_valid (a : Four) {f : Amp} (hf : Amplitude f) :
    Amplitude (translateAmp a f) := by
  rw [translateAmp_eq]
  exact freeFlight_valid _ (space_valid _ hf)

theorem transform_translate (A : Lorentz) (a : Four) (f : Amp) :
    transformAmp A (translateAmp a f) = translateAmp (A.L a) (transformAmp A f) := by
  funext k
  have he := A.metric a (nullVec (momentumMap (inverseBoost A) k))
  rw [momentum_null A, momentum_inverse_right] at he
  unfold translateAmp
  rw [transform_multiplier]
  simp only [he]

theorem dilate_compose {L M : ℝ} (hL : 0 < L) (hM : 0 < M) (f : Amp) :
    dilate L (dilate M f) = dilate (L*M) f := by
  funext k i
  rw [dilate, dilate, dilate, Real.mul_rpow hL.le hM.le, Complex.ofReal_mul, mul_assoc,
    smul_smul, mul_comm M L]

theorem dilate_translate {L : ℝ} (hL : 0 < L) (a : Four) (f : Amp) :
    dilate L (translateAmp a f) = translateAmp (L • a) (dilate L f) := by
  funext k i
  have he : minkowski a (nullVec (L • k)) = minkowski (L • a) (nullVec k) := by
    simp only [minkowski, nullVec, norm_smul, Real.norm_of_nonneg hL.le, Prod.smul_fst,
      Prod.smul_snd, real_inner_smul_left, real_inner_smul_right, smul_eq_mul]
    ring
  simp only [dilate, translateAmp, he]
  exact mul_left_comm _ _ _

private theorem nullVec_smul {L : ℝ} (hL : 0 < L) (k : Space3) :
    nullVec (L • k) = L • nullVec k := by
  simp [nullVec, norm_smul, Real.norm_of_nonneg hL.le, Prod.smul_mk]

private theorem screenMap_smul (A : Lorentz) {L : ℝ} (hL : 0 < L) (k : Space3) (r : Axis) :
    screenMap A (L • k) r = screenMap A k r := by
  have e (a b : ℝ) : a / (L * b) * L = a / b := by
    rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]
    calc
      _ = a * b⁻¹ * (L⁻¹ * L) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hL.ne', mul_one]
  simp only [screenMap, PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_of_nonneg hL.le,
    nullVec_smul hL, map_smul, Prod.smul_fst, Prod.smul_snd, smul_smul]
  rw [mul_pow, sq L, mul_assoc L L, mul_div_mul_left _ _ hL.ne', e, e]

theorem transform_dilate (A : Lorentz) {L : ℝ} (hL : 0 < L) (f : Amp) :
    transformAmp A (dilate L f) = dilate L (transformAmp A f) := by
  funext k a
  let p := (A.L.symm (nullVec k)).2
  have he : (A.L.symm (nullVec (L • k))).2 = L • p := by
    rw [nullVec_smul hL, map_smul]
    rfl
  rcases a with ⟨i,j⟩ | ⟨⟩ <;>
    simp only [transformAmp, dilate, he, p, norm_smul, Real.norm_of_nonneg hL.le,
      mul_div_mul_left _ _ hL.ne', screenMap_smul A hL, Finset.mul_sum] <;>
    simp only [mul_left_comm]

namespace Sectors
variable {H : Hilbert} (S : Sectors H) {h : ℝ}

theorem boost_compose (A B : Lorentz) (v : H.E) :
    S.boost A (S.boost B v) = S.boost (composeBoost A B) v := by
  have he : (S.boost B).trans (S.boost A) = S.boost (composeBoost A B) := by
    apply unitaryOnTotal S.total
    rintro ⟨f,hf⟩
    change S.boost A (S.boost B (S.expVec f)) = S.boost _ (S.expVec f)
    rw [S.helicity B f hf, S.helicity A _ (transform_valid B hf), S.helicity _ f hf]
    exact S.expVec_congr (transform_valid A (transform_valid B hf)) (transform_valid _ hf)
      (transform_compose A B f)
  exact DFunLike.congr_fun he v

theorem boost_identity (v : H.E) : S.boost identityBoost v = v := by
  have he : S.boost identityBoost = LinearIsometryEquiv.refl ℂ H.E := by
    apply unitaryOnTotal S.total
    rintro ⟨f,hf⟩
    let B := identityBoost
    change S.boost identityBoost (S.expVec f) = S.expVec f
    rw [← inverse_compose_boost B, ← S.boost_compose, S.helicity _ f hf,
      S.helicity _ _ (transform_valid B hf)]
    exact S.expVec_congr (transform_valid _ (transform_valid B hf)) hf (transform_inverse B hf)
  exact DFunLike.congr_fun he v

theorem scaling_compose {L M : ℝ} (hL : 0 < L) (hM : 0 < M) (v : H.E) :
    S.scaling L (S.scaling M v) = S.scaling (L*M) v := by
  have he : (S.scaling M).trans (S.scaling L) = S.scaling (L*M) := by
    apply unitaryOnTotal S.total
    rintro ⟨f,hf⟩
    change S.scaling L (S.scaling M (S.expVec f)) = S.scaling _ (S.expVec f)
    rw [S.scalingLaw _ hM f hf, S.scalingLaw _ hL _ (dilate_valid hM hf),
      S.scalingLaw _ (mul_pos hL hM) _ hf, dilate_compose hL hM]
  exact DFunLike.congr_fun he v

theorem scaling_one (v : H.E) : S.scaling 1 v = v :=
  (S.scaling 1).injective (by rw [S.scaling_compose one_pos one_pos, mul_one])

theorem boost_scaling (A : Lorentz) {L : ℝ} (hL : 0 < L) (v : H.E) :
    S.boost A (S.scaling L v) = S.scaling L (S.boost A v) := by
  have he : (S.scaling L).trans (S.boost A) = (S.boost A).trans (S.scaling L) := by
    apply unitaryOnTotal S.total
    rintro ⟨f,hf⟩
    simp only [LinearIsometryEquiv.trans_apply, S.scalingLaw L hL f hf, S.helicity A f hf,
      S.helicity A _ (dilate_valid hL hf), S.scalingLaw L hL _ (transform_valid A hf),
      transform_dilate A hL]
  exact DFunLike.congr_fun he v

theorem on_translation (hh : 0 < h) (a : Four) {f : Amp} (hf : Amplitude f) :
    (freeOrbit (S.fock h) hh).V a (S.expVec f) = S.expVec (translateAmp a f) := by
  let T := freeOrbit (S.fock h) hh
  rw [translateAmp_eq, ← S.onFreeFlight hh _ (space_valid a.2 hf), ← T.time,
    ← S.onSpace hh _ hf, T.groupLaw]
  simp [T]

theorem boost_translates (hh : 0 < h) (A : Lorentz) (a : Four) (v : H.E) :
    S.boost A ((freeOrbit (S.fock h) hh).V a v) =
      (freeOrbit (S.fock h) hh).V (A.L a) (S.boost A v) := by
  let T := freeOrbit (S.fock h) hh
  have he : (T.V a).trans (S.boost A) = (S.boost A).trans (T.V (A.L a)) := by
    apply unitaryOnTotal S.total
    rintro ⟨f,hf⟩
    simp only [T, LinearIsometryEquiv.trans_apply, S.on_translation hh _ hf, S.helicity A _ hf,
      S.on_translation hh _ (transform_valid A hf), S.helicity A _ (translate_valid a hf),
      transform_translate]
  exact DFunLike.congr_fun he v

theorem scaling_translates (hh : 0 < h) {L : ℝ} (hL : 0 < L) (a : Four) (v : H.E) :
    S.scaling L ((freeOrbit (S.fock h) hh).V a v) =
      (freeOrbit (S.fock h) hh).V (L • a) (S.scaling L v) := by
  let T := freeOrbit (S.fock h) hh
  have he : (T.V a).trans (S.scaling L) = (S.scaling L).trans (T.V (L • a)) := by
    apply unitaryOnTotal S.total
    rintro ⟨f,hf⟩
    simp only [T, LinearIsometryEquiv.trans_apply, S.on_translation hh _ hf, S.scalingLaw _ hL _ hf,
      S.on_translation hh _ (dilate_valid hL hf), S.scalingLaw _ hL _ (translate_valid a hf),
      dilate_translate hL]
  exact DFunLike.congr_fun he v

end Sectors
end QG.Boson
