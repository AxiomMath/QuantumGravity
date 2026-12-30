import QG.Boson.Joint
import QG.Boson.Spatial

/-! Spatial translations and the two reflections on the white coordinates
and on their ordinary Weyl operators. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace QG.Boson
open ScalarModel Recognition

variable {f g : Amp}

def spaceAmp (x : Space3) (f : Amp) : Amp :=
  fun k a => Complex.exp (-Complex.I * (⟪x,k⟫_ℝ : ℂ)) * f k a

theorem space_valid (x : Space3) (hf : Amplitude f) : Amplitude (spaceAmp x f) := by
  refine ⟨fun a => ?_, ?_⟩
  · have h : Continuous (fun k : Space3 => Complex.exp (-Complex.I * (⟪x,k⟫_ℝ : ℂ))) := by
      fun_prop
    refine (hf.1 a).congr_norm (h.aestronglyMeasurable.mul (hf.1 a).aestronglyMeasurable) ?_
    exact ae_of_all _ fun k => by
      simp [spaceAmp, Complex.norm_exp, Complex.mul_re]
  · filter_upwards [hf.2] with k hk
    exact screen_smul _ hk

theorem space_add (x : Space3) (f g : Amp) :
    spaceAmp x (f + g) = spaceAmp x f + spaceAmp x g := by
  funext k a
  simp [spaceAmp, mul_add]

private theorem space_smul (x : Space3) (z : ℂ) (f : Amp) :
    spaceAmp x (z • f) = z • spaceAmp x f := by
  funext k a
  simp [spaceAmp, smul_eq_mul, mul_left_comm]

theorem space_pair (x : Space3) (f g : Amp) :
    pairAmp (spaceAmp x f) (spaceAmp x g) = pairAmp f g := by
  apply integral_congr_ae
  refine ae_of_all _ fun k => Finset.sum_congr rfl fun a _ => ?_
  let z := Complex.exp (-Complex.I * (⟪x,k⟫_ℝ : ℂ))
  have h : conj z * z = 1 := by
    rw [Complex.conj_mul']
    simp [z, Complex.norm_exp, Complex.mul_re]
  change conj (z * f k a) * (z * g k a) = _
  rw [map_mul]
  calc
    _ = (conj z * z) * (conj (f k a) * g k a) := by ring
    _ = _ := by rw [h, one_mul]

theorem spaceAmp_add (x y : Space3) (f : Amp) :
    spaceAmp (x + y) f = spaceAmp x (spaceAmp y f) := by
  funext k a
  simp only [spaceAmp, inner_add_left, Complex.ofReal_add, mul_add, Complex.exp_add, mul_assoc]

@[simp] theorem spaceAmp_zero (f : Amp) : spaceAmp 0 f = f := by
  funext k a
  simp [spaceAmp]

theorem space_inverse (x : Space3) (f : Amp) : spaceAmp x (spaceAmp (-x) f) = f := by
  rw [← spaceAmp_add, add_neg_cancel, spaceAmp_zero]

theorem space_mate (x : Space3) (f : Amp) :
    realMate (spaceAmp x f) = spaceAmp x (realMate f) := by
  funext k a
  simp [realMate, spaceAmp, inner_neg_right, ← Complex.exp_conj]

theorem sign_add (f g : Amp) : signAmp (f + g) = signAmp f + signAmp g := by
  funext k a
  by_cases ha : a = sc <;> simp [signAmp, ha, add_comm]

private theorem sign_smul (z : ℂ) (f : Amp) : signAmp (z • f) = z • signAmp f := by
  funext k a
  by_cases ha : a = sc <;> simp [signAmp, ha, smul_eq_mul]

theorem sign_mate (f : Amp) : realMate (signAmp f) = signAmp (realMate f) := by
  funext k a
  by_cases ha : a = sc <;> simp [signAmp, realMate, ha]

private theorem space_congr (x : Space3) (he : f =ᵐ[volume] g) :
    spaceAmp x f =ᵐ[volume] spaceAmp x g := by
  filter_upwards [he] with k hk
  funext a
  simp only [spaceAmp, hk]

private theorem sign_congr (he : f =ᵐ[volume] g) :
    signAmp f =ᵐ[volume] signAmp g := by
  filter_upwards [he] with k hk
  funext a
  simp only [signAmp, hk]

private theorem space_real (x : Space3) (hf : RealSection f) : RealSection (spaceAmp x f) :=
  ⟨space_valid x hf.1, (EventuallyEq.of_eq (space_mate x f)).trans (space_congr x hf.2)⟩

private theorem sign_real (hf : RealSection f) : RealSection (signAmp f) :=
  ⟨sign_valid hf.1, (EventuallyEq.of_eq (sign_mate f)).trans (sign_congr hf.2)⟩

private theorem frame_eq {u v : realFrameSpace}
    (h : frameRep u =ᵐ[volume] frameRep v) : u = v :=
  Subtype.ext (frameRep_ext h)

private def frameAction (T Tinv : Amp → Amp)
    (hT : ∀ {f}, RealSection f → RealSection (T f))
    (hTinv : ∀ {f}, RealSection f → RealSection (Tinv f))
    (hcongr : ∀ {f g : Amp}, f =ᵐ[volume] g → T f =ᵐ[volume] T g)
    (hcongrInv : ∀ {f g : Amp}, f =ᵐ[volume] g → Tinv f =ᵐ[volume] Tinv g)
    (hleft : Function.LeftInverse Tinv T) (hright : Function.RightInverse Tinv T)
    (hadd : ∀ f g, T (f + g) = T f + T g)
    (hsmul : ∀ (r : ℝ) f, T ((r : ℂ) • f) = (r : ℂ) • T f)
    (hpair : ∀ f, pairAmp (T f) (T f) = pairAmp f f) :
    realFrameSpace ≃ₗᵢ[ℝ] realFrameSpace where
  toFun u := realFrameOfAmp _ (hT (frameRep_real u))
  invFun u := realFrameOfAmp _ (hTinv (frameRep_real u))
  left_inv u := by
    apply frame_eq
    exact (realFrameOfAmp_rep _ _).trans
      ((hcongrInv (realFrameOfAmp_rep _ _)).trans (EventuallyEq.of_eq (hleft _)))
  right_inv u := by
    apply frame_eq
    exact (realFrameOfAmp_rep _ _).trans
      ((hcongr (realFrameOfAmp_rep _ _)).trans (EventuallyEq.of_eq (hright _)))
  map_add' u v := by
    apply frame_eq
    refine (realFrameOfAmp_rep _ _).trans ((hcongr (frameRep_add u v)).trans ?_)
    rw [hadd]
    exact (((realFrameOfAmp_rep _ _).add (realFrameOfAmp_rep _ _)).symm.trans
      (frameRep_add _ _).symm)
  map_smul' r u := by
    apply frame_eq
    refine (realFrameOfAmp_rep _ _).trans ((hcongr (frameRep_smul (r : ℂ) u)).trans ?_)
    rw [hsmul]
    exact (((realFrameOfAmp_rep _ _).const_smul (r : ℂ)).symm.trans (frameRep_smul _ _).symm)
  norm_map' u := by
    let w := realFrameOfAmp (T (frameRep u)) (hT (frameRep_real u))
    change ‖w‖ = ‖u‖
    have hw : frameRep w =ᵐ[volume] T (frameRep u) := realFrameOfAmp_rep _ _
    have hi : ⟪w,w⟫_ℝ = ⟪u,u⟫_ℝ := by
      rw [realFrame_inner_rep w w, realFrame_inner_rep u u, realFrame_pair_congr hw hw, hpair]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by simpa only [real_inner_self_eq_norm_sq] using hi)

def spaceFrame (x : Space3) : realFrameSpace ≃ₗᵢ[ℝ] realFrameSpace :=
  frameAction (spaceAmp x) (spaceAmp (-x))
    (space_real x) (space_real (-x)) (space_congr x) (space_congr (-x))
    (fun f => by simpa only [neg_neg] using space_inverse (-x) f) (space_inverse x)
    (space_add x) (fun r => space_smul x r) (fun f => space_pair x f f)

theorem spaceFrame_rep (x : Space3) (u : realFrameSpace) :
    frameRep (spaceFrame x u) =ᵐ[volume] spaceAmp x (frameRep u) :=
  realFrameOfAmp_rep _ (space_real x (frameRep_real u))

def signFrame : realFrameSpace ≃ₗᵢ[ℝ] realFrameSpace :=
  frameAction signAmp signAmp sign_real sign_real sign_congr sign_congr
    sign_involutive sign_involutive sign_add (fun r => sign_smul r) (fun f => sign_pair f f)

theorem signFrame_rep (u : realFrameSpace) :
    frameRep (signFrame u) =ᵐ[volume] signAmp (frameRep u) :=
  realFrameOfAmp_rep _ (sign_real (frameRep_real u))

theorem space_shiftAmp (x : Space3) (f : Amp) :
    shiftAmp (spaceAmp x f) = spaceAmp x (shiftAmp f) := by
  have hrotate : rotateScalar (spaceAmp x f) = spaceAmp x (rotateScalar f) := by
    funext k a
    by_cases ha : a = sc <;> simp [rotateScalar, signAmp, undoScalar, spaceAmp, ha,
      mul_left_comm]
  rw [shiftAmp, hrotate, space_mate, shiftAmp, space_smul]
  congr 1
  funext k a
  simp [spaceAmp, mul_sub]

theorem sign_shiftAmp (f : Amp) : shiftAmp (signAmp f) = signAmp (shiftAmp f) := by
  have hrotate : rotateScalar (signAmp f) = signAmp (rotateScalar f) := by
    funext k a
    by_cases ha : a = sc <;> simp [rotateScalar, signAmp, undoScalar, ha]
  rw [shiftAmp, hrotate, sign_mate, shiftAmp, sign_smul]
  congr 1
  funext k a
  by_cases ha : a = sc <;> simp [signAmp, ha, sub_eq_add_neg, add_comm]

theorem mate_shiftAmp (f : Amp) : shiftAmp (realMate f) = -signAmp (shiftAmp f) := by
  funext k a
  by_cases ha : a = sc <;>
    simp only [shiftAmp, rotateScalar, signAmp, undoScalar, realMate, ha, ite_true,
      ite_false, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul, map_mul,
      map_neg, Complex.conj_I, neg_neg, Complex.conj_conj] <;> ring

theorem shift_space (x : Space3) (hf : Amplitude f) :
    shift (spaceAmp x f) = spaceFrame x (shift f) := by
  apply frame_eq
  exact (shift_rep (space_valid x hf)).trans
    ((EventuallyEq.of_eq (space_shiftAmp x f)).trans
      ((space_congr x (shift_rep hf)).symm.trans (spaceFrame_rep x _).symm))

theorem shift_sign (hf : Amplitude f) : shift (signAmp f) = signFrame (shift f) := by
  apply frame_eq
  exact (shift_rep (sign_valid hf)).trans
    ((EventuallyEq.of_eq (sign_shiftAmp f)).trans
      ((sign_congr (shift_rep hf)).symm.trans (signFrame_rep _).symm))

theorem shift_mate (hf : Amplitude f) : shift (realMate f) = -(signFrame (shift f)) := by
  apply frame_eq
  have h := (signFrame_rep (shift f)).trans (sign_congr (shift_rep hf))
  have hn := (frameRep_smul (-1 : ℂ) (signFrame (shift f))).trans (h.const_smul (-1 : ℂ))
  rw [neg_one_smul ℂ, neg_one_smul ℂ] at hn
  exact (shift_rep (mate_valid hf)).trans
    ((EventuallyEq.of_eq (mate_shiftAmp f)).trans hn.symm)

theorem config_space (x : Space3) (u : realFrameSpace) :
    configuration (spaceFrame x u) =ᵐ[volume] spaceAmp x (configuration u) := by
  apply (undo_congr (spaceFrame_rep x u)).trans
  apply EventuallyEq.of_eq
  funext k a
  by_cases ha : a = sc <;> simp [configuration, undoScalar, spaceAmp, ha, mul_left_comm]

theorem config_sign (u : realFrameSpace) :
    configuration (signFrame u) =ᵐ[volume] signAmp (configuration u) := by
  apply (undo_congr (signFrame_rep u)).trans
  apply EventuallyEq.of_eq
  funext k a
  by_cases ha : a = sc <;> simp [configuration, undoScalar, signAmp, ha]

theorem config_mate (u : realFrameSpace) :
    configuration (signFrame u) =ᵐ[volume] realMate (configuration u) := by
  refine (config_sign u).trans ?_
  filter_upwards [(frameRep_real u).2] with k hk
  funext a
  have ha' := congrFun hk a
  change conj (frameRep u (-k) a) = frameRep u k a at ha'
  by_cases ha : a = sc
  · subst a
    simp [configuration, undoScalar, signAmp, realMate, ha']
  · simp [configuration, undoScalar, signAmp, realMate, ha, ha']

private theorem space_character_product {hbar : ℝ} (hh : 0 < hbar)
    (x : Space3) {n : ℕ} (k : Shell n) :
    character hbar (0, x) (freeTotal hbar k) =
      ∏ j, Complex.exp (-Complex.I * (⟪x,k j⟫_ℝ : ℂ)) := by
  have hi : ⟪x,(freeTotal hbar k).2⟫_ℝ = hbar * ∑ j, ⟪x,k j⟫_ℝ := by
    rw [freeTotal_space, inner_sum, Finset.mul_sum]
    simp only [real_inner_smul_right]
  have he : (0 * (freeTotal hbar k).1 - ⟪x,(freeTotal hbar k).2⟫_ℝ) / hbar =
      -(∑ j, ⟪x,k j⟫_ℝ) := by
    rw [hi, zero_mul, zero_sub, neg_div, mul_div_cancel_left₀ _ hh.ne']
  rw [character, he, Complex.ofReal_neg, mul_neg, ← neg_mul, Complex.ofReal_sum,
    Finset.mul_sum, Complex.exp_sum]

namespace Sectors

variable {H : Hilbert} {hbar : ℝ} (S : Sectors H)

theorem onSpace (hh : 0 < hbar) (x : Space3) (hf : Amplitude f) :
    (freeOrbit (S.fock hbar) hh).V (0, x) (S.expVec f) = S.expVec (spaceAmp x f) := by
  rw [(freeOrbit (S.fock hbar) hh).spectral]
  apply S.ext
  intro n
  filter_upwards [S.charge_bounded (charBB hbar (0, x)) n (S.expVec f),
    S.exponential hf n, S.exponential (space_valid x hf) n] with k hc hf' hs
  rw [hc, hf', hs]
  funext a
  simp only [Pi.smul_apply, smul_eq_mul, exponentialSector, spaceAmp, Finset.prod_mul_distrib,
    space_character_product hh, mul_div_assoc]

private theorem unitary_displacement (U : Unitary H H) (T : Amp → Amp)
    (hvalid : ∀ {f}, Amplitude f → Amplitude (T f))
    (hadd : ∀ f g, T (f + g) = T f + T g)
    (hpair : ∀ f g, pairAmp (T f) (T g) = pairAmp f g)
    (hcoherent : ∀ {f}, Amplitude f → U (S.expVec f) = S.expVec (T f))
    (hf : Amplitude f) (v : H.E) :
    U (S.displacement f v) = S.displacement (T f) (U v) := by
  have he : (S.displacement f).trans U = U.trans (S.displacement (T f)) := by
    apply unitaryOnTotal S.total
    intro ⟨g, hg⟩
    change U (S.displacement f (S.expVec g)) = S.displacement (T f) (U (S.expVec g))
    rw [S.ordinary hf hg, map_smul, hcoherent (amplitude_add hf hg), hcoherent hg,
      S.ordinary (hvalid hf) (hvalid hg), hadd]
    simp only [shiftCoeff, hpair]
  exact DFunLike.congr_fun he v

theorem space_displacement (hh : 0 < hbar) (x : Space3) (hf : Amplitude f) (v : H.E) :
    (freeOrbit (S.fock hbar) hh).V (0, x) (S.displacement f v) =
      S.displacement (spaceAmp x f) ((freeOrbit (S.fock hbar) hh).V (0, x) v) :=
  S.unitary_displacement _ _ (space_valid x) (space_add x) (space_pair x) (S.onSpace hh x) hf v

theorem sign_displacement (hf : Amplitude f) (v : H.E) :
    S.sign (S.displacement f v) = S.displacement (signAmp f) (S.sign v) :=
  S.unitary_displacement _ _ sign_valid sign_add sign_pair S.onSign hf v

theorem mate_add (v w : H.E) : S.mate (v + w) = S.mate v + S.mate w := by
  apply S.ext
  intro n
  refine (S.wave_mate _ n).trans ((mateSector_congr (S.wave_add n v w)).trans ?_)
  refine EventuallyEq.trans ?_ (((S.wave_mate v n).add (S.wave_mate w n)).symm.trans
    (S.wave_add n _ _).symm)
  exact ae_of_all _ fun k => funext fun a => by simp [mateSector]

theorem mate_smul (z : ℂ) (v : H.E) : S.mate (z • v) = conj z • S.mate v := by
  apply S.ext
  intro n
  refine (S.wave_mate _ n).trans ((mateSector_congr (S.wave_smul n z v)).trans ?_)
  refine EventuallyEq.trans ?_ (((S.wave_mate v n).const_smul (conj z)).symm.trans
    (S.wave_smul n (conj z) _).symm)
  exact ae_of_all _ fun k => funext fun a => by simp [mateSector, smul_eq_mul]

def mateEquiv : H.E ≃ₛₗᵢ[starRingEnd ℂ] H.E where
  toFun := S.mate
  invFun := S.mate
  left_inv := S.mate_sq
  right_inv := S.mate_sq
  map_add' := S.mate_add
  map_smul' := S.mate_smul
  norm_map' v := by
    change ‖S.mate v‖ = ‖v‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), S.anti]
    exact Complex.conj_re _

@[simp] theorem mateEquiv_apply (v : H.E) : S.mateEquiv v = S.mate v := rfl

theorem mate_continuous : Continuous S.mate := S.mateEquiv.continuous

theorem mate_displacement (hf : Amplitude f) (v : H.E) :
    S.mate (S.displacement f v) = S.displacement (realMate f) (S.mate v) := by
  let V : H.E ≃ₛₗᵢ[starRingEnd ℂ] H.E := (S.displacement f).trans S.mateEquiv
  let U : Unitary H H := S.mateEquiv.trans V
  have he : U = S.displacement (realMate f) := by
    apply unitaryOnTotal S.total
    intro ⟨g, hg⟩
    change S.mate (S.displacement f (S.mate (S.expVec g))) =
      S.displacement (realMate f) (S.expVec g)
    rw [S.onMate g hg, S.ordinary hf (mate_valid hg), S.mate_smul, S.onMate _ (amplitude_add hf
      (mate_valid hg)), S.ordinary (mate_valid hf) hg]
    have ha : realMate (f + realMate g) = realMate f + g := by
      funext k a
      simp [realMate]
    rw [ha]
    congr 1
    simp only [shiftCoeff, ← Complex.exp_conj, map_sub, map_div₀, map_neg, map_ofNat, ← mate_pair]
    rw [mate_involutive g]
  have hv := DFunLike.congr_fun he (S.mate v)
  change S.mate (S.displacement f (S.mate (S.mate v))) =
    S.displacement (realMate f) (S.mate v) at hv
  rwa [S.mate_sq v] at hv

theorem space_M (hh : 0 < hbar) (x : Space3) (u : realFrameSpace) (v : H.E) :
    (freeOrbit (S.fock hbar) hh).V (0, x) (S.M u v) =
      S.M (spaceFrame x u) ((freeOrbit (S.fock hbar) hh).V (0, x) v) := by
  rw [M, M, S.space_displacement hh x (config_valid u),
    S.displacement_congr (config_valid _) (space_valid x (config_valid u)) (config_space x u)]

theorem sign_M (u : realFrameSpace) (v : H.E) : S.sign (S.M u v) = S.M (signFrame u) (S.sign v) := by
  rw [M, M, S.sign_displacement (config_valid u),
    S.displacement_congr (config_valid _) (sign_valid (config_valid u)) (config_sign u)]

theorem mate_M (u : realFrameSpace) (v : H.E) : S.mate (S.M u v) = S.M (signFrame u) (S.mate v) := by
  rw [M, M, S.mate_displacement (config_valid u),
    S.displacement_congr (config_valid _) (mate_valid (config_valid u)) (config_mate u)]

end Sectors
end QG.Boson
