import QG.Boson.RealFrame
import QG.Boson.Ordinary

/-! Real white coordinates. In amplitude variables the scalar coordinate
is rotated by i. Translation in the white variable is twice the imaginary
part of this rotated amplitude. -/

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate Topology
namespace QG.Boson
open ScalarModel

variable {f g : Amp}

theorem undo_valid (hf : Amplitude f) : Amplitude (undoScalar f) := by
  refine ⟨fun a => ?_, ?_⟩
  · by_cases ha : a = sc
    · simpa only [undoScalar, ha, ite_true] using (hf.1 sc).const_mul (-Complex.I)
    simpa only [undoScalar, ha, ite_false] using hf.1 a
  filter_upwards [hf.2] with k hk
  simpa [Screen, undoScalar, tt, sc] using hk

theorem undo_pair (f g : Amp) : pairAmp (undoScalar f) (undoScalar g) = pairAmp f g := by
  apply integral_congr_ae
  apply ae_of_all
  intro k
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = sc
  · simp only [undoScalar, hi, ite_true, map_mul, map_neg, Complex.conj_I, neg_neg]
    ring_nf
    simp [Complex.I_sq]
  simp [undoScalar, hi]

theorem undo_add (f g : Amp) : undoScalar (f + g) = undoScalar f + undoScalar g := by
  funext k a
  by_cases ha : a = sc <;> simp [undoScalar, ha, mul_add]

theorem undo_smul (c : ℂ) (f : Amp) : undoScalar (c • f) = c • undoScalar f := by
  funext k a
  by_cases ha : a = sc <;> simp [undoScalar, ha, mul_left_comm]

theorem undo_congr (he : f =ᵐ[volume] g) : undoScalar f =ᵐ[volume] undoScalar g := by
  filter_upwards [he] with k hk
  funext i
  simp only [undoScalar, hk]

def rotateScalar (f : Amp) := signAmp (undoScalar f)

theorem rotate_valid (hf : Amplitude f) : Amplitude (rotateScalar f) := sign_valid (undo_valid hf)

theorem undo_rotate (f : Amp) : undoScalar (rotateScalar f) = f := by
  funext k i
  by_cases hi : i = sc <;> simp [rotateScalar, signAmp, undoScalar, hi, ← mul_assoc]

theorem rotate_undo (f : Amp) : rotateScalar (undoScalar f) = f := by
  funext k i
  by_cases hi : i = sc <;> simp [rotateScalar, signAmp, undoScalar, hi, ← mul_assoc]

def configuration (u : realFrameSpace) := undoScalar (frameRep u)

theorem config_valid (u : realFrameSpace) : Amplitude (configuration u) :=
  undo_valid (frameRep_real u).1

theorem config_pair (u v : realFrameSpace) :
    pairAmp (configuration u) (configuration v) = (⟪u,v⟫_ℝ : ℂ) :=
  (undo_pair _ _).trans (realFrame_pair_rep u v)

theorem config_zero : configuration 0 =ᵐ[volume] 0 := by
  apply (undo_congr realFrame_rep_zero).trans
  exact ae_of_all _ fun k => funext fun i => by simp [undoScalar]

theorem config_add (u v : realFrameSpace) :
    configuration (u + v) =ᵐ[volume] configuration u + configuration v := by
  apply (undo_congr (frameRep_add u v)).trans
  exact EventuallyEq.of_eq (undo_add _ _)

theorem config_smul (t : ℝ) (u : realFrameSpace) :
    configuration (t • u) =ᵐ[volume] (t : ℂ) • configuration u := by
  apply (undo_congr (frameRep_smul (t : ℂ) u)).trans
  exact EventuallyEq.of_eq (undo_smul _ _)

theorem config_isometry : Isometry (fun u : realFrameSpace => ampLp (configuration u)) := by
  rw [isometry_iff_dist_eq]
  intro u v
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_eq_norm, dist_eq_norm, norm_sub_sq (𝕜 := ℂ), norm_sub_sq_real,
    ampLp_inner (config_valid u) (config_valid v), config_pair]
  have h (w : realFrameSpace) : ‖ampLp (configuration w)‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), ampLp_inner (config_valid w) (config_valid w),
      config_pair, real_inner_self_eq_norm_sq]
    rfl
  rw [h, h, RCLike.re_to_complex, Complex.ofReal_re]

def shiftAmp (f : Amp) : Amp := -Complex.I • (rotateScalar f - realMate (rotateScalar f))

theorem shift_real (hf : Amplitude f) : RealSection (shiftAmp f) := by
  have hr := rotate_valid hf
  refine ⟨amplitude_smul _ (amplitude_sub hr (mate_valid hr)), ?_⟩
  apply EventuallyEq.of_eq
  rw [shiftAmp, mate_smul_apply, sub_eq_add_neg, mate_add_apply, ← neg_one_smul ℂ (realMate _),
    mate_smul_apply, mate_involutive, map_neg, map_neg, Complex.conj_I, map_one]
  funext k i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

def shift (f : Amp) : realFrameSpace := by
  classical
  exact if hf : Amplitude f then realFrameOfAmp _ (shift_real hf) else 0

theorem shift_rep (hf : Amplitude f) :
    frameRep (shift f) =ᵐ[volume] shiftAmp f := by
  rw [shift, dite_eq_left hf]
  exact realFrameOfAmp_rep _ _

theorem shift_inner (u : realFrameSpace) (hf : Amplitude f) :
    ⟪u, shift f⟫_ℝ = 2 * (pairAmp (configuration u) f).im := by
  have hv := (frameRep_real u).1
  have hr := rotate_valid hf
  have eq : pairAmp (frameRep u) (realMate (rotateScalar f)) =
      conj (pairAmp (frameRep u) (rotateScalar f)) := by
    rw [← mate_pair, realFrame_pair_congr (frameRep_real u).2 EventuallyEq.rfl]
  have er : pairAmp (configuration u) f = pairAmp (frameRep u) (rotateScalar f) := by
    rw [configuration, ← undo_pair (frameRep u) (rotateScalar f), undo_rotate]
  rw [er, realFrame_inner_rep, realFrame_pair_congr EventuallyEq.rfl (shift_rep hf),
    shiftAmp, pair_smul_right, sub_eq_add_neg, ← neg_one_smul ℂ (realMate _),
    pair_add_right hr (amplitude_smul _ (mate_valid hr)) hv, pair_smul_right, eq]
  simp
  ring

theorem shift_add (hf : Amplitude f) (hg : Amplitude g) : shift (f+g) = shift f + shift g := by
  apply ext_inner_left ℝ
  intro u
  rw [inner_add_right, shift_inner u hf, shift_inner u hg, shift_inner u (amplitude_add hf hg),
    pair_add_right hf hg (config_valid u), Complex.add_im, mul_add]

@[simp] theorem shift_zero : shift 0 = 0 := by
  apply ext_inner_left ℝ
  intro u
  rw [shift_inner u zero_amplitude]
  simp [pairAmp]

theorem shift_smul (t : ℝ) (hf : Amplitude f) :
    shift ((t : ℂ) • f) = t • shift f := by
  apply ext_inner_left ℝ
  intro u
  refine Eq.trans ?_ (real_inner_smul_right u (shift f) t).symm
  rw [shift_inner u hf, shift_inner u (amplitude_smul _ hf), pair_smul_right]
  simp [mul_left_comm]

theorem shift_config (u : realFrameSpace) : shift (configuration u) = 0 := by
  apply ext_inner_left ℝ
  intro v
  rw [shift_inner v (config_valid u), config_pair, Complex.ofReal_im, mul_zero, inner_zero_right]

theorem shift_bound (hf : Amplitude f) : ‖shift f‖ ≤ 2 * normAmp f := by
  rcases eq_or_ne (shift f) 0 with hz | hn
  · simp [hz, normAmp]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hn)
  rw [← sq, ← real_inner_self_eq_norm_sq, shift_inner _ hf]
  have h := (Complex.im_le_norm (pairAmp (configuration (shift f)) f)).trans
    (pair_bound (config_valid _) hf)
  have hn' : normAmp (configuration (shift f)) = ‖shift f‖ := by
    rw [← ampLp_norm (config_valid _)]
    have hh := config_isometry.dist_eq (shift f) 0
    rw [ampLp_congr (config_valid 0) zero_amplitude config_zero, ampLp_zero,
      dist_zero_right, dist_zero_right] at hh
    exact hh
  rw [hn'] at h
  linarith

end QG.Boson
