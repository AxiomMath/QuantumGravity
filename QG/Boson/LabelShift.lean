import QG.Boson.Basis
import QG.Boson.Labels

/-! The real shift and symplectic phase in amplitude variables. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Boson
open ScalarModel

variable {h : ℝ} {f g : Amp}

theorem amplitude_neg_label (h : ℝ) (z : Label) :
    amplitude h (-z) = -amplitude h z := by
  calc
    amplitude h (-z) = amplitude h ((-1 : ℝ) • z) := congrArg (amplitude h) (neg_one_smul ℝ z).symm
    _ = (-1 : ℝ) • amplitude h z := amplitude_smul_label h (-1) z
    _ = -amplitude h z := neg_one_smul ℝ _

theorem amplitude_sub_label (h : ℝ) (z w : Label) :
    amplitude h (z - w) = amplitude h z - amplitude h w := by
  rw [sub_eq_add_neg, amplitude_add_label, amplitude_neg_label, sub_eq_add_neg]

theorem ampLp_continuous (hh : 0 < h) : Continuous fun z => ampLp (amplitude h z) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply (ampLp_tendsto (amplitude_valid hh) (amplitude_valid hh z)).mpr
  have ht : Continuous fun y => normAmp (amplitude h (y - z)) :=
    (amplitude_continuous hh).comp (continuous_id.sub continuous_const)
  simpa only [sub_self, amplitude_zero_label, normAmp_zero, ← amplitude_sub_label] using ht.tendsto z

theorem shift_neg (hf : Amplitude f) : shift (-f) = -shift f := by
  refine Eq.trans ?_ (neg_one_smul ℝ (shift f))
  have e := shift_smul (-1) hf
  rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] at e
  exact e

theorem shift_sub (hf : Amplitude f) (hg : Amplitude g) : shift (f-g) = shift f - shift g := by
  rw [sub_eq_add_neg, shift_add hf (amplitude_neg hg), shift_neg hg, sub_eq_add_neg]

theorem shift_congr (hf : Amplitude f) (hg : Amplitude g) (he : f =ᵐ[volume] g) :
    shift f = shift g := by
  apply ext_inner_left ℝ
  intro u
  rw [shift_inner u hf, shift_inner u hg, realFrame_pair_congr EventuallyEq.rfl he]

theorem shift_tendsto {ι : Type} {l : Filter ι} {u : ι → Amp}
    (hu : ∀ i, Amplitude (u i)) (hf : Amplitude f)
    (hl : Tendsto (fun i => ampLp (u i)) l (𝓝 (ampLp f))) :
    Tendsto (fun i => shift (u i)) l (𝓝 (shift f)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have ht := ((ampLp_tendsto hu hf).mp hl).const_mul 2
  rw [mul_zero] at ht
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) ht
  rw [dist_eq_norm, ← shift_sub (hu i) hf]
  exact shift_bound (amplitude_sub (hu i) hf)

theorem shift_label_smul (hh : 0 < h) (t : ℝ) (z : Label) :
    shift (amplitude h (t • z)) = t • shift (amplitude h z) := by
  rw [amplitude_smul_label]
  have he : t • amplitude h z = (t : ℂ) • amplitude h z := by
    funext k a
    simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [he, shift_smul t (amplitude_valid hh z)]

theorem phase_label (hh : 0 < h) (z w : Label) :
    ordinaryPhase (amplitude h z) (amplitude h w) = phase h (sigma z w) := by
  rw [phase, amplitude_sigma hh, ordinaryPhase]
  congr 1
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hh.ne']

theorem white_congr (h : ℝ) (he : f =ᵐ[volume] g) : white h f =ᵐ[volume] white h g := by
  filter_upwards [he] with k hk
  funext i
  simp only [white, hk]

theorem white_add (h : ℝ) (f g : Amp) : white h (f + g) = white h f + white h g := by
  funext k i
  simp [white, mul_add]

theorem white_sub (h : ℝ) (f g : Amp) : white h (f - g) = white h f - white h g := by
  funext k i
  simp [white, mul_sub]

theorem white_shift (hh : 0 < h) (z : Label) :
    white h (shiftAmp (amplitude h z)) =ᵐ[volume] commutingShift z := by
  have hr (s : Slice) (k : Space3) (i : Component) :
      conj (fourierSlice s (-k) i) = fourierSlice s k i :=
    congrFun (congrFun (fourierSlice_mate s) k) i
  filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
  have hp : 0 < 2 * h * ‖k‖ := by positivity [norm_pos_iff.mpr hk]
  have hn : (Real.sqrt (2 * h * ‖k‖) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
  have hs : Real.sqrt (h * ‖k‖ / 2) = Real.sqrt (2 * h * ‖k‖) / 2 := by
    rw [show h * ‖k‖ / 2 = 2 * h * ‖k‖ / 2 ^ 2 by ring,
      Real.sqrt_div hp.le, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  funext i
  by_cases hi : i = sc <;>
    simp only [white, hs, shiftAmp, realMate, rotateScalar, signAmp, undoScalar, hi, ite_true,
      ite_false, amplitude, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, map_div₀, map_mul,
      map_neg, map_add, Complex.conj_I, Complex.conj_ofReal, hr, norm_neg, commutingShift,
      Complex.ofReal_div, Complex.ofReal_ofNat] <;>
    field_simp <;> ring_nf <;> simp [Complex.I_sq]

theorem white_shift_rep (hh : 0 < h) (z : Label) :
    white h (frameRep (shift (amplitude h z))) =ᵐ[volume] commutingShift z :=
  (white_congr h (shift_rep (amplitude_valid hh z))).trans (white_shift hh z)

theorem shift_zero_of_commuting (hh : 0 < h) {z : Label} (hz : commutingShift z = 0) :
    shift (amplitude h z) = 0 := by
  apply Subtype.ext
  apply frameRep_ext
  refine EventuallyEq.trans ?_ realFrame_rep_zero.symm
  have hw := white_shift_rep hh z
  rw [hz] at hw
  filter_upwards [hw, Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk hne
  have hp : (Real.sqrt (h * ‖k‖ / 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity [norm_pos_iff.mpr hne])).ne'
  funext i
  exact (mul_eq_zero.mp (congrFun hk i)).resolve_left hp

end QG.Boson
