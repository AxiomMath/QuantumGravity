import QG.Canonical.BlackHoles.Recenter
import QG.Boson.AmpSpace

/-! Real linearity and regularity for finite covariance directions. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Geometry.DifferenceProof
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Canonical.BH.Calibration

theorem real_smul_amp (r : ℝ) (v : Amp) : r • v = (r : ℂ) • v := by
  funext k a
  simp [Complex.real_smul]

def amplitudes : Submodule ℂ Amp where
  carrier := {f | Amplitude f}
  zero_mem' := zero_amplitude
  add_mem' := amplitude_add
  smul_mem' := fun z _ h => amplitude_smul z h

theorem amplitudeSum {ι : Type*} (s : Finset ι) {u : ι → Amp}
    (hu : ∀ i ∈ s, Amplitude (u i)) : Amplitude (∑ i ∈ s, u i) :=
  amplitudes.sum_mem hu

theorem amplitudeReal (r : ℝ) {u : Amp} (hu : Amplitude u) : Amplitude (r • u) := by
  rw [real_smul_amp]
  exact amplitude_smul _ hu

theorem pairSumLeft {ι : Type*} (s : Finset ι) {u : ι → Amp} {v : Amp}
    (hu : ∀ i ∈ s, Amplitude (u i)) (hv : Amplitude v) :
    pairAmp (∑ i ∈ s, u i) v = ∑ i ∈ s, pairAmp (u i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pairAmp]
  | insert i s hi ih =>
    have hs (j) (hj : j ∈ s) := hu j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      pair_add_left (hu _ (Finset.mem_insert_self _ _)) (amplitudeSum _ hs) hv, ih hs]

theorem pairSumRight {ι : Type*} (s : Finset ι) {u : ι → Amp} {v : Amp}
    (hu : ∀ i ∈ s, Amplitude (u i)) (hv : Amplitude v) :
    pairAmp v (∑ i ∈ s, u i) = ∑ i ∈ s, pairAmp v (u i) := by
  rw [← pair_conj, pairSumLeft s hu hv, map_sum]
  simp only [pair_conj]

theorem pairRealLeft (r : ℝ) (u v : Amp) :
    pairAmp (r • u) v = (r : ℂ) * pairAmp u v := by
  rw [real_smul_amp, pair_smul_left, Complex.conj_ofReal]

theorem pairRealRight (r : ℝ) (u v : Amp) :
    pairAmp u (r • v) = (r : ℂ) * pairAmp u v := by
  rw [real_smul_amp, pair_smul_right]

private theorem pairSubLeft {u v f : Amp} (hu : Amplitude u) (hv : Amplitude v)
    (hf : Amplitude f) : pairAmp (u - v) f = pairAmp u f - pairAmp v f := by
  rw [sub_eq_add_neg u v, pair_add_left hu (amplitude_neg hv) hf, ← neg_one_smul ℂ v,
    pair_smul_left, map_neg, map_one, neg_mul, one_mul, ← sub_eq_add_neg]

private theorem pairSubRight {u v f : Amp} (hu : Amplitude u) (hv : Amplitude v)
    (hf : Amplitude f) : pairAmp f (u - v) = pairAmp f u - pairAmp f v := by
  rw [← pair_conj, pairSubLeft hu hv hf, map_sub, pair_conj, pair_conj]

theorem rePairSymm (u v : Amp) : (pairAmp u v).re = (pairAmp v u).re := by
  rw [← pair_conj u v, Complex.conj_re]

theorem pairSelfRe {f : Amp} (hf : Amplitude f) :
    (pairAmp f f).re = normAmp f ^ 2 := by
  rw [pair_norm_sq hf, ← Complex.ofReal_pow, Complex.ofReal_re]

theorem normSubSq {u v : Amp} (hu : Amplitude u) (hv : Amplitude v) :
    normAmp (u - v)^2 = normAmp u^2 - 2 * (pairAmp v u).re + (pairAmp v v).re := by
  rw [← pairSelfRe (amplitude_sub hu hv), pairSubLeft hu hv (amplitude_sub hu hv),
    pairSubRight hu hv hu, pairSubRight hu hv hv, Complex.sub_re, Complex.sub_re,
    Complex.sub_re, pairSelfRe hu, rePairSymm u v]
  ring

theorem signalAdd {u v f : Amp} (hu : Amplitude u) (hv : Amplitude v) (hf : Amplitude f) :
    signal (u + v) f = signal u f + signal v f := by
  rw [signal, pair_add_left hu hv hf, Complex.add_im, mul_add]
  rfl

theorem signalSub {u v f : Amp} (hu : Amplitude u) (hv : Amplitude v) (hf : Amplitude f) :
    signal (u - v) f = signal u f - signal v f := by
  rw [signal, pairSubLeft hu hv hf, Complex.sub_im, mul_sub]
  rfl

theorem signalReal (r : ℝ) (u f : Amp) : signal (r • u) f = r * signal u f := by
  simp only [signal, pairRealLeft, Complex.im_ofReal_mul]
  ring

theorem signalI (u f : Amp) : signal (Complex.I • u) f = -2 * (pairAmp u f).re := by
  simp only [signal, pair_smul_left, Complex.conj_I, neg_mul, Complex.neg_im, Complex.I_mul_im]
  ring

theorem signalSum {ι : Type*} (s : Finset ι) {u : ι → Amp} {f : Amp}
    (hu : ∀ i ∈ s, Amplitude (u i)) (hf : Amplitude f) :
    signal (∑ i ∈ s, u i) f = ∑ i ∈ s, signal (u i) f := by
  unfold signal
  rw [pairSumLeft s hu hf, Complex.im_sum, Finset.mul_sum]

private def weightedLinear (w : Space3 → ℝ) : Amp →ₗ[ℂ] Amp where
  toFun f := weightedAmp f w
  map_add' f g := by funext k i; simp [weightedAmp, Pi.smul_apply, Complex.real_smul]
  map_smul' z f := by
    funext k i
    simp [weightedAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul, mul_left_comm]

private def energyWeight (m : ℕ) : Amp →ₗ[ℂ] Amp :=
  (weightedLinear fun k => bracket k ^ m).comp (weightedLinear fun k => Real.sqrt (units.hbar * ‖k‖))

def regularDirections : Submodule ℂ Amp :=
  amplitudes ⊓ ⨅ m : ℕ, amplitudes.comap (energyWeight m)

theorem mem_regular {u : Amp} :
    u ∈ regularDirections ↔ Amplitude u ∧ SmoothEnergy (toEnergy units u) := by
  rw [regularDirections, Submodule.mem_inf, Submodule.mem_iInf]
  rfl

theorem regularReal (r : ℝ) {u : Amp} (hu : u ∈ regularDirections) :
    r • u ∈ regularDirections := by
  rw [real_smul_amp]
  exact regularDirections.smul_mem _ hu

theorem mapValid {S : Amp → Amp} (h : BoundedReal S) {f : Amp}
    (hf : Amplitude f) : Amplitude (S f) := (h.choose_spec f hf).1

theorem mapSub {S : Amp → Amp} (h : BoundedReal S) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) :
    S (f - g) =ᵐ[volume] S f - S g := by
  simpa only [neg_one_smul, neg_add_eq_sub] using (h.choose_spec g hg).2.2 f hf (-1)

theorem mapZero {S : Amp → Amp} (h : BoundedReal S) : S 0 =ᵐ[volume] 0 := by
  have hs := (h.choose_spec 0 zero_amplitude).2.2 0 zero_amplitude (1 : ℝ)
  simp only [one_smul, zero_add] at hs
  filter_upwards [hs] with k hk
  exact (add_left_cancel (show S 0 k + 0 = S 0 k + S 0 k by simpa using hk)).symm

theorem mapRealSum {S : Amp → Amp} (h : BoundedReal S) {ι : Type*}
    (s : Finset ι) (c : ι → ℝ) {u : ι → Amp} (hu : ∀ i ∈ s, Amplitude (u i)) :
    S (∑ i ∈ s, c i • u i) =ᵐ[volume] ∑ i ∈ s, c i • S (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using mapZero h
  | insert i s hi ih =>
    have hs (j) (hj : j ∈ s) := hu j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    have hmap := (h.choose_spec (u i) (hu _ (Finset.mem_insert_self _ _))).2.2
      (∑ j ∈ s, c j • u j) (amplitudeSum s (fun j hj => amplitudeReal (c j) (hs j hj))) (c i)
    filter_upwards [hmap, ih hs] with k hk hs'
    simpa only [Pi.add_apply, hs'] using hk

theorem normCongr {f g : Amp} (h : f =ᵐ[volume] g) : normAmp f = normAmp g := by
  simp only [normAmp, realFrame_pair_congr h h]

theorem inversePairIm (S : Tangent) {v f : Amp} (hv : Amplitude v) (hf : Amplitude f) :
    (pairAmp (S.inverse v) f).im = (pairAmp v (S.direct f)).im := by
  have h := S.symplectic _ _ (mapValid S.continuous.2 hv) hf
  rw [realFrame_pair_congr (S.onto v hv).1 EventuallyEq.rfl] at h
  exact h.symm

end QG.Scalar.Geometry.DifferenceProof
