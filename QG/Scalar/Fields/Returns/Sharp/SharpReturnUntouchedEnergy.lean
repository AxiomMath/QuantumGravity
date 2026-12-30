import QG.Boson.Ordinary
import QG.Boson.Diagonal
import QG.ScalarModel.Realization

/-! Additive shell observables are unchanged in law by a Weyl kick whose
label vanishes on their active momenta. -/

noncomputable section

open Filter Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {H : Hilbert}

def sharpAdditiveObservable (w : Space3 → ℝ) (hw : Measurable w) : ShellObservable ℝ where
  value _ k := ∑ j, w (k j)
  measurable _ := Finset.measurable_sum _ fun j _ => hw.comp (measurable_pi_apply j)
  perm _ τ k := Equiv.sum_comp τ (fun i => w (k i))

def sharpMomentumPhase (w : Space3 → ℝ) (t : ℝ) (g : Amp) : Amp :=
  fun k => wave t (w k) • g k

theorem sharpMomentumPhase_valid {w : Space3 → ℝ} (hw : Measurable w)
    (t : ℝ) {g : Amp} (hg : Amplitude g) : Amplitude (sharpMomentumPhase w t g) := by
  refine ⟨fun i => ?_, ?_⟩
  · have hm := (waveBB t).1.comp hw
    refine (hg.1 i).congr_norm (hm.aestronglyMeasurable.mul (hg.1 i).aestronglyMeasurable) ?_
    exact ae_of_all _ fun k => by
      change ‖g k i‖ = ‖wave t (w k) * g k i‖
      rw [norm_mul, waveNorm, one_mul]
  · filter_upwards [hg.2] with k hk
    exact screen_smul _ hk

private theorem sharpMomentumPhase_add (w : Space3 → ℝ) (t : ℝ) (f g : Amp) :
    sharpMomentumPhase w t (f+g) = sharpMomentumPhase w t f + sharpMomentumPhase w t g := by
  funext k
  exact smul_add _ _ _

private theorem sharpMomentumPhase_pair (w : Space3 → ℝ) (t : ℝ) (f g : Amp) :
    pairAmp (sharpMomentumPhase w t f) (sharpMomentumPhase w t g) = pairAmp f g := by
  apply integral_congr_ae
  apply ae_of_all
  intro k
  apply Finset.sum_congr rfl
  intro i _
  let z := wave t (w k)
  have hunit : conj z * z = 1 := by
    simpa only [show ‖z‖ = 1 from waveNorm t (w k),Complex.ofReal_one,one_pow] using Complex.conj_mul' z
  change conj (z*f k i) * (z*g k i) = _
  rw [map_mul,mul_mul_mul_comm,hunit,one_mul]

private theorem sharpMomentumPhase_wave (S : Sectors H) {w : Space3 → ℝ} (hw : Measurable w)
    (t : ℝ) {g : Amp} (hg : Amplitude g) :
    ((sharpAdditiveObservable w hw).spectral S).bounded (wave t) (S.expVec g) =
      S.expVec (sharpMomentumPhase w t g) := by
  apply S.ext
  intro n
  filter_upwards [(sharpAdditiveObservable w hw).spectral_bounded S (waveBB t) n (S.expVec g),
    S.exponential hg n, S.exponential (sharpMomentumPhase_valid hw t hg) n] with k h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  funext σ
  have hprod : wave t ((sharpAdditiveObservable w hw).value n k) = ∏ j, wave t (w (k j)) := by
    simp only [wave,sharpAdditiveObservable,Finset.mul_sum,Complex.ofReal_sum,Complex.exp_sum]
  simp only [exponentialSector,Pi.smul_apply,smul_eq_mul,sharpMomentumPhase,Finset.prod_mul_distrib,
    ← mul_div_assoc,hprod]

/-- The additive momentum phase transports an ordinary displacement by
the same one-particle phase on its label. -/
theorem sharpAdditiveObservable_phase_covariance (S : Sectors H) {w : Space3 → ℝ}
    (hw : Measurable w) (t : ℝ) {g : Amp} (hg : Amplitude g) (v : H.E) :
    ((sharpAdditiveObservable w hw).spectral S).bounded (wave t) (S.displacement g v) =
      S.displacement (sharpMomentumPhase w t g)
        (((sharpAdditiveObservable w hw).spectral S).bounded (wave t) v) := by
  let A := (sharpAdditiveObservable w hw).spectral S
  have he : A.bounded (wave t) * unitaryOp (S.displacement g) =
      unitaryOp (S.displacement (sharpMomentumPhase w t g)) * A.bounded (wave t) := by
    apply onTotal S.total
    rintro ⟨u,hu⟩
    change A.bounded (wave t) (S.displacement g (S.expVec u)) =
      S.displacement (sharpMomentumPhase w t g) (A.bounded (wave t) (S.expVec u))
    rw [S.ordinary hg hu,map_smul,sharpMomentumPhase_wave S hw t (amplitude_add hg hu),
      sharpMomentumPhase_wave S hw t hu,S.ordinary (sharpMomentumPhase_valid hw t hg) (sharpMomentumPhase_valid hw t hu),
      sharpMomentumPhase_add,shiftCoeff,shiftCoeff,sharpMomentumPhase_pair,sharpMomentumPhase_pair]

  exact DFunLike.congr_fun he v

/-- The characteristic operator of an additive shell observable commutes
with displacement on momenta where the observable has zero weight. -/
theorem sharpAdditiveObservable_displacement_wait (S : Sectors H) {w : Space3 → ℝ}
    (hw : Measurable w) (t : ℝ) {g : Amp} (hg : Amplitude g)
    (hZero : ∀ᵐ k ∂volume, w k ≠ 0 → g k = 0) (v : H.E) :
    ((sharpAdditiveObservable w hw).spectral S).bounded (wave t) (S.displacement g v) =
      S.displacement g (((sharpAdditiveObservable w hw).spectral S).bounded (wave t) v) := by
  have hPhase : sharpMomentumPhase w t g =ᵐ[volume] g := by
    filter_upwards [hZero] with k hk
    by_cases h : w k = 0
    · simp [sharpMomentumPhase,h,wave]
    · simp [sharpMomentumPhase,hk h]
  have hv := sharpAdditiveObservable_phase_covariance S hw t hg v
  rw [S.displacement_congr (sharpMomentumPhase_valid hw t hg) hg hPhase] at hv
  exact hv

/-- In particular the full outside-band energy law survives the kick,
rather than just its mean. -/
theorem sharpAdditiveObservable_displacement_law (S : Sectors H) {w : Space3 → ℝ}
    (hw : Measurable w) {g : Amp} (hg : Amplitude g)
    (hZero : ∀ᵐ k ∂volume, w k ≠ 0 → g k = 0) (v : H.E) :
    ((sharpAdditiveObservable w hw).spectral S).law (S.displacement g v) =
      ((sharpAdditiveObservable w hw).spectral S).law v := by
  let A := (sharpAdditiveObservable w hw).spectral S
  let := A.finite (S.displacement g v)
  let := A.finite v
  apply Measure.ext_of_charFun
  funext t
  simp only [← waveChar, ← boundedDiag _ (waveBB t)]
  rw [sharpAdditiveObservable_displacement_wait S hw t hg hZero v,LinearIsometryEquiv.inner_map_map]

/-- An almost-everywhere lower support on an untouched additive observable
is preserved through the ordinary Weyl kick. -/
theorem sharpAdditiveObservable_lower_support (S : Sectors H) {w : Space3 → ℝ}
    (hw : Measurable w) {g : Amp} (hg : Amplitude g)
    (hZero : ∀ᵐ k ∂volume, w k ≠ 0 → g k = 0) (v : H.E) {d : ℝ}
    (hv : ∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n v k σ ≠ 0 → d ≤ ∑ j, w (k j)) :
    ∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n (S.displacement g v) k σ ≠ 0 → d ≤ ∑ j, w (k j) := by
  let A := (sharpAdditiveObservable w hw).spectral S
  have hin : A.P (Iio d) v = 0 := by
    apply S.ext
    intro n
    have hzero : S.wave n 0 =ᵐ[volume] 0 := by simpa using S.wave_smul n (0:ℂ) v
    filter_upwards [(sharpAdditiveObservable w hw).spectral_event S (Iio d) measurableSet_Iio n v,
      hv n,hzero] with k hk hkv hz
    rw [hk,hz]
    by_cases h : (sharpAdditiveObservable w hw).value n k < d
    · rw [ite_eq_left (show _ ∈ Iio d from h)]
      funext σ
      by_contra hn
      exact h.not_ge (hkv σ hn)
    · exact ite_eq_right (show _ ∉ Iio d from h)
  have hout : A.P (Iio d) (S.displacement g v) = 0 := by
    apply (lawZero A measurableSet_Iio _).mp
    change ((sharpAdditiveObservable w hw).spectral S).law (S.displacement g v) (Iio d) = 0
    rw [sharpAdditiveObservable_displacement_law S hw hg hZero v]
    exact (lawZero A measurableSet_Iio v).mpr hin
  intro n
  have hzero : S.wave n 0 =ᵐ[volume] 0 := by simpa using S.wave_smul n (0:ℂ) v
  have hspec := (sharpAdditiveObservable w hw).spectral_event S (Iio d) measurableSet_Iio n
    (S.displacement g v)
  change S.wave n (A.P (Iio d) (S.displacement g v)) =ᵐ[volume] _ at hspec
  rw [hout] at hspec
  filter_upwards [hspec,hzero] with k hk hz σ hn
  by_contra! h
  exact hn ((congrFun (hz.symm.trans (hk.trans (ite_eq_left (show _ ∈ Iio d from h)))) σ).symm)

/-- Ordinary energy added by the kick is nonnegative. A lower bound on the
incident off-band energy therefore gives the same lower bound on the whole
displaced vector, uniformly over all its occupations. -/
theorem sharpReturn_displacement_preserves_lower_energy (S : Sectors H)
    {V : Set Space3} (hV : MeasurableSet V) {g : Amp} (hg : Amplitude g)
    (hgV : ∀ᵐ k ∂volume, k ∉ V → g k = 0) (v : H.E) {ω : Space3 → ℝ}
    (hω : Measurable ω) (hω₀ : ∀ k, 0 ≤ ω k) {d : ℝ}
    (hOutside : ∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n v k σ ≠ 0 → ∀ j, k j ∉ V)
    (hEnergy : ∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n v k σ ≠ 0 → d ≤ ∑ j, ω (k j)) :
    ∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n (S.displacement g v) k σ ≠ 0 → d ≤ ∑ j, ω (k j) := by
  let w := Vᶜ.indicator ω
  have hw : Measurable w := hω.indicator hV.compl
  have hZero : ∀ᵐ k ∂volume, w k ≠ 0 → g k = 0 := hgV.mono fun k hk hn =>
    hk (fun he => hn (Set.indicator_of_notMem (Set.notMem_compl_iff.mpr he) _))
  have hin : ∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n v k σ ≠ 0 → d ≤ ∑ j, w (k j) := by
    intro n
    filter_upwards [hOutside n,hEnergy n] with k ho he σ hn
    exact (he σ hn).trans_eq (Finset.sum_congr rfl fun j _ =>
      (Set.indicator_of_mem (Set.mem_compl (ho σ hn j)) ω).symm)
  intro n
  filter_upwards [sharpAdditiveObservable_lower_support S hw hg hZero v hin n]
    with k hk σ hn
  apply (hk σ hn).trans
  apply Finset.sum_le_sum
  intro j _
  change Vᶜ.indicator ω (k j) ≤ ω (k j)
  by_cases h : k j ∈ Vᶜ
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h]
    exact hω₀ _

end QG.Scalar.Fields
