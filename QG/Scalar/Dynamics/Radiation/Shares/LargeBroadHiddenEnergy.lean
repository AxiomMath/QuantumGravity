import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadComovingBand
import QG.Scalar.Fields.Returns.Sharp.SharpReturnUntouchedEnergy

/-! The complementary displacement preserves the comoving energy bound
in the restricted momentum region. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral
open Scattering.RadialRegistration (base)
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private energy_bounded_wave from QG.Boson.JointFlight

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- A rapid approximation of the fully displaced input has restricted
comoving energy bounded by the centre of the restricted label plus the gap. -/
theorem BroadInputs.comoving_hidden {c : Constants} {L R D : ℕ → ℝ}
    {v : ℕ → completedHilbert.E} {y : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hy : BroadLabels c L y)
    (h : BroadInputs (base c) L R D v) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n in atTop, ∀ {U : Set Space3}, MeasurableSet U →
      let g := L n • U.indicator (toAmp c (y n))
      let a := (pairAmp g (weightAmp (fun k => c.hbar*‖k‖) g)).re
      ∃ z : completedHilbert.E,
        ‖completedSectors.displacement (L n • toAmp c (y n)) (v n)-z‖ ≤ L n^(-p)*D n ∧
        ‖z‖ ≤ D n ∧
        ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m z k ≠ 0 →
          (∑ i, if k i ∈ U then c.hbar*‖k i‖ else 0) ≤ a+(L n)^(19/10:ℝ) := by
  filter_upwards [h.comoving_band hL hy hp, hy.smooth] with n hBand hSmooth
  intro U hU g a
  obtain ⟨z, hClose, hNorm, hSupport⟩ := hBand hU
  let f := L n • Uᶜ.indicator (toAmp c (y n))
  have hf : Amplitude f := line_valid (amplitude_indicator hSmooth.2 hU.compl) (L n)
  have hg : Amplitude g := line_valid (amplitude_indicator hSmooth.2 hU) (L n)
  have hSum : f+g = L n • toAmp c (y n) := by
    funext k
    by_cases hk : k ∈ U <;> simp [f, g, hk]
  have hPair : pairAmp f g = 0 := by
    unfold pairAmp
    apply integral_eq_zero_of_ae
    exact ae_of_all _ fun k => by
      by_cases hk : k ∈ U <;> simp [f, g, hk]
  have hCompose :
      completedSectors.displacement f (completedSectors.displacement g (v n)) =
        completedSectors.displacement (L n • toAmp c (y n)) (v n) := by
    rw [completedSectors.displacement_mul hf hg, hSum]
    simp [ordinaryPhase, hPair]
  let e (k : Space3) := c.hbar * ‖k‖
  let w := U.indicator (fun k => -e k)
  let B := a + (L n)^(19/10:ℝ)
  let I := Icc (a-(L n)^(19/10:ℝ)) B
  have hI : MeasurableSet I := measurableSet_Icc
  have hw : Measurable w := ((measurable_const.mul measurable_norm).neg :
    Measurable (fun k : Space3 => -(c.hbar * ‖k‖))).indicator hU
  have hwEq (k : Space3) : w k = -(if k ∈ U then e k else 0) := by
    by_cases hk : k ∈ U <;> simp [w, hk]
  have hZero : ∀ᵐ k ∂volume, w k ≠ 0 → f k = 0 := by
    apply ae_of_all
    intro k hk
    have hMem : k ∈ U := by
      by_contra he
      exact hk (indicator_of_notMem he _)
    simp [f, hMem]
  have hIn : ∀ m, ∀ᵐ k ∂volume, ∀ σ, completedSectors.wave m z k σ ≠ 0 →
      -B ≤ ∑ i, w (k i) := by
    intro m
    have hWave := energy_bounded_wave (S := completedSectors) (h := c.hbar) (indBB hI) m z
    rw [boundedInd _ hI] at hWave
    change (completedSectors.fock c.hbar).energy.P I z = z at hSupport
    rw [hSupport] at hWave
    filter_upwards [hWave] with k hk σ hσ
    have hTotal : (freeTotal c.hbar k).1 ∈ I := by
      by_contra hOutside
      apply hσ
      have hZero := congrFun hk σ
      simpa [ind, hOutside] using hZero
    simp only [hwEq, Finset.sum_neg_distrib, neg_le_neg_iff]
    refine le_trans ?_ hTotal.2
    rw [freeTotal_time]
    exact Finset.sum_le_sum fun i _ => by
      dsimp only [e]
      split_ifs
      · exact le_rfl
      · exact mul_nonneg c.quantum.le (norm_nonneg _)
  have hOut := sharpAdditiveObservable_lower_support completedSectors hw hf hZero z hIn
  refine ⟨completedSectors.displacement f z, ?_, ?_, ?_⟩
  · rw [← hCompose, ← map_sub, LinearIsometryEquiv.norm_map]
    exact hClose
  · rwa [LinearIsometryEquiv.norm_map]
  · intro m
    filter_upwards [hOut m] with k hk hn
    by_contra! hOutside
    apply hn
    funext σ
    by_contra hσ
    have hLe : (∑ i, if k i ∈ U then e (k i) else 0) ≤ B := by
      simpa only [hwEq, Finset.sum_neg_distrib, neg_le_neg_iff] using hk σ hσ
    exact hOutside.not_ge hLe

end QG.Scalar.Dynamics.Radiation
