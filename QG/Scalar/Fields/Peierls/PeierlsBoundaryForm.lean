import QG.Scalar.Fields.Peierls.SourcePeierls
import QG.Scalar.Fields.Flight.Screen.TTMomentumCoordinates
import QG.Scalar.Geometry.Dirichlet.FreeTransverse
import QG.Scalar.Geometry.Flow.AmplitudeCore

/-! The full ADM boundary pairing on the reduced Einstein slice. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson QG.Geometry QG.Scalar.Geometry QG.Geometry.Hamiltonian

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

/-- Angular-frequency representatives of the free configuration and momentum. -/
def boundaryPositionSpectrum (u : Amp) : Amp :=
  fun k a => (u k a + realMate u k a) / (Real.sqrt 2 * ‖k‖ : ℝ)

def boundaryMomentumSpectrum (u : Amp) : Amp :=
  fun k a => -Complex.I * (u k a - realMate u k a) / (Real.sqrt 2 : ℝ)

/-- The flat longitudinal derivative in the same angular frequency convention. -/
def boundaryLongitudinalSpectrum (Y : Axis → Space3 → ℂ) (k : Space3) (i j : Axis) : ℂ :=
  Complex.I * ((k i : ℂ) * Y j k + (k j : ℂ) * Y i k -
    (2 / 3 : ℂ) * kr i j * ∑ l, (k l : ℂ) * Y l k)

/-- The full configuration spectrum has the additive trace slot. -/
def boundaryMetricSpectrum (c : Constants) (q : Amp) (u : Space3 → ℂ) : Amp :=
  fun k => Sum.elim (fun ij => (c.kappa : ℂ) * q k (tt ij.1 ij.2) + u k * kr ij.1 ij.2)
    (fun _ => q k sc)

/-- The full momentum spectrum has the longitudinal slot. -/
def boundaryADMMomentumSpectrum (c : Constants) (p : Amp) (Y : Axis → Space3 → ℂ) : Amp :=
  fun k => Sum.elim (fun ij => (c.kappa : ℂ)⁻¹ * p k (tt ij.1 ij.2) +
    boundaryLongitudinalSpectrum Y k ij.1 ij.2) (fun _ => p k sc)

private def fibrePair (f g : Fibre) : ℂ := ∑ a, conj (f a) * g a

/-- The full skew form in angular Fourier variables, with sign q₁p₂ − p₁q₂.
The crossed density is formed before integration, so the flat projections
can be used in homogeneous duality. -/
def spectralBoundaryForm (q p Q P : Amp) : ℝ :=
  (∫ k, fibrePair (q k) (P k) - fibrePair (p k) (Q k)).re

private theorem trace_longitudinalSpectrum (Y : Axis → Space3 → ℂ) (k : Space3) :
    (∑ i, boundaryLongitudinalSpectrum Y k i i) = 0 := by
  simp only [boundaryLongitudinalSpectrum, kr, ite_eq_left, Complex.ofReal_one, mul_one,
    ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Axis]
  ring

private theorem pair_longitudinalSpectrum {f : Fibre} {k : Space3} (hf : Screen k f)
    (Y : Axis → Space3 → ℂ) :
    (∑ i, ∑ j, conj (f (tt i j)) * boundaryLongitudinalSpectrum Y k i j) = 0 := by
  have hcol (j : Axis) : ∑ i, (k i : ℂ) * conj (f (tt i j)) = 0 := by
    simpa only [map_sum, map_mul, Complex.conj_ofReal, map_zero] using
      congrArg (starRingEnd ℂ) (hf.2.2 j)
  have hrow (i : Axis) : ∑ j, (k j : ℂ) * conj (f (tt i j)) = 0 := by
    simpa only [hf.1 i] using hcol i
  have htr : ∑ i, conj (f (tt i i)) = 0 := by
    rw [← map_sum, hf.2.1, map_zero]
  have hentry (i j : Axis) :
      conj (f (tt i j)) * boundaryLongitudinalSpectrum Y k i j =
      (Complex.I * Y j k) * ((k i : ℂ) * conj (f (tt i j))) +
        (Complex.I * Y i k) * ((k j : ℂ) * conj (f (tt i j))) -
        (Complex.I * (2 / 3 : ℂ) * ∑ l, (k l : ℂ) * Y l k) *
          (if i = j then conj (f (tt i j)) else 0) := by
    by_cases hij : i = j <;> simp only [boundaryLongitudinalSpectrum, kr, hij, ite_true,
      ite_false, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, sub_zero] <;> ring
  simp_rw [hentry, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => (Complex.I * Y j k) * ((k i : ℂ) * conj (f (tt i j))))]
  simp only [← Finset.mul_sum, hcol, hrow, mul_zero, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, htr, zero_add, sub_zero]

private theorem fibrePair_lifts (c : Constants) {q p : Amp} {k : Space3}
    (hq : Screen k (q k)) (hp : Screen k (p k)) (u : Space3 → ℂ) (Y : Axis → Space3 → ℂ) :
    fibrePair (boundaryMetricSpectrum c q u k) (boundaryADMMomentumSpectrum c p Y k) =
      fibrePair (q k) (p k) := by
  have hκ : (c.kappa : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (kappa_pos c).ne'
  have hfree (i j : Axis) :
      conj ((c.kappa : ℂ) * q k (tt i j)) * ((c.kappa : ℂ)⁻¹ * p k (tt i j)) =
        conj (q k (tt i j)) * p k (tt i j) := by
    rw [map_mul, Complex.conj_ofReal]
    field_simp
  have hpot (i j : Axis) : conj (u k * (kr i j : ℂ)) *
      ((c.kappa : ℂ)⁻¹ * p k (tt i j) + boundaryLongitudinalSpectrum Y k i j) =
        conj (u k) * (if i = j then (c.kappa : ℂ)⁻¹ * p k (tt i j) +
          boundaryLongitudinalSpectrum Y k i j else 0) := by
    by_cases hij : i = j <;> simp [kr, hij]
  simp only [fibrePair, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique,
    boundaryMetricSpectrum, boundaryADMMomentumSpectrum, tt, sc, Sum.elim_inl, Sum.elim_inr]
  congr 1
  change (∑ i, ∑ j,
    conj ((c.kappa : ℂ) * q k (tt i j) + u k * kr i j) *
      ((c.kappa : ℂ)⁻¹ * p k (tt i j) + boundaryLongitudinalSpectrum Y k i j)) =
    ∑ i, ∑ j, conj (q k (tt i j)) * p k (tt i j)
  have hentry (i j : Axis) :
      conj ((c.kappa : ℂ) * q k (tt i j) + u k * kr i j) *
          ((c.kappa : ℂ)⁻¹ * p k (tt i j) + boundaryLongitudinalSpectrum Y k i j) =
        conj (q k (tt i j)) * p k (tt i j) +
          (c.kappa : ℂ) * (conj (q k (tt i j)) * boundaryLongitudinalSpectrum Y k i j) +
          conj (u k) * (if i = j then (c.kappa : ℂ)⁻¹ * p k (tt i j) +
            boundaryLongitudinalSpectrum Y k i j else 0) := by
    rw [map_add, add_mul, mul_add (conj ((c.kappa : ℂ) * _)), hfree, hpot]
    simp only [map_mul, Complex.conj_ofReal, mul_assoc]
  simp_rw [hentry]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, hp.2.1, trace_longitudinalSpectrum, pair_longitudinalSpectrum hq,
    mul_zero, add_zero]

private theorem fibrePair_conj (f g : Fibre) : conj (fibrePair f g) = fibrePair g f := by
  simp only [fibrePair, map_sum, map_mul, Complex.conj_conj, mul_comm]

/-- Trace and longitudinal terms cancel in the full skew density at each
qualified Fourier point. The tensor factors κ and 1/κ cancel and the
scalar factors are both one. -/
theorem spectralBoundaryForm_lifts_density (c : Constants) {q p Q P : Amp}
    (hq : ∀ᵐ k ∂volume, Screen k (q k)) (hp : ∀ᵐ k ∂volume, Screen k (p k))
    (hQ : ∀ᵐ k ∂volume, Screen k (Q k)) (hP : ∀ᵐ k ∂volume, Screen k (P k))
    (u U : Space3 → ℂ) (Y Z : Axis → Space3 → ℂ) :
    (fun k => fibrePair (boundaryMetricSpectrum c q u k) (boundaryADMMomentumSpectrum c P Z k) -
      fibrePair (boundaryADMMomentumSpectrum c p Y k) (boundaryMetricSpectrum c Q U k)) =ᵐ[volume]
    fun k => fibrePair (q k) (P k) - fibrePair (p k) (Q k) := by
  filter_upwards [hq, hp, hQ, hP] with k hq hp hQ hP
  have h := congrArg (starRingEnd ℂ) (fibrePair_lifts c hQ hp U Y)
  simp only [fibrePair_conj] at h
  rw [fibrePair_lifts c hq hP u Z, h]

theorem spectralBoundaryForm_lifts (c : Constants) {q p Q P : Amp}
    (hq : ∀ᵐ k ∂volume, Screen k (q k)) (hp : ∀ᵐ k ∂volume, Screen k (p k))
    (hQ : ∀ᵐ k ∂volume, Screen k (Q k)) (hP : ∀ᵐ k ∂volume, Screen k (P k))
    (u U : Space3 → ℂ) (Y Z : Axis → Space3 → ℂ) :
    spectralBoundaryForm (boundaryMetricSpectrum c q u) (boundaryADMMomentumSpectrum c p Y)
      (boundaryMetricSpectrum c Q U) (boundaryADMMomentumSpectrum c P Z) =
        spectralBoundaryForm q p Q P := by
  unfold spectralBoundaryForm
  rw [integral_congr_ae (spectralBoundaryForm_lifts_density c hq hp hQ hP u U Y Z)]

private theorem positionSpectrum_screen {u : Amp} (hu : Amplitude u) :
    ∀ᵐ k ∂volume, Screen k (boundaryPositionSpectrum u k) := by
  filter_upwards [hu.2, (mate_valid hu).2] with k hk hm
  convert screen_smul (((Real.sqrt 2 * ‖k‖ : ℝ) : ℂ)⁻¹) (screen_add hk hm) using 1
  funext a
  simp only [boundaryPositionSpectrum, Pi.smul_apply, Pi.add_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

private theorem momentumSpectrum_screen {u : Amp} (hu : Amplitude u) :
    ∀ᵐ k ∂volume, Screen k (boundaryMomentumSpectrum u k) := by
  filter_upwards [hu.2, (mate_valid hu).2] with k hk hm
  convert screen_smul (-Complex.I / (Real.sqrt 2 : ℝ))
    (screen_add hk (screen_smul (-1 : ℂ) hm)) using 1
  funext a
  simp only [boundaryMomentumSpectrum, Pi.smul_apply, Pi.add_apply, smul_eq_mul, neg_mul,
    one_mul, sub_eq_add_neg, div_eq_mul_inv]
  ring

private theorem freeSpectralDensity_eq (c : Constants) (u v : Amp) {k : Space3} (hk : k ≠ 0) :
    fibrePair (boundaryPositionSpectrum u k) (boundaryMomentumSpectrum v k) -
        fibrePair (boundaryMomentumSpectrum u k) (boundaryPositionSpectrum v k) =
      (-Complex.I * (c.hbar : ℂ)) *
        (fibrePair (toAmp c u k) (toAmp c v k) -
          fibrePair (realMate (toAmp c u) k) (realMate (toAmp c v) k)) := by
  have hk₀ : (‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
  have hs₀ : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hroot : 0 < Real.sqrt (c.hbar * ‖k‖) :=
    Real.sqrt_pos.mpr (mul_pos c.quantum (norm_pos_iff.mpr hk))
  have hr₀ : (Real.sqrt (c.hbar * ‖k‖) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hroot.ne'
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hr : (Real.sqrt (c.hbar * ‖k‖) : ℂ) ^ 2 = (c.hbar : ℂ) * ‖k‖ := by
    exact_mod_cast Real.sq_sqrt (mul_nonneg c.quantum.le (norm_nonneg k))
  simp only [fibrePair, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hm (w : Amp) : realMate (toAmp c w) k a =
      (Real.sqrt (c.hbar * ‖k‖) : ℂ)⁻¹ * realMate w k a := by
    simp only [realMate, toAmp, weightedAmp, Pi.smul_apply, Complex.real_smul, norm_neg,
      map_mul, Complex.conj_ofReal, Complex.ofReal_inv, map_inv₀]
  rw [hm u, hm v]
  simp only [boundaryPositionSpectrum, boundaryMomentumSpectrum, map_div₀, map_add, map_sub,
    map_mul, Complex.conj_ofReal, Complex.ofReal_mul, Complex.conj_I, map_neg, neg_neg,
    toAmp, weightedAmp, Pi.smul_apply, Complex.real_smul, Complex.ofReal_inv, map_inv₀]
  field_simp
  ring_nf
  rw [hs, hr]
  ring

/-- The free spectral boundary form has the normalization +2 ħ Im. Validity of the physical
amplitudes gives absolute integrability of its crossed spectral density, even when the
spatial configuration is only in the homogeneous energy class. -/
theorem spectralBoundaryForm_free (c : Constants) {u v : Amp}
    (hu : Amplitude (toAmp c u)) (hv : Amplitude (toAmp c v)) :
    Integrable (fun k => fibrePair (boundaryPositionSpectrum u k) (boundaryMomentumSpectrum v k) -
      fibrePair (boundaryMomentumSpectrum u k) (boundaryPositionSpectrum v k)) ∧
    spectralBoundaryForm (boundaryPositionSpectrum u) (boundaryMomentumSpectrum u)
      (boundaryPositionSpectrum v) (boundaryMomentumSpectrum v) =
        2 * c.hbar * (pairAmp (toAmp c u) (toAmp c v)).im := by
  have h₁ : Integrable (fun k => fibrePair (toAmp c u k) (toAmp c v k)) :=
    amplitude_integrable hu hv
  have h₂ : Integrable (fun k => fibrePair (realMate (toAmp c u) k) (realMate (toAmp c v) k)) :=
    amplitude_integrable (mate_valid hu) (mate_valid hv)
  have hae : (fun k => fibrePair (boundaryPositionSpectrum u k) (boundaryMomentumSpectrum v k) -
      fibrePair (boundaryMomentumSpectrum u k) (boundaryPositionSpectrum v k)) =ᵐ[volume]
      (fun k => (-Complex.I * (c.hbar : ℂ)) *
        (fibrePair (toAmp c u k) (toAmp c v k) -
          fibrePair (realMate (toAmp c u) k) (realMate (toAmp c v) k))) :=
    (Measure.ae_ne (volume : Measure Space3) (0 : Space3)).mono
    (fun k hk => freeSpectralDensity_eq c u v hk)
  refine ⟨((h₁.sub h₂).const_mul _).congr hae.symm, ?_⟩
  unfold spectralBoundaryForm
  rw [integral_congr_ae hae, integral_const_mul, integral_sub h₁ h₂]
  change (-Complex.I * (c.hbar : ℂ) *
    (pairAmp (toAmp c u) (toAmp c v) - pairAmp (realMate (toAmp c u)) (realMate (toAmp c v)))).re = _
  rw [mate_pair]
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- The full ADM boundary pairing of two Fourier chart lifts is the
physical symplectic pairing, on the entire smooth amplitude core. -/
theorem spectralBoundaryForm_chart_lifts (c : Constants) {u v : Amp}
    (hu : AmpCore c u) (hv : AmpCore c v)
    (U V : Space3 → ℂ) (Y Z : Axis → Space3 → ℂ) :
    spectralBoundaryForm (boundaryMetricSpectrum c (boundaryPositionSpectrum u) U)
      (boundaryADMMomentumSpectrum c (boundaryMomentumSpectrum u) Y)
      (boundaryMetricSpectrum c (boundaryPositionSpectrum v) V)
      (boundaryADMMomentumSpectrum c (boundaryMomentumSpectrum v) Z) =
      sourceSymplectic c (ampLp (toAmp c u)) (ampLp (toAmp c v)) := by
  have hu₀ := X_zero_iff.mp (hu.1 0)
  have hv₀ := X_zero_iff.mp (hv.1 0)
  rw [spectralBoundaryForm_lifts c (positionSpectrum_screen hu₀) (momentumSpectrum_screen hu₀)
    (positionSpectrum_screen hv₀) (momentumSpectrum_screen hv₀),
    (spectralBoundaryForm_free c hu.2 hv.2).2, sourceSymplectic_apply, ampLp_inner hu.2 hv.2]

end QG.Scalar.Fields
