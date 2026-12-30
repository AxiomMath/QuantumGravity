import QG.Scalar.Geometry.Normalization.PriorGaussianCarrier
import QG.Witness.SpectralStock
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Exact ordinary spectral moments after undoing the certified load. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace QG.Scalar.Geometry.PriorGaussian

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Canonical.BH.Calibration

variable {p : Prior} {n : ℕ} {S : Tangent}

private theorem gaussian_smul (D : Difference p n S) {f : Amp} (hf : Amplitude f) (t : ℝ) :
    gaussian p n S (t • f) = t ^ 2 * gaussian p n S f := by
  have ht : Amplitude (t • f) := amplitude_smul (t : ℂ) hf
  have hnorm : normAmp (t • f) = |t| * normAmp f := by
    change normAmp ((t : ℂ) • f) = _
    rw [← ampLp_norm (amplitude_smul (t : ℂ) hf), ampLp_smul _ hf, norm_smul, Complex.norm_real, Real.norm_eq_abs, ampLp_norm hf]
  have hsignal (i : Fin D.size) : signal (D.dir i) (t • f) = t * signal (D.dir i) f := by
    change 2 * (pairAmp (D.dir i) ((t : ℂ) • f)).im = _
    rw [pair_smul_right]
    simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, signal]
    ring
  have h := D.square (t • f) ht
  simp_rw [hnorm, mul_pow, sq_abs, hsignal] at h
  have hsum : (∑ i, D.weight i * (t * signal (D.dir i) f) ^ 2) =
      t ^ 2 * ∑ i, D.weight i * signal (D.dir i) f ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum, ← D.square f hf] at h
  linarith

/-- The ordinary spectral law is the Gaussian with the specified variance
on the same physical label. The dilation is included in the Stone law. -/
theorem ordinary_law_of_prior_characteristic {c : Constants} {x : Realized c}
    (w : Field x) (D : Difference p n S) (ρ : State x.H)
    {L : ℝ} (hL : 0 < L)
    (hρ : ∀ f, Amplitude f → ρ.read (unitaryOp (x.F.D (dilate L f))) =
      Complex.exp (-(gaussian p n S f / 2 : ℝ) : ℂ))
    {f : Amp} (hf : Amplitude f) :
    QG.Witness.stateLaw ρ (w.freeΦ (dilate L f)) = gaussianReal 0 (gaussian p n S f).toNNReal := by
  let A := w.freeΦ (dilate L f)
  change QG.Witness.stateLaw ρ A = _
  have hstone := w.ordinary _ (dilate_valid hL hf)
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_gaussianReal, ← Recognition.waveChar, ← QG.Witness.readSpectral _ _ (Recognition.waveBB t)]
  have hD : A.bounded (Recognition.wave t) = unitaryOp (x.F.D (dilate L (t • f))) := by
    ext v
    have hlabel : dilate L (t • f) = t • dilate L f := by
      ext k i
      change (((L ^ (3 / 2 : ℝ)) : ℝ) : ℂ) * ((t : ℂ) * f (L • k) i) = _
      change _ = (t : ℂ) * ((((L ^ (3 / 2 : ℝ)) : ℝ) : ℂ) * f (L • k) i)
      ring
    rw [hlabel]
    exact (hstone.1 t v).symm
  have hscaled := hρ (t • f) (show Amplitude (t • f) from amplitude_smul (t : ℂ) hf)
  rw [hD, hscaled, gaussian_smul D hf,
    Real.coe_toNNReal _ (show 0 ≤ gaussian p n S f by unfold gaussian; positivity)]
  push_cast
  congr 1
  ring

variable {c : Constants} {x : Realized c} {P : ScalarModel.BH.Shape} {δ J : ℝ}
  {g : ScalarModel.BH.Geometry P δ} {w : Field x} {A : Canonical.BH.Continuation g J} {a : ℝ}

/-- Each prepared state gives exact ordinary Gaussian moments after undoing
the full load, using one recentering amplitude for all tested labels. -/
theorem prepared_ordinary_law (T : Control p w A a n)
    (D : Difference p n (A.tangent a p.date)) (M : Branch (A.y a) (A.a a)) (v : Amp)
    {R : ℝ} (hR : 0 < R) (hT : prepared T D M v R) :
    ∃ s, recentered D x R s ∧
      ∀ f, Amplitude f →
        Measure.sum (fun j => (w.freeΦ (dilate (length c R) f)).law
          ((loadOrder w R (A.y a) s (multiplier D M • v)).symm ((T.ρ R).vec j))) =
          gaussianReal 0 (gaussian p n (A.tangent a p.date) f).toNNReal := by
  obtain ⟨s,hs,h⟩ := hT
  let U := loadOrder w R (A.y a) s (multiplier D M • v)
  let ρ : State x.H :=
    ⟨fun j => U.symm ((T.ρ R).vec j), by simpa only [U.symm.norm_map] using (T.ρ R).trace_one⟩
  refine ⟨s,hs,fun f hf => ?_⟩
  apply ordinary_law_of_prior_characteristic w D ρ
    (show 0 < R * c.length from mul_pos hR (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum))) _ hf
  intro b hb
  refine (show ρ.read _ = (T.ρ R).read (pullOp U.symm (unitaryOp (x.F.D (dilate (length c R) b)))) from ?_).trans
    (h b hb)
  apply tsum_congr
  intro j
  change ⟪U.symm ((T.ρ R).vec j), _⟫_ℂ = ⟪(T.ρ R).vec j,U (_ : x.H.E)⟫_ℂ
  rw [← U.symm.inner_map_map ((T.ρ R).vec j), U.symm_apply_apply]
  rfl

end QG.Scalar.Geometry.PriorGaussian
