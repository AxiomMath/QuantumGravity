import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedDerivative

/-! The linear Stone label of a signed row from its physical energy
gradient. The free term fixes the sign and the normalization. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel Boson

set_option autoImplicit false

/-- The label for the first variation paired by twice the real
physical L² inner product. -/
def newtonSignedLabel (c : Constants) (g : Amp) : Amp :=
  Complex.I • toEnergy c g

/-- A label test and the corresponding energy test have equal slopes. -/
theorem newton_signed_label_pair (c : Constants) (g h : Amp) :
    -2 * (pairAmp (newtonSignedLabel c g) h).im =
      2 * (pairAmp g (toEnergy c h)).re := by
  have hp : pairAmp (toEnergy c g) h = pairAmp g (toEnergy c h) := by
    unfold pairAmp
    apply integral_congr_ae
    filter_upwards with k
    apply Finset.sum_congr rfl
    intro a _
    simp only [toEnergy, weightedAmp, Pi.smul_apply, Complex.real_smul, map_mul,
      Complex.conj_ofReal]
    ring
  rw [newtonSignedLabel, pair_smul_left, hp]
  simp [Complex.mul_im]

/-- No inversion at zero frequency is needed. -/
theorem newton_signed_label_free (c : Constants) (f : Amp) :
    newtonSignedLabel c (toEnergy c f) = QG.Scalar.Integration.ordinaryFreeEnergyLinearLabel c.hbar f := by
  unfold newtonSignedLabel QG.Scalar.Integration.ordinaryFreeEnergyLinearLabel
  congr 1
  funext k
  exact (smul_smul _ _ (f k)).trans (congrArg (· • f k)
    (Real.mul_self_sqrt (mul_nonneg c.quantum.le (norm_nonneg k))))

/-- The first variations in the signed comparison generate the
Hamiltonian equation of the total energy, including its free part. -/
theorem newton_signed_label_derivative (c : Constants) {L : ℝ} (hL : 0 < L)
    {f : ℝ → Amp} {u : ℝ} {I : Finset ℕ} {G : ℕ → Amp}
    (hf : ∀ s, Amplitude (f s)) (hw : ∀ s, Amplitude (weightAmp (labelWeight 1) (f s))) :
    let g := newtonSignedVelocity c (f u) L I (fun i => newtonSignedLabel c (G i))
    Amplitude g → Amplitude (weightAmp (labelWeight 1) g) →
    HasDerivAt (fun s => ampLp (weightAmp (labelWeight 1) (L • f s)))
      (ampLp (weightAmp (labelWeight 1) g)) u →
    let v := vectorField (toEnergy c (f u) + ∑ i ∈ I, G i)
    HasDerivAt (fun s => ampLp (toEnergy c (f s))) (ampLp v) u ∧ Amplitude v := by
  intro g hg hgW hd v
  have sum : ∑ i ∈ I, newtonSignedLabel c (G i) = newtonSignedLabel c (∑ i ∈ I, G i) := by
    funext k
    simp only [newtonSignedLabel, toEnergy, weightedAmp, Pi.smul_apply, Finset.sum_apply,
      Finset.smul_sum]
  have vel : vectorField (toEnergy c (f u)) -
      c.hbar⁻¹ • toEnergy c (∑ i ∈ I, newtonSignedLabel c (G i)) = v := by
    have transfer (x : Amp) : toEnergy c (newtonSignedLabel c x) =
        newtonSignedLabel c (toEnergy c x) := by
      funext k
      exact smul_comm (Real.sqrt (c.hbar * ‖k‖)) Complex.I (toEnergy c x k)
    rw [sum,transfer,newton_signed_label_free]
    funext k a
    have hh : (c.hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.quantum.ne'
    simp only [v, vectorField, QG.Scalar.Integration.ordinaryFreeEnergyLinearLabel, QG.Scalar.Integration.freeEnergyFrequency,
      weightAmp, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_mul]
    field_simp [hh]
    ring
  rw [← vel]
  exact newton_signed_derivative c hL hf hw hg hgW hd

end QG.Scalar.Laboratory
