import QG.Scalar.Scattering.Reserves.FittedFibreSum
import QG.Scalar.Scattering.UpperClock.Energy.FittedTaylorWickSymmetry
import QG.Scalar.Scattering.Radial.RadialMotionCore
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianKernelScale

/-! The odd momentum mate law yields a physical skew row after multiplying
the paired calibration row by the imaginary unit. -/

noncomputable section
open MeasureTheory Set QG.ScalarModel QG.Recognition QG.Canonical
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering.ParticleCalibration

open FittedCartesianSymmetry FittedOrderedSymmetry
open private physical_adjoint from QG.Scalar.Scattering.UpperClock.Energy.FittedTaylorWickSymmetry
open private Physical.sub from QG.Scalar.Scattering.UpperClock.Calibration.FittedOrderedSymmetry
open private physicalRotationLorentz_of_rest from QG.Scalar.Scattering.Reserves.FittedFibreSum
open private trialReverseSpinKernel_measurable trialReverseSpinKernel_bound trialReverseSpinKernel_support
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPairedFock

/-- The conjugate reflection reverses the sign of the kernel on the
physical spatial momentum-conservation locus. -/
def OddMateLaw {o i : ℕ} (c : Constants)
    (K : Spins o → Spins i → Shell o × Shell i → ℂ) : Prop :=
  ∀ k l, (freeTotal c.hbar k).2 = (freeTotal c.hbar l).2 →
    ∀ a b, K a b (-k,-l) = -conj (K a b (k,l))

theorem trialPairedWindowedFockRow_skew_physical {c : Constants} (x : Realized c)
    {V : Set Space3} (hV : MeasurableSet V)
    (hInv : ∀ (Q : Space3 ≃ₗᵢ[ℝ] Space3) k, Q k ∈ V ↔ k ∈ V)
    {m n : ℕ} {R C : ℝ}
    {K : Spins (m+2) → Spins (n+2) → Shell (m+2) × Shell (n+2) → ℂ}
    (hR : 0 ≤ R) (hmK : ∀ a b, Measurable (K a b)) (hC : ∀ a b z, ‖K a b z‖ ≤ C)
    (hK : ∀ a b {z}, K a b z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))
    {r L : ℝ} (hr : 1 ≤ r) (hL : 0 ≤ L) (f : ℝ → ℝ) (hf : ∀ y, |f y| ≤ 1)
    (hRot : RotationLaw c K) (hSign : ScalarSignLaw c K) (hMate : OddMateLaw c K) :
    Physical x (Complex.I • trialPairedWindowedFockRow x hV hR hmK hC hK hr hL f) := by
  let J (a : Spins (m+2)) (b : Spins (n+2)) (z : Shell (m+2) × Shell (n+2)) :=
    Complex.I * K a b z
  have hmJ (a b) : Measurable (J a b) := measurable_const.mul (hmK a b)
  have hCJ (a b z) : ‖J a b z‖ ≤ C := by
    simpa only [J, norm_mul, Complex.norm_I, one_mul] using hC a b z
  have hJ (a b) {z} (hz : J a b z ≠ 0) : (∀ i, ‖z.1 i‖ ≤ R) ∧ ∀ i, ‖z.2 i‖ ≤ R :=
    hK a b (fun he => hz (by simp [J, he]))
  have hRotJ : RotationLaw c J := by
    intro g k l hkl a e
    simpa only [J, Finset.mul_sum, mul_assoc, mul_left_comm] using
      congrArg (Complex.I * ·) (hRot g k l hkl a e)
  have hSignJ : ScalarSignLaw c J := by
    intro k l hkl a b
    simpa only [J, mul_assoc, mul_left_comm] using congrArg (Complex.I * ·) (hSign k l hkl a b)
  have hMateJ : MomentumMateLaw c J := by
    intro k l hkl a b
    simp only [J, hMate k l hkl a b, map_mul, Complex.conj_I, mul_neg, neg_mul]
  let T := trialWindowedCartesianFockSeries x hV hR hmK hC hK hr hL f 0
  have hIT : Physical x (Complex.I • T) := by
    have hP := trialWindowedCartesianFockSeries_physical x hV hInv hR hmJ hCJ hJ hr hL f hf
      hRotJ hSignJ hMateJ
    rw [trialWindowedCartesianFockSeries_smul x hV hR hmK hmJ hC hCJ hK hJ hr hL f
      Complex.I (fun _ _ _ => rfl)] at hP
    exact hP
  have hAdj := trialWindowedCartesianFockSeries_adjoint x hV hR hmK hC hK hr hL f hf
    (trialReverseSpinKernel_measurable hmK) (trialReverseSpinKernel_bound hC)
    (trialReverseSpinKernel_support hK)
  rw [trialPairedWindowedFockRow, ← hAdj]
  change Physical x (Complex.I • (T + T.adjoint))
  have hSkew : Complex.I • (T + T.adjoint) = Complex.I • T - (Complex.I • T).adjoint := by
    change Complex.I • (T + star T) = Complex.I • T - star (Complex.I • T)
    rw [smul_add, star_smul, show star Complex.I = -Complex.I from Complex.conj_I,
      neg_smul, sub_neg_eq_add]
  rw [hSkew]
  exact Physical.sub hIT (physical_adjoint hIT)

theorem motion_of_physical {c : Constants} {x : Realized c} {T : Op x.H}
    (h : Physical x T)
    (hs : ∀ B : Set Space3, MeasurableSet B → Commute T (x.F.charge.P (Prod.snd ⁻¹' B)))
    (S : RadialMotion) : Function.Commute T (S.act x) := by
  apply S.op_commute
  refine ⟨hs,?_,h.2.1,h.2.2⟩
  intro A hA
  rw [← physicalRotationLorentz_of_rest A hA]
  exact h.1 _

end QG.Scalar.Scattering.ParticleCalibration
