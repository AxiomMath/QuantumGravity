import QG.Scalar.Geometry.Flow.Composition
import QG.Scalar.Laboratory.Newton.Shear.NewtonShearEndpoints

/-! Positivity survives the uncut shear at the start and the end
of the signed Newton wait, even for large input norms. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Boson
open QG.Scalar.Geometry (norm_eq_zero_ae xNorm_eq_of_ae xNorm_zero xNorm_add_le x_smul xNorm_smul)
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_X x_sub)

set_option autoImplicit false

/-- A null sheared energy input would have null unsheared input
by sign reversal and the quadratic estimate at zero. -/
theorem newton_shear_positive (c : Constants) {y : Amp} (hy : X 2 y) (hp : 0 < normAmp y) :
    X 2 (newtonStrongCentre c y) ∧ 0 < normAmp (newtonStrongCentre c y) := by
  obtain ⟨K,_,bound⟩ := newton_strong_centre c
  let z := newtonStrongCentre c y
  have hz : X 2 z := (bound hy).1
  refine ⟨hz, lt_of_le_of_ne (Real.sqrt_nonneg _) ?_⟩
  intro hZero
  have hNull : xNorm 2 z = 0 :=
    (xNorm_eq_of_ae 2 (norm_eq_zero_ae (amplitude_norm_of_X hz).1 hZero.symm)).trans (xNorm_zero _)
  have hNeg {v : Amp} (hv : X 2 v) : X 2 (-v) ∧ xNorm 2 (-v) = xNorm 2 v := by
    simpa only [neg_one_smul,abs_neg,abs_one,one_mul] using
      And.intro (x_smul (-1:ℝ) hv) (xNorm_smul (-1:ℝ) hv)
  obtain ⟨hz',hn⟩ := hNeg hz
  obtain ⟨hw,_,hD⟩ := bound hz'
  have hSum := xNorm_add_le (x_sub hw hz') hz'
  rw [sub_add_cancel, newton_strong_centre_reverse c hy, (hNeg hy).2, hn, hNull] at hSum
  rw [newton_strong_centre_reverse c hy, hn, hNull] at hD
  linarith only [hp.trans_le (amplitude_norm_of_X hy).2,hSum,hD]

end QG.Scalar.Laboratory
