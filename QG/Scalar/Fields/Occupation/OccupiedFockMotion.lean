import QG.Scalar.Fields.Occupation.OccupiedCubicAssembly
import QG.Scalar.Integration.Splitting.RegisteredSpeciesMotion
import QG.Scalar.Scattering.UpperClock.TrialRows.FittedCartesianSymmetryDilation
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingDilationOrbit

/-! Transport signed labelled creation through the physical Fock shell. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Fields.OccupiedSandwich

open ScalarModel Boson Removal Scattering QG.Spectral
open QG.Scalar.Integration.RegisteredSpeciesMotion (TransferMotion)
open QG.Scalar.Binding.PressureFillingDilationOrbit (translations_dilation)
open private hardFockCollision_commute commute_real_smul commute_finset_sum
  from QG.Scalar.Integration.Splitting.RegisteredSpeciesMotion
open private scaling_sign scaling_mate from QG.Scalar.Scattering.UpperClock.TrialRows.FittedCartesianSymmetryDilation
open private scaling_boost from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingDilation
open private adjoint_commute from QG.Scalar.Scattering.Radial.RadialMotionUpper

set_option autoImplicit false

private def dilationMotion (s : ℝ) (M : RadialMotion) : RadialMotion :=
  match M with
  | .spatial y => .spatial (s • y)
  | M => M

private theorem scaling_motion {c : Constants} (x : Realized c) {s : ℝ} (hs : 0 < s)
    (M : RadialMotion) (v : x.H.E) :
    x.F.scaling s (M.act x v) = (dilationMotion s M).act x (x.F.scaling s v) := by
  cases M with
  | sign => exact scaling_sign (x := x) hs v
  | mate => exact scaling_mate (x := x) hs v
  | rotate A _ => exact scaling_boost x hs A v
  | spatial y =>
      let U := x.F.scaling s
      apply U.symm.injective
      rw [U.symm_apply_apply]
      change freeTranslation x (0, y) v = U.symm (freeTranslation x (0, s • y) (U v))
      have h := translations_dilation x hs (0, y) (U v)
      change freeTranslation x (0, y) (U.symm (U v)) =
        U.symm (freeTranslation x (s • (0, y)) (U v)) at h
      simpa only [U.symm_apply_apply, Prod.smul_mk, smul_zero] using h

private theorem scaling_adjoint_motion {c : Constants} (x : Realized c) {s : ℝ} (hs : 0 < s)
    (M : RadialMotion) (v : x.H.E) :
    (unitaryOp (x.F.scaling s)).adjoint ((dilationMotion s M).act x v) =
      M.act x ((unitaryOp (x.F.scaling s)).adjoint v) := by
  let U := x.F.scaling s
  change (unitaryOp U).adjoint ((dilationMotion s M).act x v) =
    M.act x ((unitaryOp U).adjoint v)
  rw [show (unitaryOp U).adjoint = unitaryOp U.symm from U.adjoint_eq_symm]
  change U.symm ((dilationMotion s M).act x v) = M.act x (U.symm v)
  apply U.injective
  rw [U.apply_symm_apply, scaling_motion x hs M, U.apply_symm_apply]

private theorem anchoredCubicFockRow_motion {c : Constants} (x : Realized c) (M : RadialMotion)
    {n : ℕ} {K : Modes 3 → ℂ} (hK : MemLp K 2 (dm 3))
    {Λ : ℝ} (hΛ : 0 < Λ) (η : ℝ)
    (h : TransferMotion M c (Complex.I • anchoredCubicLabelled (n := n) hK hΛ η)) :
    Function.Commute (Complex.I • anchoredCubicFockRow x.F (n := n) hK hΛ η : Op x.H)
      (M.act x) := by
  let A := anchoredCubicLabelled (n := n) hK hΛ η
  have he : (Complex.I • anchoredCubicFockRow x.F (n := n) hK hΛ η : Op x.H) =
      cubicBoseCoefficient n • hardFockCollision x.F (Complex.I • A) := by
    rw [anchoredCubicFockRow, smul_comm,
      RCLike.real_smul_eq_coe_smul (K := ℂ)]
    simp only [A, hardFockCollision, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
    rfl
  rw [he]
  exact commute_real_smul M (hardFockCollision_commute x M _ h) _

private theorem anchoredCubicRaising_motion {c : Constants} (x : Realized c) (M : RadialMotion)
    (N : ℕ) {K : Modes 3 → ℂ} (hK : MemLp K 2 (dm 3)) {Λ : ℝ} (hΛ : 0 < Λ) (η : ℝ)
    (h : ∀ n, TransferMotion M c (Complex.I • anchoredCubicLabelled (n := n) hK hΛ η)) :
    Function.Commute (Complex.I • anchoredCubicRaising x.F N hK hΛ η : Op x.H) (M.act x) := by
  rw [anchoredCubicRaising, Finset.smul_sum]
  exact commute_finset_sum M _ _ fun n _ =>
    anchoredCubicFockRow_motion x M hK hΛ η (h n)

private theorem signed_adjoint_commute {c : Constants} {x : Realized c} (M : RadialMotion)
    {P : Op x.H} (h : Function.Commute (Complex.I • P : Op x.H) (M.act x)) :
    Function.Commute (Complex.I • P.adjoint : Op x.H) (M.act x) := by
  have ha := commute_real_smul M (adjoint_commute M h) (-1)
  have he : (Complex.I • P : Op x.H).adjoint = -(Complex.I • P.adjoint) := by
    rw [map_smulₛₗ, Complex.conj_I, neg_smul]
  simpa only [he, neg_one_smul, neg_neg] using ha

/-- Signed commutation of each labelled transfer passes through the normalized
Fock rows, the actual dilation, and the adjoint of the whole raising operator.
Spatial translations use their dilated addresses on the labelled transfers. -/
theorem CubicShellInput.row_motion {c : Constants} (x : Realized c) (N k : ℕ)
    (S : CubicShellInput) (D : CubicDefectBump) (mixed : Op x.H) (M : RadialMotion)
    (hMixed : Function.Commute (Complex.I • mixed : Op x.H) (M.act x))
    (hCreate : ∀ n (J : RadialMotion),
      TransferMotion J c (Complex.I • anchoredCubicLabelled (n := n)
        (S.kernel_memLp (anchorShellScale k) D) (Λ := anchorOccupationScale (anchorShellScale k))
        (Real.rpow_pos_of_pos (anchorShellScale_pos k) _) (anchorLegRadius (anchorShellScale k)))) :
    Function.Commute (Complex.I • S.row x.F N k D mixed : Op x.H) (M.act x) := by
  let s := anchorShellScale k
  let U := unitaryOp (x.F.scaling s)
  let A := S.raise x.F N k D
  let P := U.adjoint * A * U
  have hs : 0 < s := anchorShellScale_pos k
  have hA : Function.Commute (Complex.I • A : Op x.H) ((dilationMotion s M).act x) :=
    anchoredCubicRaising_motion x (dilationMotion s M) N _ _ _ fun n =>
      hCreate n (dilationMotion s M)
  have hP : Function.Commute (Complex.I • P : Op x.H) (M.act x) := by
    change Function.Commute (Complex.I • (U.adjoint * A * U) : Op x.H) (M.act x)
    rw [← smul_mul_assoc, ← mul_smul_comm]
    intro v
    change U.adjoint ((Complex.I • A : Op x.H) (x.F.scaling s (M.act x v))) =
      M.act x (U.adjoint ((Complex.I • A : Op x.H) (x.F.scaling s v)))
    rw [scaling_motion x hs M, hA, scaling_adjoint_motion x hs M]
  have hAdj := signed_adjoint_commute M hP
  intro v
  change (Complex.I • (mixed + P + P.adjoint) : Op x.H) (M.act x v) =
    M.act x ((Complex.I • (mixed + P + P.adjoint) : Op x.H) v)
  simp only [smul_add, add_apply, hMixed v, hP v, hAdj v, M.act_add]

end QG.Scalar.Fields.OccupiedSandwich
