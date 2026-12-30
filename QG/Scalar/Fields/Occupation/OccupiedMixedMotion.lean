import QG.Scalar.Fields.Occupation.OccupiedMixedMotionRotation
import QG.Scalar.Scattering.Products.MarkComplexMotion

/-! Signed covariance of the bounded mixed Wick row and its whole adjoint. -/

noncomputable section

open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields.OccupiedSandwich

open ScalarModel Boson Recognition Scattering
open private mixedPlane mixedPlane_sign mixedPlane_mate mixedPlane_spatial
  from QG.Scalar.Fields.Occupation.OccupiedMixedMotionPlane
open private mixedPlane_rotation from QG.Scalar.Fields.Occupation.OccupiedMixedMotionRotation
open private act_expVec from QG.Scalar.Scattering.Products.MarkComplexMotion

private theorem pairAmp_motion (M : RadialMotion) {g w : Amp}
    (hg : Amplitude g) (hw : Amplitude w) :
    pairAmp (M.label g) (M.label w) = M.scalar (pairAmp g w) := by
  cases M with
  | sign => exact sign_pair g w
  | mate => exact mate_pair g w
  | spatial y => exact space_pair y g w
  | rotate A _ => exact transform_pair A hg hw

private theorem mixedPlane_motion (M : RadialMotion) (c : Constants) (cut : ShearCut) (j : ℕ)
    {g w : Amp} (hg : Amplitude g) (hw : Amplitude w) :
    Complex.I * mixedPlane c cut j (M.label g) (M.label w) =
      M.scalar (Complex.I * mixedPlane c cut j g w) := by
  cases M with
  | sign =>
      change Complex.I * mixedPlane c cut j (signAmp g) (signAmp w) = _
      rw [mixedPlane_sign]
      rfl
  | mate =>
      change Complex.I * mixedPlane c cut j (realMate g) (realMate w) = conj _
      rw [mixedPlane_mate, map_mul, Complex.conj_I, mul_neg, neg_mul]
  | spatial y =>
      change Complex.I * mixedPlane c cut j (spaceAmp y g) (spaceAmp y w) = _
      rw [mixedPlane_spatial]
      rfl
  | rotate A hA =>
      change Complex.I * mixedPlane c cut j (transformAmp A g) (transformAmp A w) = _
      rw [mixedPlane_rotation hA c cut j hg hw]
      rfl

private theorem mixedRaise_motion_coherent {c : Constants} (x : Realized c) (M : RadialMotion)
    (cut : ShearCut) (j N : ℕ) {g w : Amp} (hg : Amplitude g) (hw : Amplitude w) :
    let T := cubicMixedRaise x.F c cut j N
    Complex.I * ⟪M.act x (x.F.expVec g), T (M.act x (x.F.expVec w))⟫_ℂ =
      M.scalar (Complex.I * ⟪x.F.expVec g, T (x.F.expVec w)⟫_ℂ) := by
  dsimp only
  rw [act_expVec M hg, act_expVec M hw,
    cubicMixedRaise_coherent x.F c cut j N (M.label_valid hg) (M.label_valid hw),
    cubicMixedRaise_coherent x.F c cut j N hg hw]
  change Complex.I * ((3 * mixedPlane c cut j (M.label g) (M.label w)) *
    ∑ m ∈ Finset.range (N - 1), pairAmp (M.label g) (M.label w) ^ m / m.factorial) =
    M.scalar (Complex.I * ((3 * mixedPlane c cut j g w) *
      ∑ m ∈ Finset.range (N - 1), pairAmp g w ^ m / m.factorial))
  rw [pairAmp_motion M hg hw, show ∀ z t : ℂ, Complex.I * (3 * z * t) =
    3 * (Complex.I * z) * t by intros; ring, mixedPlane_motion M c cut j hg hw]
  simp only [map_mul, map_ofNat, map_sum, map_div₀, map_pow, map_natCast]
  ring

private theorem imaginary_conj (a : ℂ) : Complex.I * conj a = -conj (Complex.I * a) := by
  simp [map_mul, Complex.conj_I]

private theorem mixedRow_motion_coherent {c : Constants} (x : Realized c) (M : RadialMotion)
    (cut : ShearCut) (j N : ℕ) {g w : Amp} (hg : Amplitude g) (hw : Amplitude w) :
    let U : Op x.H := Complex.I • canonicalCubicMixedRow x.F c cut j N
    ⟪M.act x (x.F.expVec g), U (M.act x (x.F.expVec w))⟫_ℂ =
      M.scalar ⟪x.F.expVec g, U (x.F.expVec w)⟫_ℂ := by
  dsimp only
  simp only [smul_apply, inner_smul_right, canonicalCubicMixedRow,
    add_apply, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm (𝕜 := ℂ) (cubicMixedRaise x.F c cut j N _) _, mul_add, map_add]
  rw [mixedRaise_motion_coherent x M cut j N hg hw]
  congr 1
  rw [imaginary_conj, mixedRaise_motion_coherent x M cut j N hw hg, ← M.scalar_conj, ← map_neg,
    ← imaginary_conj]

private theorem commutes_of_coherent {c : Constants} (x : Realized c) (M : RadialMotion)
    (U : Op x.H) (hU : ∀ g w, Amplitude g → Amplitude w →
      ⟪M.act x (x.F.expVec g), U (M.act x (x.F.expVec w))⟫_ℂ =
        M.scalar ⟪x.F.expVec g, U (x.F.expVec w)⟫_ℂ) :
    Function.Commute U (M.act x) := by
  let e : ValidAmp → x.H.E := fun f => x.F.expVec f
  have ht : Total e :=
    (totalSpan _).mpr (coherent_range x.F.expVec ▸ x.F.total)
  have htest {z t : x.H.E}
      (h : ∀ f : ValidAmp, ⟪M.act x (e f), z⟫_ℂ = M.scalar ⟪e f, t⟫_ℂ) :
      z = M.act x t := by
    obtain ⟨z, rfl⟩ := M.act_surjective x z
    congr 1
    apply eqByTotal ht
    intro f
    apply M.scalar.injective
    rw [← M.inner_act, h f]
  have hAdj (g : ValidAmp) : U.adjoint (M.act x (e g)) = M.act x (U.adjoint (e g)) := by
    apply htest
    intro f
    simp only [ContinuousLinearMap.adjoint_inner_right]
    rw [← inner_conj_symm (𝕜 := ℂ) (U (M.act x (e f))) _,
      ← inner_conj_symm (𝕜 := ℂ) (U (e f)) _, M.scalar_conj]
    exact congrArg (starRingEnd ℂ) (hU g f g.property f.property)
  intro v
  apply htest
  intro f
  rw [← U.adjoint_inner_left, hAdj, M.inner_act, U.adjoint_inner_left]

/-- The imaginary multiple of the bounded mixed Wick row commutes with
scalar sign, antiunitary mate, all spatial translations and every rest rotation. -/
theorem canonicalCubicMixedRow_motion {c : Constants} (x : Realized c) (M : RadialMotion)
    (cut : ShearCut) (j N : ℕ) :
    Function.Commute (Complex.I • canonicalCubicMixedRow x.F c cut j N : Op x.H) (M.act x) :=
  commutes_of_coherent x M _ fun _ _ hg hw => mixedRow_motion_coherent x M cut j N hg hw

end QG.Scalar.Fields.OccupiedSandwich
