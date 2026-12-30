import QG.Scalar.Laboratory.Communication.Apertures.ApertureTransfer
import QG.Scalar.BlackHoles.Records.Memory.BlockEntropy
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-! The aperture failure operator reads the plane miss and the physical radius tail. -/

noncomputable section

open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Recognition Witness CoherentRadius

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {j d : ℕ}

def apertureFailure (Z : Aperture w j d) : Op x.H :=
  1 - unitaryOp x.J * Z.P * (unitaryOp x.J).adjoint +
    (Z.POVM.event () {z | Z.R ^ 2 < radiusSq z}).pull 1

private theorem aperture_plane_projection (Z : Aperture w j d) :
    IsStarProjection Z.P :=
  ⟨Z.finitePlane.2.1, Z.finitePlane.1⟩

private theorem aperture_cover_projection (Z : Aperture w j d) :
    IsStarProjection (unitaryOp x.J * Z.P * (unitaryOp x.J).adjoint) := by
  let U := unitaryOp x.J
  have hUnit : U.adjoint * U = 1 := by
    ext v
    change (unitaryOp x.J).adjoint (x.J v) = v
    rw [show (unitaryOp x.J).adjoint = unitaryOp x.J.symm from x.J.adjoint_eq_symm]
    exact x.J.symm_apply_apply v
  refine ⟨?_, ?_⟩
  · change (U * Z.P * U.adjoint) * (U * Z.P * U.adjoint) = U * Z.P * U.adjoint
    calc
      _ = U * (Z.P * ((U.adjoint * U) * Z.P)) * U.adjoint := by noncomm_ring
      _ = _ := by rw [hUnit, one_mul, Z.finitePlane.2.1]
  · change star (U * Z.P * star U) = U * Z.P * star U
    simp only [star_mul, star_star, Z.finitePlane.1.star_eq, mul_assoc]

theorem aperture_failure_ev (Z : Aperture w j d) (v : x.H.E) :
    ev (x.J v) (apertureFailure Z) =
      ((‖((1 : Op x.H) - Z.P) v‖ ^ 2 : ℝ) : ℂ) +
        ev (x.J v) ((Z.POVM.event () {z | Z.R ^ 2 < radiusSq z}).pull 1) := by
  have hAt : ((1 : Op x.H) - unitaryOp x.J * Z.P * (unitaryOp x.J).adjoint) (x.J v) =
      x.J (((1 : Op x.H) - Z.P) v) := by
    rw [show (unitaryOp x.J).adjoint = unitaryOp x.J.symm from x.J.adjoint_eq_symm]
    change x.J v - x.J (Z.P (x.J.symm (x.J v))) = x.J (v - Z.P v)
    rw [x.J.symm_apply_apply, map_sub]
  simp only [apertureFailure, ev, add_apply, inner_add_right]
  rw [hAt, x.J.inner_map_map]
  exact congrArg (fun a => a + ⟪x.J v, (Z.POVM.event ()
    {z | Z.R ^ 2 < radiusSq z}).pull 1 (x.J v)⟫_ℂ)
    (Records.projectionEv (aperture_plane_projection Z).one_sub v)

private theorem aperture_tail_nonneg (Z : Aperture w j d) :
    0 ≤ (Z.POVM.event () {z | Z.R ^ 2 < radiusSq z}).pull 1 := by
  let M := Z.POVM.event () {z | Z.R ^ 2 < radiusSq z}
  obtain ⟨k⟩ := hasKraus M
  let T := stack k.V k.sum k.bound
  apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
  have hT : M.pull 1 = T.adjoint.comp T := by
    apply operatorDiag
    intro v
    change ⟪v, M.pull 1 v⟫_ℂ = ⟪v, T.adjoint (T v)⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right]
    apply (k.reading 1 v).unique
    have hs := lp.hasSum_inner (𝕜 := ℂ) (T v) (T v)
    change HasSum (fun i => ⟪k.V i v, k.V i v⟫_ℂ) ⟪T v, T v⟫_ℂ at hs
    simpa only [one_apply_eq_self] using hs
  change (M.pull 1).IsPositive
  rw [hT]
  exact ContinuousLinearMap.isPositive_adjoint_comp_self T

/-- The two failure terms admit a common bounded linear square root. -/
theorem aperture_failure_factor (Z : Aperture w j d) :
    ∃ (K : Hilbert) (V : x.H.E →L[ℂ] K.E), ‖V‖ ≤ 2 ∧
      ∀ v, ev v (apertureFailure Z) = ((‖V v‖ ^ 2 : ℝ) : ℂ) := by
  have hP := (aperture_cover_projection Z).one_sub
  have hA : 0 ≤ apertureFailure Z := add_nonneg hP.nonneg (aperture_tail_nonneg Z)
  let M := Z.POVM.event () {z | Z.R ^ 2 < radiusSq z}
  have hM : ‖M.pull 1‖ ≤ 1 :=
    (pullNorm M 1).trans ContinuousLinearMap.norm_id_le
  have hNorm : ‖apertureFailure Z‖ ≤ 2 := by
    calc
      _ ≤ ‖1 - unitaryOp x.J * Z.P * (unitaryOp x.J).adjoint‖ + ‖M.pull 1‖ :=
        norm_add_le _ _
      _ ≤ 1 + 1 := add_le_add (hP.norm_le _) hM
      _ = 2 := by norm_num
  let V := CFC.sqrt (apertureFailure Z)
  refine ⟨x.H, V, ?_, ?_⟩
  · change ‖CFC.sqrt (apertureFailure Z)‖ ≤ 2
    rw [CFC.norm_sqrt _ hA]
    exact (Real.sqrt_le_sqrt hNorm).trans (Real.sqrt_le_iff.mpr (by norm_num))
  · intro v
    have hVV : V (V v) = apertureFailure Z v :=
      DFunLike.congr_fun (CFC.sqrt_mul_sqrt_self _ hA) v
    have h := V.adjoint_inner_right v (V v)
    rw [(CFC.sqrt_nonneg (apertureFailure Z)).isSelfAdjoint.adjoint_eq, hVV] at h
    change ⟪v, (apertureFailure Z) v⟫_ℂ = _
    rw [h, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow]

/-- The spectral reading of the failure operator pays for literal aperture confidence. -/
theorem confidence_of_aperture_failure (Z : Aperture w j d) (ρ : State x.H) {ε : ℝ}
    (h : probability ρ (apertureFailure Z) ≤ ε ^ 2) :
    confidence Z ρ ε := by
  obtain ⟨κ, hκ, hLaw⟩ := recordLaw Z.POVM ρ
  refine ⟨κ (), ⟨hκ.isProbabilityMeasure (), hLaw ()⟩, ?_⟩
  rw [hLaw () _ (measurableSet_radiusTail Z.R)]
  let A := unitaryOp x.J * Z.P * (unitaryOp x.J).adjoint
  let M := Z.POVM.event () {z | Z.R ^ 2 < radiusSq z}
  have hRead : ρ.read (apertureFailure Z) = 1 - ρ.read A + ρ.read (M.pull 1) := by
    change readFunctional ρ (1 - A + M.pull 1) = _
    rw [map_add, map_sub]
    change ρ.read 1 - ρ.read A + ρ.read (M.pull 1) = _
    rw [readOne]
  change (ρ.read (apertureFailure Z)).re ≤ _ at h
  rw [hRead, Complex.add_re, Complex.sub_re, Complex.one_re] at h
  exact h

end QG.Scalar.Measurements.Laboratory
