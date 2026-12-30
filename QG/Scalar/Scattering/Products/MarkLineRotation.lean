import QG.Scalar.Scattering.Products.MarkLine
import QG.Scalar.Scattering.Radial.MarkMotion
import QG.Scalar.Scattering.DatedPackets.FittedCubicRotation

/-! The geometric rotation law on the original (unweighted) Wick
quadratic. First change variables in the primitive, then polarize
once. This identifies the vacuum derivative on a total family. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition QG.Scalar.Binding FittedEinsteinShearRotation
open private config_total from QG.Boson.Removal.Extension

variable {c : Constants} (A : Shear c) (R : Lorentz) (hR : R.L (1,0) = (1,0))

local notation "O" => rotationFrame R hR
local notation "U" => Subtype.val (vacancyLorentzRotation R hR)

include hR in
private theorem cutWhite_rotation (u : realFrameSpace) :
    white c.hbar (transformAmp R (frameRep u)) =
      transformAmp R (white c.hbar (frameRep u)) := by
  have he (g : Amp) : white c.hbar g =
      weightedAmp g (fun k => Real.sqrt (c.hbar * ‖k‖ / 2)) := by
    funext k i
    simp only [weightedAmp, white, Pi.smul_apply, Complex.real_smul]
  rw [he, he]
  exact rotation_weight R hR _ (fun k => by rw [(U).symm.norm_map]) _

private theorem cut_diagonal_rotation (u : realFrameSpace) :
    A.A (O u) (O u) (O u) = A.A u u u := by
  rw [← A.diagonal, ← A.diagonal, primitive_congr c A.cut
    (white_congr c.hbar (rotationFrame_rep R hR u))]
  let S (p : Space3 × Space3) := (U p.1, U p.2)
  let v := white c.hbar (frameRep u)
  have hS : MeasurePreserving S volume volume := (U).measurePreserving.prod (U).measurePreserving
  have hs : ∀ᵐ k ∂volume, Screen k (v k) :=
    (frameRep_real u).1.2.mono fun k hk =>
      screen_smul (Real.sqrt (c.hbar * ‖k‖ / 2) : ℝ) hk
  have hScreen : ∀ᵐ p : Space3 × Space3 ∂volume, ∀ i : Fin 3,
      Screen (planeTriple p i) (v (planeTriple p i)) :=
    ae_all_iff.mpr fun i => (plane_leg_quasiMeasurePreserving i).ae hs
  apply congrArg Complex.re
  have hInt := A.integrable _ (transform_valid R (frameRep_real u).1)
  rw [← plane_integral_comp hS hInt.aestronglyMeasurable, cutWhite_rotation (c := c) R hR]
  apply integral_congr_ae
  have hN : ∀ᵐ p : Space3 × Space3 ∂volume, ∀ i, planeTriple p i ≠ 0 :=
    ae_all_iff.mpr fun i : Fin 3 => (plane_leg_quasiMeasurePreserving i).ae
      (Measure.ae_ne (volume : Measure Space3) 0)
  filter_upwards [hN, hScreen] with p hn hp
  have hT : planeTriple (S p) = fun i => U (planeTriple p i) := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · change -U p.1 - U p.2 = U (-p.1 - p.2)
      rw [map_sub, map_neg]
  change (A.cut.weight (planeTriple (S p)) : ℂ) *
    cubicKernel c (transformAmp R v) (planeTriple (S p)) =
    (A.cut.weight (planeTriple p) : ℂ) * cubicKernel c v (planeTriple p)
  rw [hT, CubicRotation.cubicKernel_rest hR c hn hp]
  simp only [ShearCut.weight, (U).norm_map]

theorem cut_quadratic_rotation (d u : realFrameSpace) :
    A.A (O d) (O u) (O u) = A.A d u u := by
  have hAdd : O (d+u) = O d + O u := by
    apply ext_inner_left ℝ
    intro z
    obtain ⟨v,rfl⟩ := rotationFrame_onto R hR z
    simp only [inner_add_right, rotationFrame_inner]
  have hSub : O (d-u) = O d - O u := by
    apply ext_inner_left ℝ
    intro z
    obtain ⟨v,rfl⟩ := rotationFrame_onto R hR z
    simp only [inner_sub_right, rotationFrame_inner]
  have h₁ := cut_diagonal_rotation A R hR (d+u)
  have h₂ := cut_diagonal_rotation A R hR (d-u)
  simp only [hAdd] at h₁
  simp only [hSub] at h₂
  apply mul_left_cancel₀ (by norm_num : (6 : ℝ) ≠ 0)
  exact (A.even (O d) (O u)).symm.trans ((congrArg₂ (· - ·)
    (congrArg₂ (· + ·) h₁ h₂) (congrArg (2 * ·) (cut_diagonal_rotation A R hR d))).trans
      (A.even d u))

include hR in
theorem cutLine_rotation {x : Realized c} (S : Sectors x.H) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) {g : Amp} (hg : Amplitude g) :
    x.F.boost R (cutLine A S B g) = cutLine A S B (transformAmp R g) := by
  apply eqByTotal (config_total S)
  intro z
  obtain ⟨u, rfl⟩ := rotationFrame_onto R hR z
  have hU : x.F.boost R (S.expVec (configuration u)) = S.expVec (configuration (O u)) := by
    have h := x.F.helicity R _ (config_valid u)
    rw [hF] at h ⊢
    exact h.trans (S.expVec_congr (transform_valid R (config_valid u)) (config_valid (O u))
      (rotationFrame_configuration R hR u).symm)
  have hr := (cutLine_spec A S B (transform_valid R hg)).2 (O u)
  simp only [shift_rotation R hR hg, cut_quadratic_rotation A R hR,
    realFrame_pair_congr (rotationFrame_configuration R hR u)
      (EventuallyEq.rfl (f := transformAmp R g)), transform_pair R (config_valid u) hg] at hr
  refine Eq.trans ?_ hr.symm
  rw [← hU, (x.F.boost R).inner_map_map]
  exact (cutLine_spec A S B hg).2 u

end QG.Scalar.Scattering
