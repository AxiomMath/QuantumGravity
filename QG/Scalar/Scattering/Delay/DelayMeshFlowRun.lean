import QG.Scalar.Scattering.Delay.DelayPulseAssembly
import Mathlib.Analysis.Calculus.MeanValue

/-! The one-parameter groups of the supported bounded generators on the
physical logarithmic pieces. -/

noncomputable section

open Filter NormedSpace ContinuousLinearMap
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Canonical.RadialDelay

variable {c : Constants} {x : Realized c} {M : UpperMesh}

open private Piece P correction correction_support correction_summable from QG.Scalar.Scattering.Delay.DelayMeshUnitary
open private delaySupported_exp delayExp_cancel from QG.Scalar.Scattering.Delay.DelayPulseAssembly

local instance : NormedAlgebra ℚ (Op x.H) := NormedAlgebra.restrictScalars ℚ ℂ (Op x.H)

private def meshExpPiece (X : Piece → Op x.H) (t : ℝ) (i : Piece) : Op x.H :=
  exp (t • X i)

private theorem meshExpPiece_unitary (X : Piece → Op x.H)
    (hX : ∀ i, X i ∈ skewAdjoint (Op x.H)) (t : ℝ) (i : Piece) :
    meshExpPiece X t i ∈ unitary (Op x.H) := by
  apply exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff, star_smul, star_trivial, skewAdjoint.mem_iff.mp (hX i), smul_neg]

private theorem meshExpPiece_support (d : Design c M) (X : Piece → Op x.H)
    (hP : ∀ i, P d i * X i = X i ∧ X i * P d i = X i) (t : ℝ) (i : Piece) :
    P d i * meshExpPiece X t i = meshExpPiece X t i * P d i ∧
      (1 - P d i) * meshExpPiece X t i = 1 - P d i :=
  delaySupported_exp _ _ ⟨by rw [mul_smul_comm, (hP i).1], by rw [smul_mul_assoc, (hP i).2]⟩

private theorem meshExpPiece_add (X : Piece → Op x.H) (s t : ℝ) (i : Piece) :
    meshExpPiece X (s + t) i = meshExpPiece X s i * meshExpPiece X t i := by
  rw [meshExpPiece, add_smul, exp_add_of_commute (((Commute.refl (X i)).smul_left s).smul_right t)]
  rfl

/-- The unitary at real parameter `t` of a family of skew generators
supported on the mutually orthogonal physical pieces. -/
def delayMeshRun (d : Design c M) (X : Piece → Op x.H)
    (hX : ∀ i, X i ∈ skewAdjoint (Op x.H))
    (hP : ∀ i, P d i * X i = X i ∧ X i * P d i = X i) (t : ℝ) : Unitary x.H x.H :=
  delayMeshUnitary d (meshExpPiece X t) (meshExpPiece X (-t))
    (meshExpPiece_unitary X hX t) (meshExpPiece_unitary X hX (-t))
    (meshExpPiece_support d X hP t) (meshExpPiece_support d X hP (-t))
    (fun i => by simpa only [meshExpPiece, neg_smul] using delayExp_cancel (t • X i))

theorem delayMeshRun_zero (d : Design c M) (X : Piece → Op x.H)
    (hX : ∀ i, X i ∈ skewAdjoint (Op x.H))
    (hP : ∀ i, P d i * X i = X i ∧ X i * P d i = X i) (u : x.H.E) :
    delayMeshRun d X hX hP 0 u = u := by
  change u + ∑' i, correction (meshExpPiece X 0) i u = u
  simp only [meshExpPiece, zero_smul, exp_zero, correction, sub_self, zero_apply, tsum_zero, add_zero]

theorem delayMeshRun_piece (d : Design c M) (X : Piece → Op x.H)
    (hX : ∀ i, X i ∈ skewAdjoint (Op x.H))
    (hP : ∀ i, P d i * X i = X i ∧ X i * P d i = X i)
    (t : ℝ) (i : Piece) (u : x.H.E) :
    P d i (delayMeshRun d X hX hP t u) = meshExpPiece X t i (P d i u) :=
  delayMeshIsometry_piece d (meshExpPiece X t) (meshExpPiece_unitary X hX t)
    (meshExpPiece_support d X hP t) i u

theorem delayMeshRun_group (d : Design c M) (X : Piece → Op x.H)
    (hX : ∀ i, X i ∈ skewAdjoint (Op x.H))
    (hP : ∀ i, P d i * X i = X i ∧ X i * P d i = X i) (s t : ℝ) (v : x.H.E) :
    delayMeshRun d X hX hP (s + t) v = delayMeshRun d X hX hP s (delayMeshRun d X hX hP t v) := by
  let w := delayMeshRun d X hX hP t v
  let U := meshExpPiece X
  let C r := correction (U r)
  have hc (r : ℝ) (i : Piece) (u : x.H.E) : C r i (P d i u) = C r i u :=
    DFunLike.congr_fun (correction_support d (U r) (meshExpPiece_support d X hP r) i).2 u
  have hs (r : ℝ) (u : x.H.E) : Summable (fun i => C r i u) :=
    correction_summable d (U r) (meshExpPiece_unitary X hX r) (meshExpPiece_support d X hP r) u
  have h (i : Piece) : C (s + t) i v = C t i v + C s i w := by
    rw [← hc (s + t), ← hc t, ← hc s, delayMeshRun_piece]
    change U (s + t) i (P d i v) - P d i v =
      (U t i (P d i v) - P d i v) + (U s i (U t i (P d i v)) - U t i (P d i v))
    dsimp only [U]
    rw [meshExpPiece_add, mul_apply_eq_comp]
    abel
  change v + ∑' i, C (s + t) i v = w + ∑' i, C s i w
  rw [tsum_congr h, (hs t v).tsum_add (hs s w), ← add_assoc]
  rfl

private theorem meshExpPiece_deriv (X : Piece → Op x.H) (i : Piece) (v : x.H.E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => meshExpPiece X s i v) (meshExpPiece X t i (X i v)) t := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (X i) t
  have he := ((ContinuousLinearMap.apply ℂ x.H.E v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h
  simpa [Function.comp_def, meshExpPiece, mul_apply_eq_comp] using he

theorem delayMeshRun_continuous (d : Design c M) (X : Piece → Op x.H)
    (hX : ∀ i, X i ∈ skewAdjoint (Op x.H))
    (hP : ∀ i, P d i * X i = X i ∧ X i * P d i = X i) (v : x.H.E) :
    Continuous fun t => delayMeshRun d X hX hP t v := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact delayMeshIsometry_tendsto d (meshExpPiece X) (meshExpPiece X t)
    (meshExpPiece_unitary X hX) (meshExpPiece_unitary X hX t)
    (meshExpPiece_support d X hP) (meshExpPiece_support d X hP t) v
    (fun i => (meshExpPiece_deriv X i v t).continuousAt)

end QG.Scalar.Scattering
