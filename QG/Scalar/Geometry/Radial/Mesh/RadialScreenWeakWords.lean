import QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalTTProjection
import QG.Scalar.Geometry.Radial.Mesh.RadialScreenPhysicalWord

/-! Ordered derivatives of the exact angular screen in physical L². -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Geometry QG.Scalar.Fields QG.Boson.Labels

open private angularFourierL2_schwartz from QG.Scalar.Fields.Peierls.WaitMomentumFourier
open private realInverseAngular from QG.Scalar.Geometry.Dirichlet.Plancherel
open private inverse_pair_entry from QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalTTProjection

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

/-- The angular inverse of multiplication by (ik_i) is the weak
derivative of the inverse field in spatial Lebesgue L². -/
theorem radial_inverseAngular_weakDerivative {f : Space3 → ℂ} (a : Axis)
    (hf : MemLp f 2 volume) (hd : MemLp (derivWeight a f) 2 volume) (g : Test) :
    ⟪scalarL2 g, realInverseAngular (hd.toLp (derivWeight a f))⟫_ℝ =
      -⟪scalarL2 (testD a g), realInverseAngular (hf.toLp f)⟫_ℝ := by
  change ⟪g.toLp 2 volume, realInverseAngular (hd.toLp (derivWeight a f))⟫_ℝ =
    -⟪(testD a g).toLp 2 volume, realInverseAngular (hf.toLp f)⟫_ℝ
  rw [inverse_pair_entry _ _ (angularFourierL2_schwartz g),
    inverse_pair_entry _ _ (angularFourierL2_schwartz (testD a g)),
    ← Complex.neg_re, ← integral_neg]
  congr 1
  apply integral_congr_ae
  refine .of_forall fun k => ?_
  change conj (transformSchwartz g k) * derivWeight a f k =
    -(conj (transformSchwartz (testD a g) k) * f k)
  rw [show transformSchwartz (testD a g) k =
    Complex.I * (k a : ℂ) * transformSchwartz g k from transformSchwartz_lineDeriv g k a]
  simp only [derivWeight, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- All ordered words through the prescribed order are weak spatial
derivatives of the physical inverse. Each physical L² norm is
bounded by the one weighted frequency Lebesgue L² norm. -/
theorem radial_screen_physical_weakWords {f : Space3 → ℂ} {m : ℕ}
    (hW : MemLp (fun k => (radialScreenWeight m k : ℂ) * f k) 2 volume) :
    ∃ h : ∀ l : List Axis, l.length ≤ m → MemLp (spatialWeight l f) 2 volume,
      (∀ l hl, ‖realInverseAngular ((h l hl).toLp (spatialWeight l f))‖ ≤
        lpNorm (fun k => (radialScreenWeight m k : ℂ) * f k) 2 volume) ∧
      ∀ i l (hl : (i :: l).length ≤ m) (g : Test),
        ⟪scalarL2 g, realInverseAngular ((h (i :: l) hl).toLp (spatialWeight (i :: l) f))⟫_ℝ =
        -⟪scalarL2 (testD i g), realInverseAngular ((h l (Nat.le_of_succ_le hl)).toLp (spatialWeight l f))⟫_ℝ := by
  have hp : ∀ l hl, ∃ h : MemLp (spatialWeight l f) 2 volume,
      ‖realInverseAngular (h.toLp (spatialWeight l f))‖ ≤
        lpNorm (fun k => (radialScreenWeight m k : ℂ) * f k) 2 volume :=
    radial_screen_physical_word_price hW
  choose h hPrice using hp
  exact ⟨h, hPrice, fun i l hl g => radial_inverseAngular_weakDerivative i
    (h l (Nat.le_of_succ_le hl)) (h (i :: l) hl) g⟩

end QG.Scalar.Geometry
