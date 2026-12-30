import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickCauchyPair

/-! Exact white readout of the scalar and Cotton potentials on each outgoing leg. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Boson.Labels
open QG.Boson.TensorTests (screenCoordinate screenCoordinate_screen)
open QG.Scalar.Evaporation.TerminalCompactLabels (cottonSymbol)
open QG.Scalar.Evaporation.TerminalCottonInverse
open QG.Scalar.Evaporation.TerminalContractedPotentials (preCottonSpectrum inverseWhiteFactor)
open scoped ComplexConjugate

namespace QG.Scalar.Laboratory

open private curl_add curl_smul curl_reflect kCoord tensorPart from
  QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalCottonInverse
open private inverseWhiteFactor_cancel from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalContractedPotentials
open private cottonSymbol_norm_le from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalCompactLabels

private def whiteFactor (h : ℝ) (k : Space3) (a : Component) : ℂ :=
  fieldScale h * ((if a = sc then momentumWeight k else positionWeight k : ℝ) : ℂ)

/-- The local Cotton symbol and exact white half-weights on a potential fibre. -/
def whiteWickCauchyReadout (h : ℝ) (k : Space3) : Fibre →ₗ[ℂ] Fibre where
  toFun v := Sum.elim
    (fun ij => whiteFactor h k (tt ij.1 ij.2) *
      cottonSymbol (kCoord k) (tensorPart v) ij.1 ij.2)
    (fun _ => whiteFactor h k sc * v sc)
  map_add' v w := by
    funext a
    rcases a with ⟨i, j⟩ | ⟨⟩
    · change whiteFactor h k (tt i j) * cottonSymbol (kCoord k) (tensorPart (v + w)) i j =
        whiteFactor h k (tt i j) * cottonSymbol (kCoord k) (tensorPart v) i j +
        whiteFactor h k (tt i j) * cottonSymbol (kCoord k) (tensorPart w) i j
      rw [show tensorPart (v + w) = fun a b => tensorPart v a b + tensorPart w a b from rfl]
      simp only [cottonSymbol, curl_add, add_mul, Finset.sum_add_distrib]
      ring
    · exact mul_add ..
  map_smul' c v := by
    funext a
    rcases a with ⟨i, j⟩ | ⟨⟩
    · change whiteFactor h k (tt i j) * cottonSymbol (kCoord k) (tensorPart (c • v)) i j =
        c * (whiteFactor h k (tt i j) * cottonSymbol (kCoord k) (tensorPart v) i j)
      rw [show tensorPart (c • v) = fun a b => c * tensorPart v a b from rfl]
      simp only [cottonSymbol, curl_smul, mul_assoc, ← Finset.mul_sum]
      ring
    · change _ = c * (whiteFactor h k sc * v sc)
      change whiteFactor h k sc * (c * v sc) = _
      ring

@[simp] theorem whiteWickCauchyReadout_sc (h : ℝ) (k : Space3) (v : Fibre) :
    whiteWickCauchyReadout h k v sc = fieldScale h * (momentumWeight k : ℂ) * v sc := by
  change whiteFactor h k sc * v sc = _
  simp [whiteFactor]

@[simp] theorem whiteWickCauchyReadout_tt (h : ℝ) (k : Space3) (v : Fibre) (i j : Axis) :
    whiteWickCauchyReadout h k v (tt i j) =
      fieldScale h * (positionWeight k : ℂ) *
        cottonSymbol (fun a => (k a : ℂ)) (fun a b => v (tt a b)) i j := rfl

private theorem weighted_screen (h : ℝ) {k : Space3} {v : Fibre} (hv : Screen k v) :
    Screen k (fun a => inverseWhiteFactor h a k * v a) := by
  simpa only [Screen, tt, sc, inverseWhiteFactor, reduceCtorEq, ite_false, Pi.smul_apply,
    smul_eq_mul] using screen_smul (slotWeight h false k : ℂ) hv

/-- Exact inverse identity at nonzero momentum on the physical screen. -/
theorem whiteWickCauchyReadout_preCotton {h : ℝ} (hh : 0 < h)
    {k : Space3} (hk : k ≠ 0) {A : Amp} (hA : Screen k (A k)) :
    whiteWickCauchyReadout h k (preCottonSpectrum h A k) = A k := by
  funext a
  rcases a with ⟨i, j⟩ | ⟨⟩
  · change whiteFactor h k (tt i j) *
      cottonSymbol (kCoord k)
        (tensorPart (inverseCotton k (fun a => inverseWhiteFactor h a k * A k a))) i j = _
    rw [cottonSymbol_inverseCotton hk (weighted_screen h hA), ← mul_assoc]
    exact (congrArg (· * A k (tt i j)) (inverseWhiteFactor_cancel hh hk (tt i j))).trans (one_mul _)
  · change whiteFactor h k sc * (inverseWhiteFactor h sc k * A k sc) = _
    rw [← mul_assoc]
    exact (congrArg (· * A k sc) (inverseWhiteFactor_cancel hh hk sc)).trans (one_mul _)

/-- Readout returns the screened Cartesian column that supplied its inverse. -/
theorem whiteWickCauchyReadout_inverseEntry {h : ℝ} (hh : 0 < h)
    {k : Space3} (hk : k ≠ 0) (j : Component) :
    whiteWickCauchyReadout h k (fun i => whiteWickCauchyInverseEntry h i j k) =
      screenCoordinate j k :=
  whiteWickCauchyReadout_preCotton hh hk (A := screenCoordinate j) (screenCoordinate_screen j k)

end QG.Scalar.Laboratory
