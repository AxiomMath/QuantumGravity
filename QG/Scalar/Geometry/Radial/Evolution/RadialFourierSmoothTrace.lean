import QG.Scalar.Geometry.Dirichlet.Fourier
import QG.Canonical.BlackHoles.FractionSymbol

/-! Joint smoothness of the scalar data on the positive-radius axis. -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Geometry

open ScalarModel ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.FractionSymbol
open QG.Canonical.BH.RegularFlow
open private fourierEvaluation_contDiffOn spatialWeight_memLp from QG.Scalar.Geometry.Dirichlet.Fourier
open private positionWeightedMoments velocityWeightedMoments from QG.Scalar.Geometry.Dirichlet.Fourier

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096

/-- Smooth weighted Fourier coordinates give smooth scalar velocity and
position gradient jointly with radius. No derivative of the selected
constraint graph is used in this reconstruction. -/
theorem radial_forcing_contDiffOn_of_coordinates {I : Set X} {e : X → Amp}
    (he : ∀ x ∈ I, SmoothEnergy (e x))
    (hCoord : ∀ m, ContDiffOn ℝ ∞ (fun x => coordinates m (e x)) I) :
    (∀ i : Axis, ContDiffOn ℝ ∞
      (fun p : X × ℝ => partialD (position (e p.1) sc) i (radialPoint p.2)) (I ×ˢ Ioi 0)) ∧
      ContDiffOn ℝ ∞ (fun p : X × ℝ => velocity (e p.1) sc (radialPoint p.2)) (I ×ˢ Ioi 0) := by
  let P (p : X × ℝ) := (p.1, radialPoint p.2)
  have hP : ContDiff ℝ ∞ P := contDiff_fst.prodMk (contDiff_snd.smul contDiff_const)
  have hMap : MapsTo P (I ×ˢ Ioi 0) (I ×ˢ (univ : Set Space3)) := fun _ hp => ⟨hp.1,mem_univ _⟩
  constructor
  · intro i
    apply contDiffOn_infty.mpr
    intro n
    let m := n + 5
    let w := spatialWeight [i] (energyFourierWeight m positionFourierWeight)
    have hw : ∀ j ≤ n + 2, MemLp (moment j w) 2 volume := by
      intro j hj
      exact spatialWeight_memLp (fun l hl => positionWeightedMoments (by
        simp only [List.length_singleton] at hl
        dsimp [m]
        omega))
    have h := fourierEvaluation_contDiffOn (n := n) (fourierSlot 1 sc) hw
      ((hCoord m).of_le (by simp))
    apply (h.comp (hP.of_le (by simp)).contDiffOn hMap).congr
    intro p hp
    exact (positionDerivativeEvaluation_eq (a := [i]) (by simp [m])
      (he p.1 hp.1) sc (radialPoint p.2)).symm
  · apply contDiffOn_infty.mpr
    intro n
    let m := n + 4
    have h := fourierEvaluation_contDiffOn (n := n) (fourierSlot (-1) sc)
      (w := energyFourierWeight m velocityFourierWeight)
      (fun j hj => velocityWeightedMoments (by dsimp [m]; omega : j + 2 ≤ m))
      ((hCoord m).of_le (by simp))
    apply (h.comp (hP.of_le (by simp)).contDiffOn hMap).congr
    intro p hp
    exact (velocityEvaluation_eq (by dsimp [m]; omega) (he p.1 hp.1 m) sc (radialPoint p.2)).symm

end QG.Scalar.Geometry
