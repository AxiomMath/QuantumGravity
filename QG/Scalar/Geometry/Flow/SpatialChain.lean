import QG.Scalar.Geometry.Flow.LinearizedAxis
import QG.Scalar.Geometry.Flow.SpatialPartitions
import QG.Scalar.Geometry.Flow.WordNorm
import QG.Scalar.Geometry.Flow.CommutatorBound

/-! Faà di Bruno for the translation orbit of the physical gradient.
Removing the partition with one block leaves exactly the commutator
terms, as an equality of physical amplitudes up to null sets. -/

noncomputable section
open MeasureTheory
namespace QG.Scalar.Geometry.Dirichlet
open ScalarModel Canonical Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

variable {n : ℕ} {c : Constants} {B : StationaryEnergy c}

def blockWords (a : Fin n → Axis) (y : Amp) (p : OrderedFinpartition n) (i : Fin p.length) : Amp :=
  spatialWord (a ∘ p.emb i) y

namespace PhaseGradient
variable (G : PhaseGradient B) {y : Amp}

/-- The full chain rule, including the term containing the top derivative. -/
theorem spatial_chain (hy : inBall G.radius y) (hs : SmoothEnergy y) (a : Fin n → Axis) :
    coordinates 2 (spatialWord a (G.grad y)) =
      ∑ p : OrderedFinpartition n, coordinates 2 (G.jet y (blockWords a y p)) := by
  let F := fun x : Space3 => coordinates 2 (DS.translate x y)
  let P := physicalRiesz ∘ G.load
  have he : (fun x : Space3 => coordinates 2 (DS.translate x (G.grad y))) = P ∘ F := by
    funext x
    change coordinates 2 (DS.translate x (G.grad y)) =
      physicalRiesz (G.load (coordinates 2 (DS.translate x y)))
    rw [← coordinates_loadAmplitude]
    apply SmallBranch.coordinates_congr (X_translate (G.grad_X _) _) (G.grad_X _)
    symm
    simpa only [neg_neg] using G.grad_translate hy (-x)
  have h0 : F 0 = coordinates 2 y := by
    have h : DS.translate (0 : Space3) y = y := by funext k; simp [DS.translate, cis]
    exact congrArg (coordinates 2) h
  have hp : AnalyticAt ℝ P (F 0) := by
    rw [h0]
    exact (physicalRiesz.analyticAt _).comp (G.analytic _ (G.coordinates_mem hy))
  have hc : ContDiffAt ℝ n F 0 := (contDiff_coordinates_translate hs 2 n).contDiffAt
  rw [← (G.grad_spatialWord hy hs a).2, he, iteratedFDeriv_comp hp.contDiffAt hc le_rfl, h0,
    FormalMultilinearSeries.taylorComp, sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [FormalMultilinearSeries.compAlongOrderedFinpartition_apply,
    OrderedFinpartition.applyOrderedFinpartition_apply, G.coordinates_jet hy]
  change iteratedFDeriv ℝ p.length P (coordinates 2 y)
    (fun i => iteratedFDeriv ℝ (p.partSize i) F 0 ((axis ∘ a) ∘ p.emb i)) = _
  apply congrArg (iteratedFDeriv ℝ p.length P (coordinates 2 y))
  exact funext fun i => (spatialWord_iteratedFDeriv (m := 2) hs (a ∘ p.emb i)).2

theorem wordRemainder_X (hy : inBall G.radius y) (hs : SmoothEnergy y) (a : Fin n → Axis) :
    X 2 (G.wordRemainder a y) :=
  x_sub (G.grad_spatialWord hy hs a).1 (G.linearization_X _ _)

/-- The one-block term cancels with the exact physical linearization. -/
theorem wordRemainder_sum (hy : inBall G.radius y) (hs : SmoothEnergy y)
    (hn : 0 < n) (a : Fin n → Axis) :
    G.wordRemainder a y =ᵐ[volume]
      ∑ p ∈ Finset.univ.erase (singleBlock hn), G.jet y (blockWords a y p) := by
  have h := coordinates_sum (Finset.univ.erase (singleBlock hn))
    (fun p => G.jet_X y (blockWords a y p))
  apply SmallBranch.ae_eq_of_coordinates_eq (G.wordRemainder_X hy hs a) h.1
  rw [wordRemainder, coordinates_sub (G.grad_spatialWord hy hs a).1 (G.linearization_X _ _),
    G.spatial_chain hy hs, h.2.1, sub_eq_iff_eq_add]
  have hsingle :
      coordinates 2 (G.jet y (blockWords a y (singleBlock hn))) =
        coordinates 2 (G.linearization y (spatialWord a y)) := by
    rw [G.coordinates_jet hy, G.coordinates_linearization hy]
    change iteratedFDeriv ℝ 1 (physicalRiesz ∘ G.load) (coordinates 2 y)
      (coordinates 2 ∘ blockWords a y (singleBlock hn)) = _
    rw [iteratedFDeriv_one_apply]
    rfl
  rw [← hsingle, Finset.sum_erase_add _ _ (Finset.mem_univ _)]

theorem wordRemainder_le_sum (hy : inBall G.radius y) (hs : SmoothEnergy y)
    (hn : 0 < n) (a : Fin n → Axis) :
    normAmp (G.wordRemainder a y) ≤
      ∑ p ∈ Finset.univ.erase (singleBlock hn), normAmp (G.jet y (blockWords a y p)) := by
  have h := coordinates_sum (m := 0) (Finset.univ.erase (singleBlock hn))
    (fun p => (lower_X (by decide) (G.jet_X y (blockWords a y p))).1)
  have he := G.wordRemainder_sum hy hs hn a
  have he' : normAmp (G.wordRemainder a y) =
      normAmp (∑ p ∈ Finset.univ.erase (singleBlock hn), G.jet y (blockWords a y p)) := by
    unfold normAmp
    rw [Boson.realFrame_pair_congr he he]
  rw [he']
  simpa only [xNorm_zero_eq_normAmp] using h.2.2

end PhaseGradient
end QG.Scalar.Geometry.Dirichlet
