import QG.Scalar.Measurements.Stations.Ward.StationWardCutFlux
import QG.Scalar.Measurements.Stations.Ward.StationWardComponents
import QG.Scalar.Measurements.Stations.Ward.StationWardMoveTests
import QG.Scalar.Measurements.Stations.Rays.StationJoinedForm

/-! Finite Ward cut pairings in the ambient mode list. -/

noncomputable section

open Metric MeasureTheory Set Matrix QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped BigOperators ContDiff Interval

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}

open private stationWaveTime_zero from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative
open private stationCutList_skew from QG.Scalar.Measurements.Stations.Rays.StationJoinedForm

namespace StationRankBox
variable (R : StationRankBox D B) (hθ : θ ∈ closedBall p B.r)
    (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H)
    {T h : ℝ} (ht : 0 < T) (htb : T < b) (hh : h < b)
    {f g : ModeIndex → QuotientPoint → ℝ} (Y : StationWardAdvanced C h f)
    (J S : Finset ModeIndex) (P : Finset StationPolarIndex)
    (ho : ∀ j ∈ S, j.type = .odd ∨ j.degree < 2)
    (split : ∀ F : ModeIndex → ℝ, Function.support F ⊆ ↑J →
      ∑ j ∈ J, F j = (∑ j ∈ S, F j) +
        ∑ m ∈ P, ∑ i, F (seedMasterHighPair m.1.property m.2 i))
    (hf : ∀ j, ContDiff ℝ 1 (f j))
    (hs : ∀ j, ∀ q ∈ tsupport (f j),
      0 < q.1 ∧ q.1 < T ∧ 0 < q.2 ∧ q.1+q.2 < b)
    (hoff : ∀ j ∉ J, f j = 0)
include hθ ht htb hh ho split hf hs hoff

theorem forcedList (Z : StationWardAdvanced C h g)
    (hg : ∀ j, ContDiff ℝ 1 (g j))
    (hu : ∀ j, ∀ q ∈ tsupport (g j),
      0 < q.1 ∧ q.1 < T ∧ 0 < q.2 ∧ q.1+q.2 < b)
    (goff : ∀ j ∉ J, g j = 0) :
    (Y.cut S P).form (Z.cut S P) =
      ∑ j ∈ J, ∫ t in (0:ℝ)..T, ∫ r in (0:ℝ)..b,
        Y.component j (t,r) * g j (t,r) - Z.component j (t,r) * f j (t,r) := by
  let F (j : ModeIndex) := ∫ t in (0:ℝ)..T, ∫ r in (0:ℝ)..b,
    Y.component j (t,r) * g j (t,r) - Z.component j (t,r) * f j (t,r)
  have hSupport : Function.support F ⊆ ↑J := by
    apply Function.support_subset_iff'.mpr
    intro j hj
    simp [F, hoff j hj, goff j hj]
  have hFlux := R.advancedFlux hθ C ht htb hh Y S P ho Z.scalar Z.polar Z.momentum
    (fun _ _ => rfl) (fun j hj => ⟨(Z.ordinary j hj).1, (Z.ordinary j hj).2.1,
      Z.scalarCut j hj⟩)
    (fun m => ⟨(Z.coupled m).1, (Z.coupled m).2.1, R.advancedPolarCut hθ C Z m⟩)
    hf hg (fun j q hq => hq.elim (hs j q) (hu j q))
  change (Y.cut S P).form (Z.cut S P) = _ at hFlux
  change _ = ∑ j ∈ J, F j
  rw [hFlux, split F hSupport]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    simp only [F, Y.component_scalar j (ho j hj), Z.component_scalar j (ho j hj)]
  · apply Finset.sum_congr rfl
    intro m _
    simp only [F, Y.component_pair, Z.component_pair]

theorem masterList {W : Profile} (Z : StationCapField C W)
    (U : ModeIndex → QuotientPoint → ℝ)
    (hu : ∀ q : QuotientPoint, 0 ≤ q.1 → q.1+q.2 ≤ b → 0 < q.2 →
      (∀ j : ModeIndex, j.type = .odd ∨ j.degree < 2 → Z.scalar j q = U j q) ∧
      (∀ (m : StationPolarIndex) i, Z.polar m q i =
        U (seedMasterHighPair m.1.property m.2 i) q)) :
    (Z.cut S P).form (Y.cut S P) =
      ∑ j ∈ J, ∫ t in (0:ℝ)..T, ∫ r in (0:ℝ)..b, U j (t,r) * f j (t,r) := by
  let F (j : ModeIndex) := ∫ t in (0:ℝ)..T, ∫ r in (0:ℝ)..b,
    -(U j (t,r) * f j (t,r))
  have hSupport : Function.support F ⊆ ↑J := by
    apply Function.support_subset_iff'.mpr
    intro j hj
    simp [F, hoff j hj]
  have hReading (j : ModeIndex) (V : QuotientPoint → ℝ)
      (hV : ∀ q : QuotientPoint, 0 ≤ q.1 → q.1+q.2 ≤ b → 0 < q.2 → V q = U j q) :
      (∫ t in (0:ℝ)..T, ∫ r in (0:ℝ)..b, -(V (t,r) * f j (t,r))) = F j := by
    unfold F
    apply intervalIntegral.integral_congr
    intro t _
    apply intervalIntegral.integral_congr
    intro r _
    change -(V (t,r) * f j (t,r)) = -(U j (t,r) * f j (t,r))
    by_cases hq : (t,r) ∈ tsupport (f j)
    · obtain ⟨ht₀, _, hr₀, htr⟩ := hs j (t,r) hq
      rw [hV (t,r) ht₀.le htr.le hr₀]
    · simp only [image_eq_zero_of_notMem_tsupport hq, mul_zero]
  have hFlux := R.advancedFlux (g := fun _ => 0) hθ C ht htb hh Y S P ho
    Z.scalar Z.polar Z.polarMomentum (fun _ _ => rfl) (by
      intro j hj
      have hField := (Z.ordinary j hj).1
      refine ⟨?_, ?_, hField.equator C.P.radius_pos⟩
      · intro q hq htr hr
        refine ⟨?_, ?_⟩
        · exact hField.regular q hq htr hr
        · simpa only [stationWaveTime_zero, Pi.zero_apply] using hField.equation q hq htr hr 0 le_rfl
      · intro t ht'
        simpa only [stationWaveTime_zero] using hField.axis t ht' 0 le_rfl)
    (fun m => ⟨(Z.coupled m).1.wave, (Z.coupled m).1.axis, R.polarEquator hθ C Z m⟩)
    hf (fun _ => contDiff_const) (by simpa only [tsupport_zero, union_empty] using hs)
  change (Y.cut S P).form (Z.cut S P) = _ at hFlux
  have hPairing : (Y.cut S P).form (Z.cut S P) = ∑ j ∈ J, F j := by
    rw [hFlux, split F hSupport]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      simpa only [Pi.zero_apply, mul_zero, zero_sub] using
        hReading j (Z.scalar j) (fun q ht₀ htr hr => (hu q ht₀ htr hr).1 j (ho j hj))
    · apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro i _
      simpa only [Pi.zero_apply, mul_zero, zero_sub] using
        hReading (seedMasterHighPair m.1.property m.2 i) (fun q => Z.polar m q i)
          (fun q ht₀ htr hr => (hu q ht₀ htr hr).2 m i)
  rw [stationCutList_skew, hPairing]
  simp only [F, intervalIntegral.integral_neg, Finset.sum_neg_distrib, neg_neg]

end StationRankBox

end QG.Scalar.Measurements.Stations
