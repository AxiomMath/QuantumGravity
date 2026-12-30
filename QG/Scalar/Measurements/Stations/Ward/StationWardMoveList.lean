import QG.Scalar.Measurements.Stations.Ward.StationWardList
import QG.Scalar.Measurements.Stations.Ward.StationWardSkew
import QG.Scalar.Measurements.Stations.Ward.StationWardVirialCost
import QG.Scalar.Measurements.Stations.Rays.StationPolarPairing

/-! Express the two Ward costs as sums over the physical master modes. -/

noncomputable section

open Filter Metric MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Interval Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields
open private angularSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private stationWardVirialCost_slices stationWardVirialCost_radialIntegral
  from QG.Scalar.Measurements.Stations.Ward.StationWardVirialCost
open private polarCapRegular from QG.Scalar.Measurements.Stations.Rays.StationPolarPairing

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem stationWardMove_integralSum {ι : Type} [Fintype ι] {s l d : ℝ}
    (hl : s < l) (hd : 0 < d) {F : ι → ℝ × ℝ → ℝ}
    (hF : ∀ i, ContinuousOn (F i) (Icc s l ×ˢ Icc 0 d)) :
    (∫ t in s..l, ∫ r in (0:ℝ)..d, ∑ i, F i (t,r)) =
      ∑ i, ∫ t in s..l, ∫ r in (0:ℝ)..d, F i (t,r) := by
  have hSlice (i : ι) (t : ℝ) (ht : t ∈ Icc s l) :
      IntervalIntegrable (fun r => F i (t,r)) volume 0 d :=
    ((hF i).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hr => ⟨ht, hr⟩)).intervalIntegrable_of_Icc hd.le
  calc
    _ = ∫ t in s..l, ∑ i, ∫ r in (0:ℝ)..d, F i (t,r) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hl.le] at ht
      exact intervalIntegral.integral_finsetSum (fun i _ => hSlice i t ht)
    _ = _ := intervalIntegral.integral_finsetSum fun i _ =>
      (stationWardVirialCost_radialIntegral hd.le (hF i)).intervalIntegrable_of_Icc hl.le

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}

variable {u v : QuotientPoint → ℝ} {C : StationRankCone D B θ u v H} {G : Profile}

theorem StationCapField.wardMoveList (Y : StationCapField C G)
    (Z : ModeIndex → QuotientPoint → ℝ)
    (matchAt : ∀ q : QuotientPoint, 0 ≤ q.1 → q.1+q.2 ≤ b → 0 < q.2 →
      (∀ j : ModeIndex, j.type = .odd ∨ j.degree < 2 → Y.scalar j q = Z j q) ∧
      (∀ (m : StationPolarIndex) i, Y.polar m q i =
        Z (seedMasterHighPair m.1.property m.2 i) q))
    (S : Finset ModeIndex) (P : Finset StationPolarIndex)
    (ho : ∀ j ∈ S, j.type = .odd ∨ j.degree < 2)
    {s l d : ℝ} (hs : 0 < s) (hl : s < l) (hd : 0 < d) (hc : l+d ≤ b) :
    ∃ J : Finset ModeIndex,
      Y.wardTimeNormSq S P s l d = (∑ j ∈ J,
        ∫ t in s..l, ∫ r in (0:ℝ)..d, (Z j (t,r))^2 + (angularSliceDeriv (Z j) (t,r))^2) ∧
      Y.wardValueNormSq S P s l d = (∑ j ∈ J,
        ∫ t in s..l, ∫ r in (0:ℝ)..d, (Z j (t,r))^2) := by
  obtain ⟨J, hSplit⟩ := stationWardSlots S P ho
  let density (φ : ℝ → ℝ → ℝ) (F : QuotientPoint → ℝ) (q : QuotientPoint) :=
    φ (F q) (angularSliceDeriv F q)
  let integrate (F : QuotientPoint → ℝ) := ∫ t in s..l, ∫ r in (0:ℝ)..d, F (t,r)
  let rect := Icc s l ×ˢ Icc (0:ℝ) d
  have hInside : rect ⊆ seedMasterGraphTriangle 1 b := fun q hq =>
    stationWardSubset hc ⟨⟨hs.le.trans hq.1.1, hq.1.2⟩, hq.2⟩
  have hPolarRegular (m : StationPolarIndex) (i : Fin 2) (q : QuotientPoint) (hq : q ∈ rect) :
      ContDiffAt ℝ 1 (fun p => Y.polar m p i) q := by
    have hField := (Y.coupled m).1
    exact contDiffAt_pi.mp (polarCapRegular hField.axis
      (fun p ht hx hr => (hField.wave p ht hx hr).1) q (hInside hq)) i
  have hPolarContinuous (φ : ℝ → ℝ → ℝ) (hφ : Continuous (Function.uncurry φ))
      (m : StationPolarIndex) (i : Fin 2) :
      ContinuousOn (density φ (fun q => Y.polar m q i)) rect := by
    have hv : ContinuousOn (fun q => Y.polar m q i) rect := fun q hq =>
      (hPolarRegular m i q hq).continuousAt.continuousWithinAt
    exact hφ.comp_continuousOn (hv.prodMk (stationWardVirialCost_slices (hPolarRegular m i)).1)
  have hMatch (t : ℝ) (ht : t ∈ Ioo s l) (r : ℝ) (hr : r ∈ Ioo (0:ℝ) d) :=
    matchAt (t,r) (hs.le.trans ht.1.le) ((add_le_add ht.2.le hr.2.le).trans hc) hr.1
  have hTransfer (φ : ℝ → ℝ → ℝ) {F F' : QuotientPoint → ℝ}
      (eq : ∀ t ∈ Ioo s l, ∀ r ∈ Ioo (0:ℝ) d, F (t,r) = F' (t,r)) :
      integrate (density φ F) = integrate (density φ F') := by
    apply intervalIntegral.integral_congr_Ioo_of_le hl.le
    intro t ht
    apply intervalIntegral.integral_congr_Ioo_of_le hd.le
    intro r hr
    have hEq : EqOn (fun a => F (a,r)) (fun a => F' (a,r)) (Ioo s l) := fun a ha => eq a ha r hr
    have hDt := (hEq.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2)).deriv_eq
    change angularSliceDeriv F (t,r) = angularSliceDeriv F' (t,r) at hDt
    exact congrArg₂ φ (hEq ht) hDt
  have hSum (φ : ℝ → ℝ → ℝ) (hφ : Continuous (Function.uncurry φ)) :
      (∑ j ∈ S, integrate (density φ (Y.scalar j))) +
        (∑ m ∈ P, integrate (fun q => ∑ i, density φ (fun a => Y.polar m a i) q)) =
      ∑ j ∈ J, integrate (density φ (Z j)) := by
    rw [hSplit (fun j => integrate (density φ (Z j)))]
    congr 1
    · exact Finset.sum_congr rfl fun j hj =>
        hTransfer φ (fun t ht r hr => (hMatch t ht r hr).1 j (ho j hj))
    · apply Finset.sum_congr rfl
      intro m _
      calc
        _ = ∑ i, integrate (density φ (fun q => Y.polar m q i)) :=
          stationWardMove_integralSum hl hd (hPolarContinuous φ hφ m)
        _ = _ := Finset.sum_congr rfl fun i _ =>
          hTransfer φ (F := fun q => Y.polar m q i)
            (F' := Z (seedMasterHighPair m.1.property m.2 i))
            (fun t ht r hr => (hMatch t ht r hr).2 m i)
  refine ⟨J, ?_, ?_⟩
  · simpa only [wardTimeNormSq, stationWardTimeNormSq, Fintype.sum_unique, integrate, density] using
      hSum (fun z dz => z^2 + dz^2) ((continuous_fst.pow 2).add (continuous_snd.pow 2))
  · simpa only [wardValueNormSq, stationWardValueNormSq, Fintype.sum_unique, integrate, density] using
      hSum (fun z _ => z^2) (continuous_fst.pow 2)

end QG.Scalar.Measurements.Stations
