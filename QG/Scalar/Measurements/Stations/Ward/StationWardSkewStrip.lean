import QG.Scalar.Measurements.Stations.Ward.StationWardStrip
import QG.Scalar.Measurements.Stations.Ward.StationWardSkewPoint
import QG.Scalar.Measurements.Stations.Ward.StationWardSkewCost
import QG.Scalar.Measurements.Stations.Ward.StationWardSkewTime
import QG.Scalar.Measurements.Stations.Rays.StationPolarCurrentRegular
import QG.Scalar.Measurements.Stations.Rays.StationPolarSwitch

/-! The compact-test pairing uses only the undifferentiated incident field. -/

noncomputable section

open MeasureTheory Set Matrix QG.Scalar.Laboratory
open scoped ContDiff Interval Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq radialSliceDeriv_eq
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private skewDot from QG.Scalar.Measurements.NullFaces.Flux.FaceEquatorialMasterGreen
open private stationWardVirialCost_slices from QG.Scalar.Measurements.Stations.Ward.StationWardVirialCost

set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {R s l a b d M : ℝ}

private theorem wardInitialPair {e f : ℝ → ℝ}
    (hR : 0 < R) (hb : b ∈ Ioc 0 R) (he : ContinuousOn e (Icc 0 R))
    (eq : ∀ r ∈ Ioo 0 R, e r = f r) (zero : ∀ r ∈ Ioo b R, e r = 0) :
    (∫ r in (0:ℝ)..R, f r) = ∫ r in (0:ℝ)..b, e r := by
  have split := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((he.mono (Icc_subset_Icc_right hb.2)).intervalIntegrable_of_Icc hb.1.le)
    ((he.mono (Icc_subset_Icc_left hb.1.le)).intervalIntegrable_of_Icc hb.2)
  have outer : (∫ r in b..R, e r) = 0 := by
    calc
      _ = ∫ _ in b..R, (0:ℝ) := intervalIntegral.integral_congr_Ioo_of_le hb.2 zero
      _ = 0 := by simp
  rw [outer,add_zero] at split
  exact (intervalIntegral.integral_congr_Ioo_of_le hR.le eq).symm.trans split.symm

/-- A single price for arbitrary finite systems, including the scalar case
with zero connection and the two-dimensional physical polar equation. -/
theorem StationWardStrip.skew (U : StationWardStrip s l a b d R) (C : ℝ) (hM : 1 ≤ M) :
    ∃ K > (0:ℝ), ∀ {ι : Type} [Fintype ι] {W : ℝ × ℝ → ℝ}
      {A V : ℝ × ℝ → Matrix ι ι ℝ} {T Y : ℝ × ℝ → ι → ℝ},
      StationWardWave R C W (fun i p => T p i) →
      StationWardWave R C W (fun i p => Y p i) →
      (∀ p ∈ seedMasterGraphTriangle 1 R, 0 < p.2 →
        ContDiffAt ℝ 1 A p ∧ ‖A p‖ ≤ M ∧ (A p)ᵀ = -A p ∧
        V p - (V p)ᵀ = (2 : ℝ) • fderiv ℝ A p (-1,1) ∧
        stationPolarOperator A V T p = 0 ∧ stationPolarOperator A V Y p = 0) →
      (∀ i, ∀ r ∈ Ioo a R, T (0,r) i = 0 ∧ angularSliceDeriv (fun p => T p i) (0,r) = 0) →
      let dt := fun (f : ℝ × ℝ → ι → ℝ) (p : ℝ × ℝ) => fderiv ℝ f p (1,0)
      (∫ r in (0:ℝ)..R, T (0,r) ⬝ᵥ facePolarMomentum (A (0,r)) (Y (0,r)) (dt Y (0,r)) -
        facePolarMomentum (A (0,r)) (T (0,r)) (dt T (0,r)) ⬝ᵥ Y (0,r))^2 ≤
        K * stationWardInitial W (fun i p => T p i) R *
          stationWardValueNormSq (fun i p => Y p i) s l b := by
  obtain ⟨_,hab,hbd,hdR,hlR,hb,_⟩ := U.geometry
  have hbR := hbd.le.trans hdR
  obtain ⟨B,hB,point⟩ := stationWardSkewPoint hM
  obtain ⟨K,hK,cost⟩ := stationWardSkewCost U.window hb hB
  let L := Real.exp ((2*C+1)*l)
  have hL : 0 < L := Real.exp_pos _
  refine ⟨K*L,mul_pos hK hL,?_⟩
  intro ι _ W A V T Y hT hY equation support dt
  let dx := fun (f : ℝ × ℝ → ι → ℝ) (p : ℝ × ℝ) => fderiv ℝ f p (0,1)
  let J := fun p => facePolarCurrent (A p) (T p) (dt T p) (dx T p) (Y p) (dt Y p) (dx Y p)
  let E := fun p => (J p).1
  let F := fun p => (J p).2
  let G := fun p => T p ⬝ᵥ Y p
  let S := seedMasterGraphTriangle 1 R
  let U₀ := Icc (0:ℝ) l ×ˢ Icc (0:ℝ) b
  let U₁ := Icc s l ×ˢ Icc (0:ℝ) b
  have sub : U₀ ⊆ S :=
    stationWardSubset ((add_le_add le_rfl hbd.le).trans U.cone)
  have times : U₁ ⊆ U₀ := prod_mono (Icc_subset_Icc_left U.start.le) Subset.rfl
  have start (r : ℝ) (hr : r ∈ Icc 0 R) : ((0:ℝ),r) ∈ S :=
    ⟨hr,le_rfl,mul_nonneg zero_le_one (sub_nonneg.mpr hr.2)⟩
  have hT₁ (p : ℝ × ℝ) (hp : p ∈ S) : ContDiffAt ℝ 1 T p :=
    contDiffAt_pi.mpr fun i => hT.regular i hp
  have hY₁ (p : ℝ × ℝ) (hp : p ∈ S) : ContDiffAt ℝ 1 Y p :=
    contDiffAt_pi.mpr fun i => hY.regular i hp
  have hG (p : ℝ × ℝ) (hp : p ∈ U₀) : ContDiffAt ℝ 1 G p :=
    ContDiffAt.sum fun i _ => (hT.regular i (sub hp)).mul (hY.regular i (sub hp))
  have axis (t : ℝ) (ht : t ∈ Icc 0 R) : ContDiffAt ℝ 1 T (t,0) ∧ T (t,0) = 0 ∧
      ContDiffAt ℝ 1 Y (t,0) ∧ Y (t,0) = 0 :=
    ⟨contDiffAt_pi.mpr fun i => (hT.axis i t ht).1,funext fun i => (hT.axis i t ht).2,
      contDiffAt_pi.mpr fun i => (hY.axis i t ht).1,funext fun i => (hY.axis i t ht).2⟩
  have reg (p : ℝ × ℝ) (hp : p ∈ S) (hx : 0 < p.2) : ContDiffAt ℝ 1 A p ∧ ‖A p‖ ≤ M ∧
      ContDiffAt ℝ 2 T p ∧ ContDiffAt ℝ 2 Y p :=
    ⟨(equation p hp hx).1,(equation p hp hx).2.1,
      contDiffAt_pi.mpr fun i => hT.wave i p hp hx,contDiffAt_pi.mpr fun i => hY.wave i p hp hx⟩
  obtain ⟨hJ,flux,jreg⟩ := stationPolarCurrentRegular axis reg
  have balance (p : ℝ × ℝ) (hp : p ∈ U₀) (hx : 0 < p.2) :
      ContDiffAt ℝ 1 E p ∧ ContDiffAt ℝ 1 F p ∧
      angularSliceDeriv E p + radialSliceDeriv F p = 0 := by
    obtain ⟨ha,_,skew,pot,h₁,h₂⟩ := equation p (sub hp) hx
    obtain ⟨_,_,ht,hy⟩ := reg p (sub hp) hx
    have hj := jreg p (sub hp) hx
    refine ⟨hj.fst,hj.snd,?_⟩
    rw [angularSliceDeriv_eq hj.fst.differentiableAt_one,
      radialSliceDeriv_eq hj.snd.differentiableAt_one]
    have h := stationSeamCurrent ha.differentiableAt_one ht hy skew pot
    change fderiv ℝ E p (1,0) + fderiv ℝ F p (0,1) =
      T p ⬝ᵥ stationPolarOperator A V Y p - stationPolarOperator A V T p ⬝ᵥ Y p at h
    simpa only [h₁,h₂,dotProduct_zero,zero_dotProduct,sub_self] using h
  obtain ⟨D,hD,hrep,hcost,quiet⟩ := U.test hT support
  have rim (t : ℝ) (ht : t ∈ Icc 0 l) : F (t,b) = 0 := by
    have ht' := (hT₁ (t,b) (sub ⟨ht,hb.le,le_rfl⟩)).differentiableAt_one
    have hval : T (t,b) = 0 := funext fun i => (quiet t ht i).1
    have hdx : dx T (t,b) = 0 := by
      funext i
      have hi := (quiet t ht i).2
      rw [radialSliceDeriv_eq (differentiableAt_pi.mp ht' i),fderiv_apply ht' i] at hi
      exact hi
    simp [F,J,facePolarCurrent,skewDot,hval,hdx]
  have time := stationWardSkewTime U.start U.window hb E F G
    (hJ.fst.mono sub) (hJ.snd.mono sub) hG
    (fun t ht => flux t ⟨ht.1,ht.2.trans hlR⟩) rim balance
  have cont : ContinuousOn (fun r => E (0,r)) (Icc 0 R) :=
    hJ.fst.comp (continuous_const.prodMk continuous_id).continuousOn start
  have off (r : ℝ) (hr : r ∈ Ioo b R) : E (0,r) = 0 := by
    have ht' := (hT₁ (0,r) (start r ⟨(hb.trans hr.1).le,hr.2.le⟩)).differentiableAt_one
    have h := fun i => support i r (Ioo_subset_Ioo_left hab.le hr)
    have hval : T (0,r) = 0 := funext fun i => (h i).1
    have hdt : dt T (0,r) = 0 := by
      funext i
      have hi := (h i).2
      rw [angularSliceDeriv_eq (differentiableAt_pi.mp ht' i),fderiv_apply ht' i] at hi
      exact hi
    simp [E,J,facePolarCurrent,skewDot,hval,hdt]
  have eq (r : ℝ) (hr : r ∈ Ioo 0 R) : E (0,r) =
      T (0,r) ⬝ᵥ facePolarMomentum (A (0,r)) (Y (0,r)) (dt Y (0,r)) -
      facePolarMomentum (A (0,r)) (T (0,r)) (dt T (0,r)) ⬝ᵥ Y (0,r) :=
    facePolarCurrent_time (A (0,r))
      (equation (0,r) (start r (Ioo_subset_Icc_self hr)) hr.1).2.2.1 _ _ _ _ _ _
  rw [wardInitialPair hT.radius ⟨hb,hbR⟩ cont eq off,mul_assoc K L]
  let Z (p : ℝ × ℝ) := ∑ i, (Y p i)^2
  have hZ : ContinuousOn Z U₁ := continuousOn_finsetSum _ fun i _ =>
    (show ContinuousOn (fun p => Y p i) U₁ from fun _ hp =>
      (hY.regular i (sub (times hp))).continuousAt.continuousWithinAt).pow 2
  have dg := (stationWardVirialCost_slices hG).1
  refine cost D Z (fun p => E p - angularSliceDeriv G p) G (hD.mono times) hZ
    (((hJ.fst.mono sub).sub dg).mono times)
    (fun p hp => (hG p (times hp)).continuousAt.continuousWithinAt) ?_ _ _ hcost time
  intro p hp hx
  have h := sub (times hp)
  have hw := (hT.mass p h hx).2.1
  rw [hrep p (times hp) hx]
  have hw₀ := zero_le_one.trans hw
  refine ⟨Finset.sum_nonneg fun i _ => ?_,Finset.sum_nonneg fun i _ => sq_nonneg _,
    point hw (equation p h hx).2.1 (hT₁ p h) (hY₁ p h)⟩
  unfold stationWaveDensity
  positivity

end QG.Scalar.Measurements.Stations
