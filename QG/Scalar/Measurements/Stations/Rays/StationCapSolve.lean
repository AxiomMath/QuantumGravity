import QG.Scalar.Measurements.Stations.Ward.StationWardPairing
import QG.Scalar.Measurements.Stations.Rays.StationScalarSolve
import QG.Scalar.Measurements.Stations.Cells.StationColumnCone
import QG.Scalar.Measurements.Stations.Rays.StationCapExtend
import QG.Scalar.Measurements.Stations.Optics.StationRankPatch
import QG.Scalar.Measurements.Stations.Optics.StationLowSmooth
import QG.Scalar.Measurements.Stations.Rays.StationPolarSmooth

/-! Classical tests with a prescribed affine trace on the registered cone. -/

noncomputable section

open Metric Filter MeasureTheory Set Matrix QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped InnerProductSpace ContDiff Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields
open Barriers (modes)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}

open private stationWaveTime_zero from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative
open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

private theorem stationCapScalar_zero (b : ℝ) (V : QuotientPoint → ℝ) :
    StationWaveField b 0 0 V 0 (fun _ _ => 0) := by
  refine ⟨fun _ _ _ _ => contDiffAt_const,?_,?_,?_⟩
  · intro q _ _ _ i hi
    rw [Nat.eq_zero_of_le_zero hi,stationWaveTime_zero]
    simp [stationWaveResidual,angularSliceDeriv,radialSliceDeriv]
  · intro s _ i hi
    rw [Nat.eq_zero_of_le_zero hi,stationWaveTime_zero]
    exact ⟨contDiffAt_const,rfl⟩
  · intro r _ i hi
    rw [Nat.eq_zero_of_le_zero hi,stationWaveTime_zero]
    rfl

private theorem stationCapPolar_zero (b : ℝ) (A V : QuotientPoint → Block2) :
    StationPolarField b A V 0 := by
  refine ⟨fun _ _ => ⟨contDiffAt_const,rfl⟩,fun q _ _ _ => ⟨contDiffAt_const,?_⟩⟩
  simp [stationPolarOperator,facePolarWaveAt]

/-- Solve for all modes on one cone, allowing arbitrary smooth rim values.
A high pair is retained precisely when one of its two entries is used. -/
theorem StationRankBox.fullTests (R : StationRankBox D B)
    (hθ : θ ∈ closedBall p B.r)
    (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H)
    (G : Profile) (hG : ∀ j, ContDiff ℝ ∞ (G j) ∧ ∃ d > (0:ℝ), ∀ s < d, G j s = 0) :
    let E := C.P.realize hχ C.hz
    ∃ T : StationCapField C G,
      (∀ j, j.type = .odd ∨ j.degree < 2 → T.scalar j (0,b) = G j E.B) ∧
      (∀ m : StationPolarIndex, ∀ i,
        T.polar m (0,b) i = G (seedMasterHighPair m.1.property m.2 i) E.B) ∧
      (∀ j, G j = 0 → T.scalar j = 0) ∧
      ∀ m : StationPolarIndex, (∀ i, G (seedMasterHighPair m.1.property m.2 i) = 0) →
        T.polar m = 0 := by
  classical
  intro E
  have hb := C.P.radius_pos
  obtain ⟨Ω,ho,hΩ,hQ,hu,hv⟩ := R.patch hb hθ
  choose g hg hs hTrace hRim using fun j => R.capExtend hθ C (G j) (hG j).1 (hG j).2
  let V := stationScalarPotential C.P (D.bondi θ b) (fun q => R.u (θ,q)) (fun q => R.v (θ,q))
  have scalar (j : ModeIndex) : ∃ Y : QuotientPoint → ℝ,
      (G j = 0 → Y = 0) ∧
      (j.type = .odd ∨ j.degree < 2 → StationWaveField b 0 0 (V j) Y (fun _ r => Y (b-r,r)) ∧
        Y (0,b) = G j E.B ∧ ∀ s ∈ Ioo 0 (C.P.realize hχ C.hz).B,
          Y (b-C.X s,C.X s) = G j s) := by
    by_cases h0 : G j = 0
    · exact ⟨0,fun _ => rfl,fun _ => ⟨stationCapScalar_zero b _,by simp [h0]⟩⟩
    by_cases hOrd : j.type = .odd ∨ j.degree < 2
    · have solve : ∃ Y : QuotientPoint → ℝ,
          StationWaveField b 0 0 (V j) Y (fun _ r => Y (b-r,r)) ∧
          ∀ r ∈ Icc 0 b, Y (b-r,r) = g j r := by
        unfold V stationScalarPotential
        split
        · refine stationScalarSolve j.degree hb ho hΩ
            ((contDiffOn_const (c := QG.ScalarModel.Null.angular j) |>.mul hu).add hv) ?_ (hg j) (hs j)
          intro q _ _ hx
          simp only [stationWavePotential,QG.ScalarModel.Null.angular,id_eq]
          field_simp [hx.ne']
          ring
        · rename_i hj
          obtain ⟨O,hO,hOpen,q,hq,he⟩ :=
            C.chart.lowSmooth hχ C.hz C.L C.inside ho hΩ hQ hu j (hOrd.resolve_left hj)
          exact stationScalarSolve (order true j) hb hO hOpen hq he (hg j) (hs j)
      obtain ⟨Y,hY,ht⟩ := solve
      refine ⟨Y,fun h => (h0 h).elim,fun _ => ⟨hY,?_,?_⟩⟩
      · simpa only [sub_self,hRim,E] using ht b (right_mem_Icc.mpr hb.le)
      · intro s h
        exact (ht _ (Ioo_subset_Icc_self (C.cap s h).1)).trans (hTrace j s (Ioo_subset_Icc_self h))
    · exact ⟨0,fun _ => rfl,fun h => (hOrd h).elim⟩
  have polar (m : StationPolarIndex) : ∃ Z : QuotientPoint → Duo,
      ((∀ i, G (seedMasterHighPair m.1.property m.2 i) = 0) → Z = 0) ∧
      StationPolarField b (stationPolarConnection C.P (D.bondi θ b) m.eigen)
        (stationPolarPotential C.P (D.bondi θ b) m.eigen) Z ∧
      (∀ i, Z (0,b) i = G (seedMasterHighPair m.1.property m.2 i) E.B) ∧
      ∀ i, ∀ s ∈ Ioo 0 (C.P.realize hχ C.hz).B,
        Z (b-C.X s,C.X s) i = G (seedMasterHighPair m.1.property m.2 i) s := by
    let j := seedMasterHighPair m.1.property m.2
    by_cases h0 : ∀ i, G (j i) = 0
    · refine ⟨0,fun _ => rfl,stationCapPolar_zero b _ _,?_,?_⟩
      · intro i
        rw [show G (seedMasterHighPair m.1.property m.2 i) = 0 from h0 i]
        rfl
      · intro i s _
        rw [show G (seedMasterHighPair m.1.property m.2 i) = 0 from h0 i]
        rfl
    have hBoth : ∃ d > (0:ℝ), ∀ i, ∀ x < d, g (j i) x = 0 := by
      obtain ⟨d₀,hd₀,h₀⟩ := hs (j 0)
      obtain ⟨d₁,hd₁,h₁⟩ := hs (j 1)
      refine ⟨min d₀ d₁,lt_min hd₀ hd₁,?_⟩
      intro i x hx
      fin_cases i
      · exact h₀ x (hx.trans_le (min_le_left _ _))
      · exact h₁ x (hx.trans_le (min_le_right _ _))
    obtain ⟨O,hO,hOpen,A,Q,hA,hZ,he⟩ := C.chart.polarSmooth hχ C.hz ho hΩ hQ hu m.six
    obtain ⟨Z,hAxis,hWave,ht⟩ := stationColumnCone m.1.val hb hO hOpen hA hZ he
      (G := fun i => g (j i)) (fun i => hg (j i)) hBoth
    refine ⟨Z,fun h => (h0 h).elim,⟨hAxis,hWave⟩,?_,?_⟩
    · intro i
      simpa only [sub_self,hRim,E,j] using ht i b (right_mem_Icc.mpr hb.le)
    · intro i s h
      exact (ht i _ (Ioo_subset_Icc_self (C.cap s h).1)).trans (hTrace (j i) s (Ioo_subset_Icc_self h))
  choose Y hEmpty hY using scalar
  choose Z hNone hZ hCorner hCap using polar
  let T : StationCapField C G :=
    ⟨Y,Z,fun j hj => ⟨(hY j hj).1,(hY j hj).2.2⟩,fun m => ⟨hZ m,hCap m⟩⟩
  exact ⟨T,fun j hj => (hY j hj).2.1,hCorner,hEmpty,hNone⟩

/-- Solve for all modes on one cone. A zero trace needs no scalar solution,
and each high pair is retained precisely when one of its two entries is used. -/
theorem StationRankBox.tests (R : StationRankBox D B)
    (hθ : θ ∈ closedBall p B.r)
    (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H)
    (G : Profile) (hG : smoothList G (Ioo 0 (C.P.realize hχ C.hz).B)) :
    ∃ T : StationCapField C G, T.zeroRim ∧
      (∀ j, G j = 0 → T.scalar j = 0) ∧
      ∀ m : StationPolarIndex, (∀ i, G (seedMasterHighPair m.1.property m.2 i) = 0) →
        T.polar m = 0 := by
  obtain ⟨K,hK,hIn,hSupp⟩ := hG.1
  obtain ⟨d,hd,hBall⟩ := Metric.mem_nhds_iff.mp (hK.isClosed.isOpen_compl.mem_nhds
    (show (0 : ℝ) ∉ K from fun h => (hIn h).1.false))
  have hOff (j : ModeIndex) (s : ℝ) (hs : s < d) : G j s = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have ht : 0 < s := (hIn (hSupp j h)).1
    exact hBall (by simpa only [mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht] using hs) (hSupp j h)
  have hRim (j : ModeIndex) : G j (C.P.realize hχ C.hz).B = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => (hIn (hSupp j h)).2.false
  obtain ⟨T,hScalar,hPolar,hEmpty,hNone⟩ := R.fullTests hθ C G
    (fun j => ⟨contDiff_infty.mpr (hG.2.1 j),d,hd,hOff j⟩)
  refine ⟨T,⟨fun j hj => (hScalar j hj).trans (hRim j),?_⟩,hEmpty,hNone⟩
  intro m
  funext i
  exact (hPolar m i).trans (hRim _)

end QG.Scalar.Measurements.Stations
