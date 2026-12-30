import QG.Scalar.Measurements.Stations.Rays.StationMatchedCap
import QG.Scalar.Measurements.Stations.Rays.StationCapDenseList

/-! Both projections of the equal-trace graph are dense among regular Cauchy data. -/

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

variable {G W : Profile}

open private stationWaveTime_zero from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

private theorem sameCapEnergy {d : ℝ} (hd : 0 < d) {F : Profile}
    (he : ∀ j, EqOn (F j) (W j) (Ioo 0 d)) (G : Profile)
    (S : Finset ModeIndex) (P : Finset StationPolarIndex) :
    stationCapEnergy d (W-G) S P = stationCapEnergy d (F-G) S P := by
  have h (j : ModeIndex) (n : ℕ) :
      stationCapMode d n ((W-G) j) = stationCapMode d n ((F-G) j) :=
    stationCapMode_congr hd n fun _ hs => congrArg (· - _) (he j hs).symm
  simp only [stationCapEnergy,h]

/-- Approximate a regular curved solution in canonical energy by pairs in the graph.
Every scalar and polar rim value agrees exactly at every stage. -/
theorem StationRankBox.curvedClosure (R : StationRankBox D B)
    (hθ : θ ∈ closedBall p B.r)
    (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H)
    {K : ℝ} (hK : 1 ≤ K) (h : C.CanonicalBound K) (Y : StationCapField C W)
    (S : Finset ModeIndex) (P : Finset StationPolarIndex)
    (ho : ∀ j ∈ S, j.type = .odd ∨ j.degree < 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : Profile, ∃ T : StationMatchedCap C G,
      (Y.diff T.curved).zeroRim ∧ (Y.diff T.curved).canonicalEnergy S P < ε := by
  obtain ⟨F,hF,he,hOrd,hPair⟩ := Y.trace
  have hK₀ := zero_lt_one.trans_le hK
  obtain ⟨G,hG,hSmall⟩ := stationCapDenseList C.cone.length hF S P (div_pos hε hK₀)
  obtain ⟨T,hRim,_,_⟩ := R.matchTests hθ C G (fun j => ⟨(hG j).1,(hG j).2.1⟩)
  refine ⟨G,T,⟨?_,?_⟩,?_⟩
  · intro j hj
    change Y.scalar j (0,b) - T.curved.scalar j (0,b) = 0
    rw [T.ordinary j hj,hRim,(hG j).2.2,hOrd j hj,sub_self]
  · intro m
    funext i
    let j := seedMasterHighPair m.1.property m.2 i
    change Y.polar m (0,b) i - T.curved.polar m (0,b) i = 0
    rw [T.coupled m i,hRim,(hG j).2.2,hPair m i,sub_self]
  · rw [← sameCapEnergy C.cone.length he G S P] at hSmall
    exact (h (Y.diff T.curved) S P ho).2.2.1.trans_lt ((lt_div_iff₀' hK₀).mp hSmall)

/-- The flat projection is dense with the same rim constraint, including degree zero. -/
theorem StationRankBox.flatClosure (R : StationRankBox D B)
    (hθ : θ ∈ closedBall p B.r)
    (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H)
    (Y : StationFlatCap (C.P.realize hχ C.hz).B W)
    (S : Finset ModeIndex) (P : Finset StationPolarIndex) {ε : ℝ} (hε : 0 < ε) :
    let d := (C.P.realize hχ C.hz).B
    ∃ G : Profile, ∃ T : StationMatchedCap C G,
      (∀ j, Y.field j (0,d) = T.flat.field j (0,d)) ∧ (Y.diff T.flat).energy S P < ε := by
  intro d
  have hd : 0 < d := C.cone.length
  let F : Profile := fun j s => Y.field j (d-s,s)
  have hF (j : ModeIndex) : (∀ s ∈ Icc 0 d, ContDiffAt ℝ 1 (F j) s) ∧ F j 0 = 0 := by
    refine ⟨(Y.wave j).capRegular hd,?_⟩
    simpa only [F,sub_zero,stationWaveTime_zero] using ((Y.wave j).axis d ⟨hd.le,le_rfl⟩ 0 le_rfl).2
  have he (j : ModeIndex) : EqOn (F j) (W j) (Ioo 0 d) := Y.trace j
  obtain ⟨G,hG,hSmall⟩ := stationCapDenseList hd hF S P hε
  obtain ⟨T,hRim,_,_⟩ := R.matchTests hθ C G (fun j => ⟨(hG j).1,(hG j).2.1⟩)
  refine ⟨G,T,?_,?_⟩
  · intro j
    exact (show Y.field j (0,d) = F j d by simp only [F,sub_self]).trans
      ((hG j).2.2.symm.trans (hRim j).symm)
  · rw [← sameCapEnergy hd he G S P] at hSmall
    exact ((Y.diff T.flat).energyCompare hd S P).2.1.trans_lt hSmall

end QG.Scalar.Measurements.Stations
