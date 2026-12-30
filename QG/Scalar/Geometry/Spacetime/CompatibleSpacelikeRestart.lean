import QG.Scalar.Geometry.Spacetime.BoundaryRestartCallback
import QG.Scalar.Geometry.Spacetime.SpacelikeRestartIsometry
import QG.Scalar.Geometry.Spacetime.OrientedRestartPatch
import QG.Scalar.Geometry.Spacetime.BoundaryFutureOrientation
import QG.Scalar.Geometry.Spacetime.FinalizeRestartPatch

/-! Each trapped spacelike graph in the matched comparison supplies an
oriented local restart compatible in both directions. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry
open ScalarModel Canonical.CommonDevelopment Gauge

/-- Harmonic uniqueness, the future cone orientation, and vertical transport
supply the two-sided geometric continuation on the actual comparison overlap. -/
theorem compatibleRestartAtSection (c : Constants) : CompatibleRestartAtSection c := by
  intro A B O O' σ F hA hB hADMA hADMB W W' H K V hW hW' hWA hWB hMap hH hEq
    hK hKEq _ hImg hState hOrbit z S f hzW hPair hJ hS hzS hf hfz hSection _
  have hWAt : W ⊆ A.times ×ˢ univ := fun _ hp => ⟨(interior_subset (hWA hp)).1, mem_univ _⟩
  have hWBt : W' ⊆ B.times ×ˢ univ := fun _ hp => ⟨(interior_subset (hWB hp)).1, mem_univ _⟩
  have hSym {D : Wait}
      (hADM : ∀ q : Four, q.1 ∈ D.times → ∃ (h : Mat3) (N : ℝ) (V : Space3),
        h.PosDef ∧ 0 < N ∧ D.metric q = assemble h N (fun j => V j))
      (q : Four) (hq : q.1 ∈ D.times) : (D.metric q).IsSymm := by
    obtain ⟨h,N,v,hh,_,he⟩ := hADM q hq
    rw [he]
    exact ADM.assemble_symm h N _ (Matrix.isHermitian_iff_isSymm.mp hh.1)
  obtain ⟨E,T,hE,hEW,hEW',hT,hzT,hScalar,hIsom,hJet⟩ :=
    Identification.exists_spacelike_restart_isometry F hA.solved hB.solved (hSym hADMA) (hSym hADMB)
      hA.vertical hW hW' hWAt hWBt hH hMap hEq hzW hJ hS hzS hf hfz hSection
  have hzGraph : (f z.2,z.2) = z := by simp [hfz]
  have hzE : z ∈ E.source := hzGraph ▸ (hJet z.2 hzT).1
  have hEz : E z = H z := hzGraph ▸ (hJet z.2 hzT).2.1
  have hEz' : fderiv ℝ E z = fderiv ℝ H z := hzGraph ▸ (hJet z.2 hzT).2.2
  have hZcl : z ∈ closure F.source := hzGraph ▸ (hSection z.2 hzS).1.2
  have hPos : 0 < (fderiv ℝ E z (1,0)).1 := by
    rw [hEz']
    exact (Identification.boundary_future_timelike F hA.solved hB.solved hW (hH.of_le (by simp))
      hEq hWAt (fun _ hq => hWBt (hMap hq)) hB.speed_bound ⟨hzW,hZcl⟩
      zero_lt_one (hA.vertical z (hWAt hzW).1)).1
  obtain ⟨P,hzP,hPE,hPE',hPto,_,hConeA,hConeB⟩ :=
    exists_oriented_restart_patch E hE hScalar hIsom
      (fun _ hp => (hWAt (hEW hp)).1) (fun _ hp => (hWBt (hEW' hp)).1)
      hADMA hADMB hA.vertical hzE hPos
  have hPz : P.toFun z = H z := by rw [hPto,hEz]
  have hS₁ : IsOpen (S ∩ T) := hS.inter hT
  have hInit : ∀ w ∈ S ∩ T, P.verticalState (f w,w) = V (f w,w) := by
    intro w hw
    obtain ⟨_,hv,hd⟩ := hJet w hw.2
    rw [hState (hSection w hw.1).1]
    change ( (f w,w), P.toFun (f w,w), jacobian P.toFun (f w,w)) =
      ( (f w,w), H (f w,w), jacobian H (f w,w))
    simp only [hPto,hv,jacobian,hd]
  exact Identification.finalize_restart_patch F hA.solved hB.solved hADMB hW hW' hWA hWB hEq hK
    hKEq hImg hOrbit hzW (hMap hzW) hPair P hzP hPz (hPE.trans (hEW.trans hWA))
    (hPE'.trans (hEW'.trans hWB)) hConeA hConeB hS₁ ⟨hzS,hzT⟩
    (hf.continuousOn.mono inter_subset_left) hfz hInit

end QG.Scalar.Geometry
