import QG.Scalar.Measurements.Stations.Rays.StationCutProduct
import QG.Scalar.Measurements.Stations.Rays.StationCutPairs

/-! Each projected graph is dense in its radial energy space. -/

noncomputable section

open Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}

theorem StationSmoothCut.regular {f π : Profile} (h : StationSmoothCut f π)
    (b : ℝ) (j : ModeIndex) : StationCutRegular b (f j) (π j) := by
  obtain ⟨hf,hπ,δ,hδ,hZero⟩ := h j
  exact ⟨fun _ _ => hf.contDiffAt.of_le (by simp),(hZero 0 hδ).1,hπ.continuous.continuousOn⟩

private theorem polarOrder (m : StationPolarIndex) (i : Fin 2) :
    order true (seedMasterHighPair m.1.property m.2 i) = m.1.val := by
  have hdeg : (seedMasterHighPair m.1.property m.2 i).degree = m.1.val := by
    fin_cases i <;> rfl
  have h := m.1.property
  simp [order,hdeg,show m.1.val ≠ 0 by omega,show m.1.val ≠ 1 by omega]

private theorem cutClosure {b : ℝ} (hb : 0 < b) (positive : Bool)
    {S : Finset ModeIndex} {P : Finset StationPolarIndex}
    (ho : ∀ j ∈ S, j.type = .odd ∨ j.degree < 2)
    (U : Set (StationCutList b S P)) (hU : U ⊆ stationCutProduct hb positive S P)
    (hDense : ∀ f π, StationSmoothCut f π → stationCutData b positive S P f π ∈ closure U) :
    closure U = stationCutProduct hb positive S P := by
  refine Subset.antisymm (closure_minimal hU (stationCutProduct_closed hb positive S P)) ?_
  intro X hX
  rw [← closure_closure]
  refine Metric.mem_closure_iff.mpr ?_
  intro ε hε
  obtain ⟨f,π,h,hNear⟩ := stationCutProduct_dense hb positive ho hX hε
  exact ⟨_,hDense f π h,by rwa [dist_eq_norm]⟩

theorem StationFlatCap.cut_mem {d : ℝ} (hd : 0 < d) {G : Profile}
    (Y : StationFlatCap d G) (S : Finset ModeIndex) (P : Finset StationPolarIndex) :
    Y.cut S P ∈ stationCutProduct hd false S P := by
  refine (stationCutProduct_mem hd false _).2 ?_
  intro i
  let j := stationCutIndex i
  have ho : order false j = j.degree := by simp [order]
  rw [ho]
  have h := stationCutSpace_mem hd j.degree ((Y.wave j).equator hd)
  rcases i with k | ⟨m,k⟩ <;> exact h

theorem StationFlatCap.cut_forward {d : ℝ} (hd : 0 < d)
    (S : Finset ModeIndex) (P : Finset StationPolarIndex)
    {f π : Profile} (h : StationSmoothCut f π) :
    ∃ G : Profile, ∃ Y : StationFlatCap d G, Y.cut S P = stationCutData d false S P f π := by
  obtain ⟨G,Y,data⟩ := StationFlatCap.forward hd f π h
  refine ⟨G,Y,PiLp.ext ?_⟩
  intro i
  let j := stationCutIndex i
  have he := stationCutMode_congr hd j.degree ((Y.wave j).equator hd)
    (h.regular d j) (fun x hx => data j x (Ioo_subset_Ioc_self hx))
  simp only [stationCutData,PiLp.toLp_apply]
  rcases i with k | ⟨m,k⟩ <;> exact he

namespace StationRankBox

variable (R : StationRankBox D B) (hθ : θ ∈ closedBall p B.r)
    (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H)
    (S : Finset ModeIndex) (P : Finset StationPolarIndex)
    (ho : ∀ j ∈ S, j.type = .odd ∨ j.degree < 2)

include hθ ho

theorem cut_mem {G : Profile} (Y : StationCapField C G) :
    Y.cut S P ∈ stationCutProduct C.P.radius_pos true S P := by
  refine (stationCutProduct_mem C.P.radius_pos true _).2 ?_
  rintro (j | ⟨m,i⟩)
  · exact stationCutSpace_mem C.P.radius_pos (order true j.val)
      ((Y.ordinary j.val (ho j.val j.property)).1.equator C.P.radius_pos)
  · simp only [stationCutIndex,Sum.elim_inr,polarOrder]
    exact stationCutSpace_mem C.P.radius_pos m.val.1.val (R.polarEquator hθ C Y m.val i)

theorem cut_forward {f π : Profile} (h : StationSmoothCut f π) :
    ∃ G : Profile, ∃ Y : StationCapField C G, Y.cut S P = stationCutData b true S P f π := by
  obtain ⟨G,Y,ordinary,polar⟩ := R.forward hθ C h
  refine ⟨G,Y,PiLp.ext ?_⟩
  rintro (j | ⟨m,i⟩)
  · have hj := ho j.val j.property
    exact stationCutMode_congr C.P.radius_pos (order true j.val)
      ((Y.ordinary j.val hj).1.equator C.P.radius_pos) (h.regular b j.val)
      (fun x hx => ordinary j.val hj x (Ioo_subset_Ioc_self hx))
  · simp only [stationCutData,PiLp.toLp_apply,stationCutIndex,Sum.elim_inr,polarOrder]
    exact stationCutMode_congr C.P.radius_pos m.val.1.val (R.polarEquator hθ C Y m.val i)
      (h.regular b (seedMasterHighPair m.val.1.property m.val.2 i))
      (fun x hx => polar m.val i x (Ioo_subset_Ioc_self hx))

theorem cutPairs_fst :
    closure (Prod.fst '' (R.cutPairs hθ C S P ho :
      Set (StationCutList (C.P.realize hχ C.hz).B S P × StationCutList b S P))) =
      (stationCutProduct C.cone.length false S P : Set (StationCutList (C.P.realize hχ C.hz).B S P)) := by
  apply cutClosure C.cone.length false ho
  · rintro _ ⟨_,⟨_,T,rfl⟩,rfl⟩
    exact T.flat.cut_mem C.cone.length S P
  intro f π h
  obtain ⟨_,Y,he⟩ := StationFlatCap.cut_forward C.cone.length S P h
  rw [← he]
  refine Metric.mem_closure_iff.mpr ?_
  intro ε hε
  obtain ⟨G,T,_,hNear⟩ := R.flatClosure hθ C Y S P (ε := ε^2/5) (by positivity)
  refine ⟨T.flat.cut S P,⟨T.pair S P,⟨G,T,rfl⟩,rfl⟩,?_⟩
  rw [dist_eq_norm,← StationFlatCap.cut_sub C.cone.length]
  apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
  exact (StationFlatCap.cut_bound C.cone.length (Y.diff T.flat) S P).2.trans_lt
    ((lt_div_iff₀' (by norm_num : (0:ℝ) < 5)).mp hNear)

theorem cutPairs_snd {K : ℝ} (hK : 1 ≤ K) (h : C.CanonicalBound K) :
    closure (Prod.snd '' (R.cutPairs hθ C S P ho :
      Set (StationCutList (C.P.realize hχ C.hz).B S P × StationCutList b S P))) =
      (stationCutProduct C.P.radius_pos true S P : Set (StationCutList b S P)) := by
  apply cutClosure C.P.radius_pos true ho
  · rintro _ ⟨_,⟨_,T,rfl⟩,rfl⟩
    exact R.cut_mem hθ C S P ho T.curved
  intro f π hSmooth
  obtain ⟨_,Y,he⟩ := R.cut_forward hθ C S P ho hSmooth
  rw [← he]
  refine Metric.mem_closure_iff.mpr ?_
  intro ε hε
  obtain ⟨G,T,_,hNear⟩ := R.curvedClosure hθ C hK h Y S P ho (ε := ε^2/5) (by positivity)
  refine ⟨T.curved.cut S P,⟨T.pair S P,⟨G,T,rfl⟩,rfl⟩,?_⟩
  rw [dist_eq_norm,← R.cut_sub hθ C Y T.curved S P ho]
  apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
  exact (R.cut_bound hθ C (Y.diff T.curved) S P ho).2.trans_lt
    ((lt_div_iff₀' (by norm_num : (0:ℝ) < 5)).mp hNear)

end StationRankBox
end QG.Scalar.Measurements.Stations
