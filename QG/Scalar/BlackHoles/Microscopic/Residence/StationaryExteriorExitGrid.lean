import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorData
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerHistoryGrid

/-! The physical strong exits carry every event of the stationary
rounded energy to the same event on the emitted Fock space. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Boson QG.Recognition
open scoped Classical Topology Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic

set_option maxHeartbeats 900000

open private extraction from QG.Scalar.BlackHoles.Microscopic.Partners.VisitExit
open private phase_eigenProjection from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerHistoryGrid
open private gridCoherentTotal partnerGridEnergy_body_phase from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerContactEnergy
open private gridAmplitude_valid from QG.Scalar.BlackHoles.Microscopic.Partners.VisitGridEnergy
open private centeredWave from QG.Scalar.BlackHoles.Microscopic.Partners.VisitPortModes
open private partnerBodyColumn ground_legal from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerBodySum

private theorem visitExit_intertwines {K H : Hilbert} (U : Unitary K K) (S : Unitary H H)
    (E : Iso H K) (out : Unitary K H)
    (hout : ∀ v, Tendsto (fun n => visitExitAt U S E n v) atTop (𝓝 (out v)))
    (A : Op K) (B : Op H)
    (hU : Function.Commute U A) (hS : Function.Commute S.symm B)
    (hE : ∀ v, extraction E (A v) = B (extraction E v)) (v : K.E) :
    out (A v) = B (out v) := by
  apply tendsto_nhds_unique (hout (A v))
  apply ((B.continuous.tendsto _).comp (hout v)).congr
  intro n
  change B (visitExitAt U S E n v) = visitExitAt U S E n (A v)
  rw [visitExitAt_apply, visitExitAt_apply, (hU.iterate_left n) v, hE, (hS.iterate_left n)]

variable {c : Constants} (x : Realized c) {s : IdleLaw.Setting} (d : Mesh s)

private theorem visitFree_gridPhase (t : ℝ) (v : x.H.E) :
    visitFree d x ((gridFieldEnergy x s).bounded (forward 1 t) v) =
      (gridFieldEnergy x s).bounded (forward 1 t) (visitFree d x v) := by
  let Q := (gridFieldEnergy x s).bounded (forward 1 t)
  let S := unitaryOp (visitFree d x)
  have he : S.comp Q = Q.comp S := by
    apply onTotal (gridCoherentTotal x)
    intro f
    change visitFree d x (Q (x.F.expVec f.val)) = Q (visitFree d x (x.F.expVec f.val))
    rw [show Q (x.F.expVec f.val) = _ from gridFieldEnergy_exp x t f.property,
      visitFree_expVec d x _ (gridAmplitude_valid t f.property),
      visitFree_expVec d x _ f.property]
    change x.F.expVec (centeredWave c (period d) (gridAmplitude c s t f.val)) =
      Q (x.F.expVec (centeredWave c (period d) f.val))
    rw [show Q (x.F.expVec (centeredWave c (period d) f.val)) = _ from
      gridFieldEnergy_exp x t (visitFreeAmplitude_valid d f.property)]
    congr 1
    funext k
    simp only [gridAmplitude, centeredWave, smul_smul, mul_comm]
  exact DFunLike.congr_fun he v

/-- Centered slot translation preserves every event of the rounded
energy on the original emitted Fock space. -/
theorem visitFree_gridCut {A : Set ℝ} (hA : MeasurableSet A) :
    Function.Commute (visitFree d x) ((gridFieldEnergy x s).P A) :=
  gridPhaseTransport (gridFieldEnergy x s) (gridFieldEnergy x s)
    (unitaryOp (visitFree d x)) (visitFree_gridPhase x d) hA

variable {μ : Measure Mat3} (D : PartnerFrame.Data s μ)

private theorem partnerBodyFree_gridPhase (t : ℝ) (v : (partnerBodyHilbert x d D).E) :
    partnerBodyFree x d D (visitFree d x) ((partnerGridEnergy x d D).bounded (forward 1 t) v) =
      (partnerGridEnergy x d D).bounded (forward 1 t) (partnerBodyFree x d D (visitFree d x) v) := by
  let Q := (partnerGridEnergy x d D).bounded (forward 1 t)
  let L := unitaryOp (partnerBodyFree x d D (visitFree d x))
  have hc : ∀ i v, L (Q (partnerBodyColumn x d D i v)) = Q (L (partnerBodyColumn x d D i v)) := by
    rintro ⟨m, j, ⟨i, hi⟩⟩ w
    have hfree (u : x.H.E) :
        L (partnerBodyColumn x d D ⟨m,j,⟨i,hi⟩⟩ u) =
          partnerBodyColumn x d D ⟨m,j,⟨i,hi⟩⟩ (visitFree d x u) := by
      have h := partnerBodyFree_column x d D (visitFree d x) m j i u
      rw [partnerBody, dite_eq_left hi] at h
      exact h
    have hphase (u : x.H.E) := partnerGridEnergy_body_phase ⟨m,j,⟨i,hi⟩⟩ t u
    change L ((partnerGridEnergy x d D).bounded (forward 1 t) (partnerBodyColumn x d D ⟨m,j,⟨i,hi⟩⟩ w)) = _
    rw [hphase w, map_smul, hfree, hfree]
    change _ = (partnerGridEnergy x d D).bounded (forward 1 t)
      (partnerBodyColumn x d D ⟨m,j,⟨i,hi⟩⟩ (visitFree d x w))
    rw [hphase (visitFree d x w), visitFree_gridPhase x d]
  have hsum := lp.hasSum_single ENNReal.ofNat_ne_top v
  apply tendsto_nhds_unique (((L.comp Q).continuous.tendsto v).comp hsum)
  apply (((Q.comp L).continuous.tendsto v).comp hsum).congr
  intro J
  change (Q.comp L) (∑ i ∈ J, lp.single 2 i (v i)) = (L.comp Q) (∑ i ∈ J, lp.single 2 i (v i))
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl (fun i _ => (hc i (v i)).symm)

/-- Acting on every allowed body coordinate, the free step preserves
the full rounded charge rather than only the vacuum block. -/
theorem partnerBodyFree_gridCut {A : Set ℝ} (hA : MeasurableSet A) :
    Function.Commute (partnerBodyFree x d D (visitFree d x)) ((partnerGridEnergy x d D).P A) :=
  gridPhaseTransport (partnerGridEnergy x d D) (partnerGridEnergy x d D)
    (unitaryOp (partnerBodyFree x d D (visitFree d x))) (partnerBodyFree_gridPhase x d D) hA

private theorem partnerEmpty_gridCut {A : Set ℝ} (hA : MeasurableSet A) (v : x.H.E) :
    partnerEmpty x d D ((gridFieldEnergy x s).P A v) =
      (partnerGridEnergy x d D).P A (partnerEmpty x d D v) := by
  have hphase (t : ℝ) (u : x.H.E) :
      (partnerGridEnergy x d D).bounded (forward 1 t) (partnerEmpty x d D u) =
        partnerEmpty x d D ((gridFieldEnergy x s).bounded (forward 1 t) u) := by
    have h := partnerGridEnergy_body_phase
      (⟨0,⟨0, by simp [visit_dimension_zero]⟩,⟨none,ground_legal D⟩⟩ : PartnerBodyIndex d D) t u
    have h0 : PartnerWalk.levelPrice d 0 = 0 := by
      unfold PartnerWalk.levelPrice IdleLaw.mass
      have hth : 0 ≤ threshold s := by unfold threshold r; positivity
      simp [not_lt.mpr hth]
    rw [h0, show forward 1 t 0 = 1 by simp [forward], one_smul] at h
    exact h
  exact gridPhaseTransport (gridFieldEnergy x s) (partnerGridEnergy x d D)
    (partnerEmpty x d D).toContinuousLinearMap (fun t u => (hphase t u).symm) hA v

private theorem partnerEmpty_pull_gridCut {A : Set ℝ} (hA : MeasurableSet A)
    (v : (partnerBodyHilbert x d D).E) :
    extraction (partnerEmpty x d D) ((partnerGridEnergy x d D).P A v) =
      (gridFieldEnergy x s).P A (extraction (partnerEmpty x d D) v) := by
  let I := (partnerEmpty x d D).toContinuousLinearMap
  let P := (partnerGridEnergy x d D).P A
  let Q := (gridFieldEnergy x s).P A
  have h : I.comp Q = P.comp I := ContinuousLinearMap.ext (partnerEmpty_gridCut x d D hA)
  have hh := congrArg (fun L : x.H.E →L[ℂ] (partnerBodyHilbert x d D).E => L.adjoint) h
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    show Q.adjoint = Q from ((gridFieldEnergy x s).symm A hA).star_eq,
    show P.adjoint = P from ((partnerGridEnergy x d D).symm A hA).star_eq] at hh
  exact (DFunLike.congr_fun hh v).symm

/-- Every measurable grid energy event is transported by the strong
exit of the actual charged contact and the common free step. -/
theorem partnerExit_gridCut {H : Harmonics} {F : Barrier} {g : Gates F d} {Y : Walk x H g}
    (C : PartnerWalk.Contact Y (partnerBody x d D) (partnerGridEnergy x d D))
    (out : Unitary (partnerBodyHilbert x d D) x.H)
    (hout : ∀ v, Tendsto (fun n => visitExitAt (partnerExitStep x d D C.map) (visitFree d x)
      (partnerEmpty x d D) n v) atTop (𝓝 (out v)))
    {A : Set ℝ} (hA : MeasurableSet A) (v : (partnerBodyHilbert x d D).E) :
    out ((partnerGridEnergy x d D).P A v) = (gridFieldEnergy x s).P A (out v) := by
  let P := (partnerGridEnergy x d D).P A
  let Q := (gridFieldEnergy x s).P A
  have hc : Function.Commute C.map P := DFunLike.congr_fun (C.preservesEnergy A hA).eq
  have hf := partnerBodyFree_gridCut x d D hA
  have hs : Function.Commute (visitFree d x).symm Q := by
    intro u
    apply (visitFree d x).injective
    rw [(visitFree_gridCut x d hA) ((visitFree d x).symm u)]
    simp only [Q, LinearIsometryEquiv.apply_symm_apply]
  exact visitExit_intertwines _ _ _ _ hout P Q (hf.comp_left hc) hs (partnerEmpty_pull_gridCut x d D hA) v

namespace StationaryExterior

variable {x d D} {H : Harmonics} {F : Barrier}
  {P : PartnerPorts.Data x H F d D}
variable (G : StationaryContactData d) (A : Allocation d) (K : StationaryPartnerDesign P)
  (E : ExteriorFallbackMargins d)
  (hmargin : 3 * (P.C * PartnerPorts.bandScale s) + (7 / 2 : ℝ) * spacing s ≤ threshold s)
  (decay : ∀ m > 0, Tendsto (fun n : ℕ =>
    ‖visitVacuumMatrix d (stationaryGates G A F) m ^ n‖) atTop (𝓝 0))

open StationaryPartnerDesign (physicalTransmission physicalTransmission_bounds)

/-- The full coherent input span at a level lies in its single
augmented price atom, including the reserved angular debit. -/
theorem initial_gridAtom (m : ℕ) {v : (partnerBodyHilbert x d D).E}
    (hv : v ∈ PartnerComparison.initial (data (P := P) G A K E hmargin decay) m) :
    (partnerGridEnergy x d D).P {PartnerWalk.levelPrice d m} v = v := by
  let Q := (partnerGridEnergy x d D).P {PartnerWalk.levelPrice d m}
  change v ∈ Submodule.span ℂ (Set.range fun p : Fin (dimension d m) × D.Index =>
    partnerBody x d D m p.1 (some p.2) x.o) at hv
  change Q v = v
  induction hv using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨⟨j, i⟩, rfl⟩
    change Q (partnerBody x d D m j (some i) x.o) = partnerBody x d D m j (some i) x.o
    by_cases hi : PartnerWalk.legal s m (some i)
    · let q : PartnerBodyIndex d D := ⟨m,j,⟨some i,hi⟩⟩
      rw [partnerBody, dite_eq_left hi]
      change Q (partnerBodyColumn x d D q x.o) = _
      apply phase_eigenProjection
      intro t
      have hvac : (gridFieldEnergy x s).bounded (forward 1 t) x.o = x.o := by
        rw [show x.o = x.F.expVec 0 from x.Q.vacuum, gridFieldEnergy_exp x t zero_amplitude]
        congr 1
        funext k
        simp [gridAmplitude]
      rw [partnerGridEnergy_body_phase, hvac]
    · rw [partnerBody_invalid x d D m j (some i) hi]
      simp
  | zero => exact map_zero Q
  | add u w _ _ hu hw => rw [map_add, hu, hw]
  | smul a u _ hu => rw [map_smul, hu]

/-- Both installed strong exits carry the whole coherent input span to
the same exact rounded energy atom on the emitted field. -/
theorem exits_gridAtom (m : ℕ) {v : (partnerBodyHilbert x d D).E}
    (hv : v ∈ PartnerComparison.initial (data (P := P) G A K E hmargin decay) m) :
    let W := data (P := P) G A K E hmargin decay
    let Q := (gridFieldEnergy x s).P {PartnerWalk.levelPrice d m}
    Q (W.out v) = W.out v ∧ Q (W.outPhys v) = W.outPhys v := by
  let W := data (P := P) G A K E hmargin decay
  have h := initial_gridAtom G A K E hmargin decay m hv
  have hA := measurableSet_singleton (PartnerWalk.levelPrice d m)
  have hU := partnerExit_gridCut x d D (comparison G A K E hmargin decay) W.out
    (fun w => (W.exitWave w).congr (fun n => (visitExitAt_apply _ _ _ n w).symm)) hA v
  have hV := partnerExit_gridCut x d D (transmitted G A K E hmargin decay) W.outPhys
    (fun w => (W.exitWavePhys w).congr (fun n => (visitExitAt_apply _ _ _ n w).symm)) hA v
  rw [h] at hU hV
  exact ⟨hU.symm, hV.symm⟩

end StationaryExterior

end QG.Scalar.Microscopic
