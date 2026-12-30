import QG.Scalar.Dynamics.Einstein.ApertureTrial

noncomputable section

open Filter Set
namespace QG.Scalar.Dynamics.Einstein
open ScalarModel Recognition Scattering Fields Canonical Canonical.CellRegion Canonical.RadialDelay
open QG.Scalar.Integration.RegisteredContinuation (coneWidthPrice exists_cone_fit)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

/-- At the reference design, the two rounded decisions install the
paid cone profile and the field action on the same fit. -/
theorem exists_aperture_fit {c : Constants} (x : Realized c)
    {M : RadialDelay.UpperMesh} (W : Windows) (C : CellReserve.Blocks M)
    (hRes : 1 ≤ C.Eres) (F : Profiles) {start : ℝ} (hStart : 0 < start)
    (ha : 0 < C.a) (h4 : C.a ≤ 4) (hFloor : 4 / c.mass ≤ C.Eres)
    (h16 : 16 ≤ C.Eres) (hSoft : 16 / C.a ≤ C.Eres) (hStage : ∀ r, 3 ≤ W.stage r)
    (hSlow : ∀ r ≥ C.Eres, (W.stage r : ℝ) ≤ 1 + Real.log (1+r))
    {C₀ b₀ : ℝ} (hb₀ : 0 < b₀) (b : ℕ → ℕ) (ℓ : ℕ → ℝ) {J : ℕ}
    (hJ : 3 ≤ J) (hb : ∀ j ≥ J, 0 < (b j : ℝ))
    (hbj : ∀ j ≥ J, (b j : ℝ) ≤ (j : ℝ)^18) (hℓ : ∀ j ≥ J, 0 < ℓ j)
    (T : ∀ j : {j : ℕ // J ≤ j},
      TrialOrderedGramStageData x F ha C₀ b₀ (c.mass/4800) (hJ.trans j.property)
        (hb j j.property) (hbj j j.property) (hℓ j j.property) (trialOrderedEinsteinTerms c j))
    (hStep : F.step = trialProfiles.step) (hTurn : F.turn = trialProfiles.turn)
    (hLambda : F.lambda = trialProfiles.lambda) (hε : F.epsilon ≤ trialProfiles.epsilon)
    (ctrl : ∀ j, (T j).controls ∧ HighAngularPrice c C.a (hJ.trans j.property)
      (hb j j.property) (hbj j j.property) (hℓ j j.property) (T j).saturation (F.epsilon j))
    (paid : ∀ r ≥ scale C.trialPower, ∃ hj : J ≤ W.stage r, let j := ⟨W.stage r,hj⟩
      (T j).onset ≤ r ∧ trialOrderedGramCutWidth c j 1
        (T j).saturation (T j).slack (j.val^4) ≤ r ∧
      Real.exp ((j.val:ℝ)^4) ≤ r ∧ coneWidthPrice F j ≤ r) :
    let d := physicalDelayDesign c M W
    let V := physicalReserveData x C (trialPhysicalLogCutoff c) hRes
    ∃ α ∈ Ioo (1/3:ℝ) (2/3), ∃ Y : UpperClock.Fit d V,
      Y.region.profiles = F ∧ Y.region.carrierStart = start ∧ PhysicalFittedMatch Y α ∧
      FittedCountBound Y ∧ FittedFieldAction Y ∧ ApertureTrial Y b ℓ C₀ := by
  intro d V
  have hPaid (r : ℝ) (hr : scale C.trialPower ≤ r) :
      ∃ hj : J ≤ W.stage r, (T ⟨W.stage r,hj⟩).onset ≤ r ∧
        Real.exp ((W.stage r : ℝ)^4) ≤ r :=
    (paid r hr).imp fun _ h => ⟨h.1,h.2.2.1⟩
  obtain ⟨onset,G,R,α,hα,select⟩ := exists_cone_fit (x := x) W C hRes F hStart
    ha h4 hFloor h16 hSoft hStage hSlow (fun j => (b j : ℝ)) ℓ hJ hb hbj hℓ T hPaid
  have hInterior : α ∈ Ioo (0 : ℝ) 1 :=
    ⟨(by norm_num : (0 : ℝ) < 1/3).trans hα.1, hα.2.trans (by norm_num : (2/3 : ℝ) < 1)⟩
  obtain ⟨Y,hA,hFlat,hMatch,hCount,hField,_⟩ := select α hInterior
  refine ⟨α,hα,Y,congrArg (fun A => A.profiles) hA,congrArg (fun A => A.carrierStart) hA,
    hMatch,hCount,hField rfl,?_⟩
  unfold ApertureTrial
  dsimp only
  rw [hA]
  exact ⟨hStep,hTurn,hLambda,hε,b₀,hb₀,J,hJ,hb,hbj,hℓ,T,ctrl,paid,onset,G,R,hFlat⟩

end QG.Scalar.Dynamics.Einstein
