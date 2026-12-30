import QG.Scalar.Measurements.Stations.Writing.StationCopyProgram

/-! The actual equipment retuning preserves Weyl costs on the laboratory. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Shares QG.Boson QG.Witness QG.Recognition QG.Canonical.StationFlags
open QG.Scalar.Integration (splitUnitary)

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x}
  {ι Key : Type} {lab : Apparatus x} {T : OscFrame w ι}
  {R : Columns lab.equipment (StationNumberLabel ι Key)}
  {I : Finset ι} {key : Key} {F : Unitary lab.H lab.H}
  {G : ℝ → AxisIndex ↥I → Amp}

/-- Conjugating the cut by the flag tune leaves its cost unchanged after
transport to the returned identification. -/
theorem StationWeylCost.program {L : ℝ} {B : Flag lab R key L}
    {cut program : Op lab.H} (P : ProgramFlip lab R B F cut program)
    (D : Return lab T I G) {S : Sectors x.H} {C : ℝ}
    (h : StationWeylCost S lab.split (pullOp D.identify cut) C) :
    StationWeylCost S lab.split (pullOp D.identify program) C := by
  let V : Unitary lab.equipment lab.equipment :=
    splitUnitary B.split P.rotation (LinearIsometryEquiv.refl ℂ _)
  have hTune : unitaryOp P.tune = lab.split.right.pull (unitaryOp V) := stationCopyTune P
  have hFixed : pullOp D.identify (unitaryOp P.tune) = unitaryOp P.tune := by
    rw [hTune]
    exact D.equipment (unitaryOp V)
  have hIdentify (v : lab.H.E) : D.identify (P.tune v) = P.tune (D.identify v) := by
    have hv := DFunLike.congr_fun hFixed v
    change D.identify.symm (P.tune (D.identify v)) = P.tune v at hv
    exact (D.identify.symm_apply_eq.mp hv).symm
  have hProgram : pullOp D.identify program = pullOp P.tune.symm (pullOp D.identify cut) := calc
    _ = pullOp D.identify (pullOp P.tune.symm cut) := congrArg (pullOp D.identify) P.cutLaw
    _ = _ := by
      apply ContinuousLinearMap.ext
      intro v
      obtain ⟨u, rfl⟩ := P.tune.surjective v
      change D.identify.symm (P.tune (cut (P.tune.symm (D.identify (P.tune u))))) =
        P.tune (D.identify.symm (cut (D.identify (P.tune.symm (P.tune u)))))
      simp only [hIdentify, LinearIsometryEquiv.symm_apply_apply]
      apply D.identify.injective
      simp only [LinearIsometryEquiv.apply_symm_apply, hIdentify]
  let W := stationWeyl S lab.split
  have hWeyl (f : Amp) (v : lab.H.E) : W f (P.tune v) = P.tune (W f v) := by
    have hComm : Commute (W f) (unitaryOp P.tune) := by
      rw [hTune]
      exact Records.split_commute lab.split (unitaryOp (S.displacement f)) (unitaryOp V)
    exact DFunLike.congr_fun hComm.eq v
  rw [hProgram]
  refine ⟨h.1, ?_⟩
  intro η _ f R₀ hf v
  obtain ⟨u, rfl⟩ := P.tune.surjective v
  let A := pullOp D.identify cut
  have hColumn (i : η) :
      ‖W (f i) (pullOp P.tune.symm A (P.tune u)) - pullOp P.tune.symm A (W (f i) (P.tune u))‖ =
        ‖W (f i) (A u) - A (W (f i) u)‖ := by
    change ‖W (f i) (P.tune (A (P.tune.symm (P.tune u)))) -
      P.tune (A (P.tune.symm (W (f i) (P.tune u))))‖ = _
    simp only [hWeyl, LinearIsometryEquiv.symm_apply_apply, ← map_sub, LinearIsometryEquiv.norm_map]
  calc
    _ = ∑ i, ‖W (f i) (A u) - A (W (f i) u)‖^2 :=
      Finset.sum_congr rfl fun i _ => congrArg (fun r : ℝ => r^2) (hColumn i)
    _ ≤ _ := by simpa only [LinearIsometryEquiv.norm_map] using h.2 f hf u

end QG.Scalar.Measurements.Stations
