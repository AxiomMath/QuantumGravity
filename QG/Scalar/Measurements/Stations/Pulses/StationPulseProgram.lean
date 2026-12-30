import QG.Scalar.Measurements.Stations.Pulses.StationPulseCut
import QG.Scalar.Measurements.Stations.Writing.StationCopyProgram

/-! Transport the pulse cut through the physical flag tune. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness
open QG.Canonical.StationFlags

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x}
  {ι Key : Type} {lab : Apparatus x} {T : OscFrame w ι}
  {R : Columns lab.equipment (StationNumberLabel ι Key)}
  {I : Finset ι} {key : Key} {F : Unitary lab.H lab.H}
  {G : ℝ → AxisIndex ↥I → Amp}

/-- The programmed cut is a compression of the returned involution by the
same number projection, also after the idle lift. -/
theorem stationPulseProgram (D : Return lab T I G) (hF : Sharp lab T R I key F)
    (cap : ℕ) {A B : Op lab.H}
    (ha : ∀ a b y u v, let z := lab.split.pair (T.V a u) (R.V (b,y) v)
      A z = if (∑ j ∈ I, a j) ≤ cap ∧ (∑ j ∈ I, b j) ≤ cap then F z else 0)
    {L : ℝ} {flag : Flag lab R key L} (P : ProgramFlip lab R flag F A B)
    (W : Unitary lab.H lab.H) {K Y : Hilbert} (J : Split lab.H K Y) :
    let Q := lab.split.right.pull (stationColumnProjection R {b | (∑ j ∈ I, b.1 j) ≤ cap})
    let E := J.left.pull Q
    let U := (W.trans (stationPrefixReturned D (stationProgrammedSharp P))).trans W.symm
    let V := stationPrefixIdleLift J U
    let Z := J.left.pull (pullOp W (pullOp D.identify B))
    pullOp W Q = Q → (∀ v, V (V v) = v) ∧ Z = E * unitaryOp V * E ∧
      ∀ v, ‖Z v - V v‖ ≤ ‖E v - v‖ + ‖E (V v) - V v‖ := by
  classical
  intro Q E U V Z hW
  let S : Set (StationNumberLabel ι Key) := {b | (∑ j ∈ I, b.1 j) ≤ cap}
  let W' := W.trans P.tune.symm
  have hColumn (a : x.H.E) (b : StationNumberLabel ι Key) (v : R.rem.E) :
      Q (lab.split.pair a (R.V b v)) = if b ∈ S then lab.split.pair a (R.V b v) else 0 := by
    change lab.split.right.pull (stationColumnProjection R S) _ = _
    rw [lab.split.second, stationColumnProjection_apply]
    split
    · rfl
    · exact (pairWith (QG.Scalar.Records.swapLegs lab.split) a).map_zero
  have hComm : Commute (unitaryOp P.tune) Q := by
    obtain ⟨ρ, hρ⟩ := P.onColumns
    apply onTotal (stationPairColumn_total lab.split T.toColumns R)
    rintro ⟨⟨a,b,y⟩,u,v⟩
    change P.tune (Q (lab.split.pair (T.V a u) (R.V (b,y) v))) =
      Q (P.tune (lab.split.pair (T.V a u) (R.V (b,y) v)))
    rw [hColumn, hρ, hColumn]
    split_ifs
    · exact hρ _ _ _ _
    · exact P.tune.map_zero
  have hCut : pullOp P.tune.symm Q = Q := by
    apply ContinuousLinearMap.ext
    intro v
    have hv := DFunLike.congr_fun hComm.eq (P.tune.symm v)
    change P.tune (Q (P.tune.symm v)) = Q (P.tune (P.tune.symm v)) at hv
    exact hv.trans (congrArg Q (P.tune.apply_symm_apply v))
  have hPull (C : Op lab.H) : pullOp W' C = pullOp W (pullOp P.tune.symm C) := by
    apply ContinuousLinearMap.ext
    intro v
    rfl
  have hW' : pullOp W' Q = Q := by rw [hPull, hCut, hW]

  have hIdentify (v : lab.H.E) : D.identify (P.tune v) = P.tune (D.identify v) := by
    have hFixed : pullOp D.identify (unitaryOp P.tune) = unitaryOp P.tune := by
      rw [stationCopyTune P, D.equipment]
    have hv := DFunLike.congr_fun hFixed v
    change D.identify.symm (P.tune (D.identify v)) = P.tune v at hv
    exact (D.identify.symm_apply_eq.mp hv).symm
  have hReturn (C : Op lab.H) :
      pullOp P.tune.symm (pullOp D.identify C) = pullOp D.identify (pullOp P.tune.symm C) := by
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨u, rfl⟩ := P.tune.surjective v
    change P.tune (D.identify.symm (C (D.identify (P.tune.symm (P.tune u))))) =
      D.identify.symm (P.tune (C (P.tune.symm (D.identify (P.tune u)))))
    simp only [hIdentify, LinearIsometryEquiv.symm_apply_apply]
    apply D.identify.injective
    simp only [hIdentify, LinearIsometryEquiv.apply_symm_apply]
  have hProgram (C : Op lab.H) :
      pullOp W' (pullOp D.identify C) = pullOp W (pullOp D.identify (pullOp P.tune.symm C)) := by
    rw [hPull, hReturn]
  have hU : (W'.trans (stationPrefixReturned D F)).trans W'.symm = U := by
    apply LinearIsometryEquiv.ext
    intro v
    exact DFunLike.congr_fun (hProgram (unitaryOp F)) v
  have hZ : J.left.pull (pullOp W' (pullOp D.identify A)) = Z := by
    exact congrArg J.left.pull ((hProgram A).trans
      (congrArg (fun C => pullOp W (pullOp D.identify C)) P.cutLaw.symm))
  have h := stationPulseCut D hF cap A ha W' J hW'
  rw [hU, hZ] at h
  exact h

end QG.Scalar.Measurements.Stations
