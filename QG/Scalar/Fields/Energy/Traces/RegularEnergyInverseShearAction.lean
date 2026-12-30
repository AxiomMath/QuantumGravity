import QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearGraph
import QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeRotationCover

/-! The selected native action uses the taper after the registered inverse
annular shear on the full mesh amplitude, as in Volume IV. -/

noncomputable section
open Filter Set
open scoped Topology ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical QG.Canonical.BH QG.Canonical.BH.FractionSymbol
  QG.Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open ScalarModel.BH (Schedule units)

open private dilatedEnergy_inv from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 2048

/-- The low-pass taper is applied after the registered inverse shear,
and the result is expressed in the canonical energy units. -/
def regularEnergyInverseShearPrepare {s : Schedule} {j : ℕ} (S : Stage s j)
    (inverseShear : Amp → Amp) (z : Amp) : Amp :=
  toEnergy units (weightedAmp (inverseShear z) fun k => S.taper ‖k‖)

/-- The three-leg annular restriction places both the input tests and the
output shift in the taper plateau. The literal shear can then be evaluated
after tapering the input, with the complementary high frequencies deleted
only by the taper. -/
theorem regularEnergyInverseShearPrepare_annular {s : Schedule} {j : ℕ} (S : Stage s j)
    (a b : ℝ) (hBand : b ≤ s.band j / 2) (shift : Amp → Amp)
    (hShift : ∀ w k, ‖k‖ ∉ Icc a b → shift w k = 0) (z : Amp) :
    let restrict : Amp → Amp := fun w => ((fun k : Space3 => ‖k‖) ⁻¹' Icc a b).indicator w
    let taper : Amp → Amp := fun w => weightedAmp w fun k => S.taper ‖k‖
    regularEnergyInverseShearPrepare S (fun w => w - shift (restrict w)) z =
      toEnergy units (taper z - shift (restrict (taper z))) := by
  intro restrict taper
  have hone (k : Space3) (hk : ‖k‖ ∈ Icc a b) : S.taper ‖k‖ = 1 :=
    sub_eq_zero.mp (S.taperStep.2.2.2.1 _ (hk.2.trans hBand)) |>.symm
  have hInput : restrict (taper z) = restrict z := by
    funext k
    by_cases hk : ‖k‖ ∈ Icc a b
    · simp [restrict, taper, indicator_of_mem, hk, weightedAmp, hone k hk]
    · simp [restrict, indicator_of_notMem, hk]
  dsimp only [regularEnergyInverseShearPrepare]
  rw [hInput]
  apply congrArg (toEnergy units)
  funext k
  change S.taper ‖k‖ • (z k - shift (restrict z) k) =
    S.taper ‖k‖ • z k - shift (restrict z) k
  rw [smul_sub]
  by_cases hk : ‖k‖ ∈ Icc a b
  · simp only [hone k hk, one_smul]
  · rw [hShift _ k hk, smul_zero]

private def regularEnergyLowerPhase : Phase →L[ℝ] Phase :=
  scaleBase ∘L scaleBase ∘L scaleBase ∘L scaleBase

private theorem regularEnergyLowerPhase_apply {z : Amp} (hz : SmoothEnergy z) :
    regularEnergyLowerPhase (coordinates 6 z) = coordinates 2 z := by
  rw [coordinates_lower (hz 3), coordinates_lower (hz 4), coordinates_lower (hz 5),
    coordinates_lower (hz 6)]
  rfl

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- On any coherent chart registered with the selected order-six solution,
the Volume IV prepared action is smooth. The actual entrance determines
the uniqueness radius. On the chart the selected increment need only
belong to that radius and represent the original auxiliary. -/
theorem regularEnergyInverseShearAction_contDiffOn
    (A : Continuation g J) (t : ℝ) {C : ℝ}
    (hC : InverseBound (Energy.action units (A.y t) 0) (A.a t) C)
    {s : Schedule} {j : ℕ} (S : Stage s j) (inverseShear : Amp → Amp)
    {scale : ℝ} (hScale : 0 < scale) (n : ℕ) (hn : n ≠ 0)
    {d : ℝ} {B : ℕ → ℝ} (hBranch : onBranch (A.y t) (A.a t) 6 d B (A.solve t)) :
    ∃ ε > (0 : ℝ), ∀ U : Set (EuclideanSpace ℂ (Fin S.modes.d)),
      let prepare := regularEnergyInverseShearPrepare S inverseShear
      let y := fun c => dilatedEnergy scale⁻¹ (prepare (S.project (S.modes.vector c)))
      let x := fun c => coordinates 6 (y c) - coordinates 6 (A.y t)
      ContDiffOn ℝ n x U →
      (∀ c ∈ U, SmoothEnergy (y c) ∧ xNorm 6 (y c - A.y t) < d) →
      (∀ c ∈ U, x c ∈ Metric.ball 0 ε ∧ ∃ u : AuxiliarySlot → ScalarCompletion 6,
        u ∈ Metric.ball 0 ε ∧ A.solve t (y c) = phaseSixAuxiliary (A.a t) (x c,u)) →
      ContDiffOn ℝ n (regularEnergyMeshLocal S.modes S.mesh
        (fun z => Energy.action units (prepare z) 0 (dilatedSolve scale (A.solve t) (prepare z)))) U := by
  obtain ⟨ε, hε, lo, hi, hlo, hhi, lift, hLift, hReg⟩ :=
    regularEnergySelectedPhaseSixGraph A t hC n hn
  refine ⟨ε, hε, ?_⟩
  intro U prepare y x hx hOn hSmall
  have hy (c : EuclideanSpace ℂ (Fin S.modes.d)) :
      coordinates 6 (A.y t) + x c = coordinates 6 (y c) := by
    dsimp only [x]
    abel
  have hy₆ : ContDiffOn ℝ n (fun c => coordinates 6 (y c)) U :=
    (contDiffOn_const.add hx).congr fun c _ => (hy c).symm
  have hy₂ : ContDiffOn ℝ n (fun c => coordinates 2 (y c)) U :=
    (regularEnergyLowerPhase.contDiff.comp_contDiffOn hy₆).congr
      fun c hc => (regularEnergyLowerPhase_apply (hOn c hc).1).symm
  have hLiftU : ContDiffOn ℝ n (fun c => lift (x c)) U :=
    hLift.comp hx fun c hc => (hSmall c hc).1
  have hSelected (c : EuclideanSpace ℂ (Fin S.modes.d)) (hc : c ∈ U) :=
    hReg (y c) (x c) (hSmall c hc).1 (hOn c hc).1 (hy c)
      hBranch (hOn c hc).2 (hSmall c hc).2
  have hF := regularEnergyAction_contDiffOn units y (fun c => A.solve t (y c)) (U := U)
    (fun c => lift (x c)) hy₂ hLiftU
    (fun c hc => ⟨(hOn c hc).1, (hSelected c hc).1, (hSelected c hc).2.1⟩)
    hlo hhi (fun c hc => (hSelected c hc).2.2)
  refine ((contDiffOn_const (c := scale)).mul hF).congr fun c _ => ?_
  change Energy.action units (prepare (S.project (S.modes.vector c))) 0
      (dilatedAux scale (A.solve t (y c))) = scale * Energy.action units (y c) 0 (A.solve t (y c))
  rw [← action_dilated hScale]
  dsimp only [y]
  rw [dilatedEnergy_inv hScale]

end QG.Scalar.Fields
