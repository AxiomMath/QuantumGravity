import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadHitPaths
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadMiddleColumns
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadMiddlePrice
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadSmoothColumns
import QG.Scalar.Integration.Operations.RegisteredSubtractionWindow
import QG.Scalar.Scattering.UpperClock.Calibration.PaidTrialMesh

/-! Bounded operators for the position test on the two middle rows. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Witness Boson Fields Scattering Recognition QG.Spectral
open QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows Bump)
open QG.Scalar.Integration.RegisteredSplitting

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Scalar.Integration.RegisteredSubtraction (middle middle_project middle_visible subtractionWindow)
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense
open private radialDyad_pos radialDyad_tendsto from QG.Scalar.Integration.Operations.DyadicClockMesh

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W}

/-- On the global branch insert the finite smooth correction. This is the
actual middle row once the exterior carrier tests pass. -/
def broadPositionRow (Y : NewtonRows Z visible Ec δ a) (t b : Bool) (j n : ℕ) :
    Op completedHilbert :=
  let stage := fun l => W.stage (r l)
  let M := middle c visible stage j
  middleRow c visible stage (Y.K b) (Y.A false b) j n +
    (if t then M * broadSmoothDifference Y b j * M else 0)

private theorem broad_position_bound (c : Constants) {T : Op completedHilbert}
    {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ m v, finiteCount (base c) m v → ‖T v‖ ≤ A * ‖v‖) : ‖T‖ ≤ A := by
  refine T.opNorm_le_bound hA fun v => ?_
  have hQ : Tendsto (fun n => newtonHitQ n v) atTop (𝓝 v) :=
    spectrum_Iic_tendsto (base c).F.number v
  exact le_of_tendsto_of_tendsto (((T.continuous.tendsto v).comp hQ).norm)
    (tendsto_const_nhds.mul hQ.norm) (Eventually.of_forall fun n => h n _ (newtonHitQ_count c n v))

/-- One bounded extension for each row works for all total counts.
The only occupation loss is one selected leg on a reducing annulus. -/
theorem broad_position_rows (c : Constants) (C : WickVertexCubeFamily N) :
    ∀ᶠ j₀ in atTop, ∀ {W : Windows} {η : ℝ} (Z : Choice c C 25 η j₀ W)
      {visible : ℕ} {Ec δ a : ℝ} (Y : NewtonRows Z visible Ec δ a),
      0 < δ → 0 < a → TrialOnsets W →
    ∀ᶠ j in atTop, ∀ t b : Bool, ∃ T : Op completedHilbert,
      ‖T‖ ≤ (r j)^29 ∧
      (∀ m v, finiteCount (base c) m v → broadPositionRow Y t b j m v = T v) ∧
      ∀ {U : Set Space3}, U ⊆ nearBand c j → BroadReducing Z.window b U →
      ∀ {ι : Type} {X : ι → Op completedHilbert},
        BroadColumns U (nearBand_measurable c j) (broadHitCount j) 16 X →
        BroadColumns U (nearBand_measurable c j) (broadHitCount j) 15 (fun i => T * X i) := by
  filter_upwards [broad_middle_columns c C, broad_middle_operator_price c C,
    broad_smooth_columns c C, broad_smooth_difference_price c C] with j₀ rows raw smooth price
  intro W η Z visible Ec δ a Y hδ ha hW
  let stage := fun l => W.stage (r l)
  filter_upwards [rows Z Y stage, raw Z Y stage, price Z Y, broad_hit_cut c,
    subtractionWindow W hW.step, eventually_ge_atTop 28,
    radialDyad_tendsto.eventually_ge_atTop (2 : ℝ)] with j rows raw price cut sel hj hLarge
  intro t b
  let M := middle c visible stage j
  have hSel := middle_visible c visible stage j (sel c visible)
  obtain ⟨T,hT,hColumns⟩ := rows hSel cut.2.2 b
  let A := M * broadSmoothDifference Y b j * M
  let B := if t then A else 0
  have hProj := middle_project c visible stage j
  have hM : ‖M‖ ≤ 1 := (show IsStarProjection M from ⟨hProj.2,hProj.1⟩).norm_le
  have hT' : ‖T‖ ≤ (r j)^28 := by
    apply broad_position_bound c (by positivity [radialDyad_pos j])
    intro m v hv
    rw [← hT m v hv]
    exact raw hSel b m v hv
  have hB : ‖B‖ ≤ (r j)^28 := by
    dsimp only [B]
    split
    · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hM).trans
        ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hM).trans (price b))))
    · rw [norm_zero]
      positivity [radialDyad_pos j]
  refine ⟨T+B,?_,?_,?_⟩
  · calc
      _ ≤ (r j)^28 + (r j)^28 := (norm_add_le _ _).trans (add_le_add hT' hB)
      _ ≤ r j * (r j)^28 := by
        rw [← two_mul]
        exact mul_le_mul_of_nonneg_right hLarge (by positivity [radialDyad_pos j])
      _ = _ := by ring
  · intro m v hv
    exact congrArg (· + B v) (hT m v hv)
  intro U hU hReg ι X hX
  have hRaw := hColumns hU hReg hX
  have hI (l : ℕ) (hl : l ∈ Finset.Icc (j-7) (j+4)) : (r j)^3 ≤ (r l)^4 := by
    have := (Finset.mem_Icc.mp hl).1
    unfold r
    rw [← pow_mul,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  cases t
  · simpa only [B,Bool.false_eq_true,ite_false,add_zero] using hRaw
  · have hIn := hX.middle hU visible stage hI hSel
    have hOut := (smooth Z Y hδ ha cut.2.2 hU hReg hIn).middle hU visible stage hI hSel
    simpa only [B,ite_true,A,M,add_mul,mul_assoc] using hRaw.add hOut

end QG.Scalar.Dynamics.Radiation
