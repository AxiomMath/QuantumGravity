import QG.Scalar.Measurements.Stations.Writing.StationAppliedWriterIntegral
import QG.Scalar.Measurements.Stations.Writing.StationAppliedUniform
import QG.Scalar.Measurements.Stations.Writing.StationAppliedIntegral
import QG.Scalar.Measurements.Stations.Writing.StationAppliedFlag
import QG.Scalar.Measurements.Stations.Writing.PulseEnvelope

/-! The common writer work bound from the installed isolated writer defects. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open MeasureTheory QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Recognition QG.Witness QG.Canonical
open QG.Canonical.Stations QG.Canonical.StationFlags QG.Boson
open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors)
open scoped Classical InnerProductSpace Interval

set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
    {T : PilotPlan w P N L C}

namespace StationSharpRows

variable {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
    {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y)
variable (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis)
def writerDefect (V : ℝ → Unitary Y Y) (v : Y.E) :=
  let σ := (W β).σ
  (∫ s in -σ..σ, deriv (W β).h s • pullOp (V (2*σ+s))
    (∑ i, B.movingCut sh sectors basis hx i s) v) -
      pullOp (V (3*σ)) (∑ i, B.drop i • B.charge i) v
/-- Compare the common pulse work with the installed sum and charge the endpoint. -/
theorem writerWork {Φ : Geometry.EinsteinFlow c} (hΦ : QG.Scalar.Integration.PilotBounds Φ e S)
    {ι : Type} {Z : ι → Submodule ℂ RealFrameAmbient} [∀ i, CompleteSpace (Z i)]
    (copies : StationCopies x Z) (row : Fin k.s → ι) (hr : Function.Injective row)
    (U : Fin k.s → ℝ → Unitary Y Y)
    (hu : ∀ i, StationSolution (B.writeDrive sh sectors basis hx i) 0 (U i))
    (V : ℝ → Unitary Y Y)
    (hv : StationSolution (fun t => ∑ i, B.writeDrive sh sectors basis hx i t) 0 V)
    {M R D₀ δ η E₀ : ℝ} (hM : 1 ≤ M) (hD : 0 ≤ D₀) (hη : 0 ≤ η)
    (hp : StationPulseBounds (W β).h (W β).σ M)
    (hd : ∀ i, (W β).σ*|B.drop i| ≤ M)
    (ha : ∀ i t, (B.writeDrive sh sectors basis hx i t).adjoint = -B.writeDrive sh sectors basis hx i t)
    (hb : ∀ i t, ‖B.writeDrive sh sectors basis hx i t‖ ≤ M/(W β).σ*2)
    (hprefix : ∀ t ∈ Set.Icc 0 (3*(W β).σ),
      StationWeylCost (originalSectors x) B.R (unitaryOp (V t)) R ∧
      StationColumnChange x B.R ((copies.common.install B.R).left.pull (unitaryOp (V t)))
        (Finset.univ.toList.map (fun i => ((copies.own (row i)).install B.R).left.pull
          (unitaryOp (U i t)))).prod δ)
    (hm : ∀ s ∈ Set.Icc (-(W β).σ) (W β).σ, ∀ i,
      let H := B.movingCut sh sectors basis hx i s
      ‖H‖ ≤ 1 ∧ StationWeylCost (originalSectors x) B.R H D₀ ∧
      StationColumnChange x B.R ((copies.common.install B.R).left.pull H)
        (((copies.own (row i)).install B.R).left.pull H) η) (v : Y.E) (hv₀ : v ∈ B.inputs) :
    let σ := (W β).σ
    let X := fun i => (∫ s in -σ..σ, deriv (W β).h s •
        pullOp (U i (2*σ+s)) (B.movingCut sh sectors basis hx i s) v) -
      B.drop i • pullOp (U i (3*σ)) (B.charge i) v
    σ*‖∑ i, ((copies.own (row i)).install B.R).pair (X i) (copies.own (row i)).z‖ ≤ E₀ →
    σ*‖B.writerDefect sh sectors basis hx V v‖ ≤
      E₀ + 2*M*stationWorkError k.s R D₀ δ η := by
  intro σ X hX
  obtain ⟨z, hz, rfl⟩ := B.input_vacuum hv₀
  let v := B.R.pair x.o z
  let G := B.writeDrive sh sectors basis hx
  let H := B.movingCut sh sectors basis hx
  let Q (i : Fin k.s) : Op Y := B.drop i • B.charge i
  let scale := M/σ
  let err := stationWorkError k.s R D₀ δ η
  have hs : 0 < σ := (W β).length.2.2.1.1
  have hScale : 0 ≤ scale := div_nonneg (zero_le_one.trans hM) hs.le
  have hTime : -σ ≤ σ := by linarith only [hs]
  have hApart := B.writerApart sh sectors basis hx
  have hGeneratorApart (i j : Fin k.s) (hij : i ≠ j) (s t : ℝ) :
      StationEquipmentApart B.R (G i s) (G j t) := (hApart i j hij s).1 t
  have hMovingApart (r : ℝ) (i j : Fin k.s) (hij : i ≠ j) (s : ℝ) :
      StationEquipmentApart B.R (G i s) (H j r) := by
    have h : StationEquipmentApart B.R (G i s) ((1:ℝ) • H j r) :=
      (hApart i j hij s).2.2.1 r 1
    rwa [one_smul] at h
  have hChargeApart (i j : Fin k.s) (hij : i ≠ j) (s : ℝ) :
      StationEquipmentApart B.R (G i s) (Q j) := (hApart i j hij s).2.2.2 (B.drop j)
  have hMoving (s : ℝ) (hs' : s ∈ Set.Icc (-σ) σ) :
      StationColumnChange x B.R ((copies.common.install B.R).left.pull
        (pullOp (V (2*σ+s)) (∑ i, H i s)))
        (stationCopyDrive B.R (copies.own ∘ row) (fun i => pullOp (U i (2*σ+s)) (H i s))) err := by
    have ht : 2*σ+s ∈ Set.Icc 0 (3*σ) :=
      ⟨by linarith only [hs'.1, hs], by linarith only [hs'.2]⟩
    have hTest (i : Fin k.s) :
        ‖H i s‖ ≤ (1:ℝ) ∧ StationWeylCost (originalSectors x) B.R (H i s) (1*D₀) ∧
        StationColumnChange x B.R ((copies.common.install B.R).left.pull (H i s))
          (((copies.own (row i)).install B.R).left.pull (H i s)) (1*η) := by
      simpa only [one_mul] using hm s hs' i
    simpa only [one_mul, Fintype.card_fin] using copies.workUniform B.R row hr G
      (fun _ => scale*2) 0 ha hb hGeneratorApart U hu (fun i => H i s) (hMovingApart s)
      (2*σ+s) (V (2*σ+s)) (hprefix _ ht).1 (hprefix _ ht).2 hTest
  let q (i : Fin k.s) : Op B.rest :=
    B.U.left.pull (B.X.left.pull ((stationBatteryFlagSplit (stationWriterFlagKey k) i).left.pull
      (StationFlags.pointer (ket (true, ())))))
  have hCharge (i : Fin k.s) : B.charge i = B.R.right.pull (q i) := (B.equip₀ _).symm
  have hQ (i : Fin k.s) : Q i = B.R.right.pull (B.drop i • q i) := by
    change B.drop i • B.charge i = _
    rw [hCharge, ContinuousLinearMap.map_smul_of_tower]
  have hChargeTest (i : Fin k.s) :
      ‖Q i‖ ≤ scale ∧ StationWeylCost (originalSectors x) B.R (Q i) (scale*D₀) ∧
      StationColumnChange x B.R ((copies.common.install B.R).left.pull (Q i))
        (((copies.own (row i)).install B.R).left.pull (Q i)) (scale*η) := by
    have hNorm : ‖B.charge i‖ ≤ 1 :=
      (stationAppliedFlag (x := x) (w := w) (k := k) B.scale B.writer B.reader
        B.X B.U B.R B.J₀ B.equip₀ (B.writeExchange i) 0 (2*σ) (B.writerReturn i)).1
    refine ⟨?_, ?_, ?_⟩
    · change ‖B.drop i • B.charge i‖ ≤ scale
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) hNorm).trans
        ((le_div_iff₀ hs).mpr (by simpa only [mul_comm] using hd i))
    · rw [hQ]
      exact (StationWeylCost.equipment _ _ _).mono (mul_nonneg hScale hD)
    · have hFixed (copy : StationCopy x) : (copy.install B.R).left.pull (Q i) = Q i := by
        rw [hQ, copy.equipment]
      rw [hFixed copies.common, hFixed (copies.own (row i))]
      exact (StationColumnChange.of_eq x B.R (Q i)).mono (mul_nonneg hScale hη)
  have hEndpoint :
      StationColumnChange x B.R ((copies.common.install B.R).left.pull
        (pullOp (V (3*σ)) (∑ i, Q i)))
        (stationCopyDrive B.R (copies.own ∘ row) (fun i => pullOp (U i (3*σ)) (Q i)))
        (scale*err) := by
    have ht : 3*σ ∈ Set.Icc 0 (3*σ) := ⟨mul_nonneg (by norm_num) hs.le, le_rfl⟩
    simpa only [Fintype.card_fin] using copies.workUniform B.R row hr G (fun _ => scale*2) 0
      ha hb hGeneratorApart U hu Q hChargeApart (3*σ) (V (3*σ))
      (hprefix _ ht).1 (hprefix _ ht).2 hChargeTest
  have hIntegrable := B.writerIntegral sh sectors basis hx hΦ U hu V hv v
  have hBound := copies.workIntegral B.R row
    (fun s => pullOp (V (2*σ+s)) (∑ i, H i s)) (pullOp (V (3*σ)) (∑ i, Q i))
    (fun i s => pullOp (U i (2*σ+s)) (H i s)) (fun i => pullOp (U i (3*σ)) (Q i))
    (deriv (W β).h) (stationPulse_deriv_integrable (W β).length.2.2.1) hp.2
    hTime hMoving hEndpoint z hz hIntegrable.1 hIntegrable.2
  have hPull (i : Fin k.s) (u : Y.E) : pullOp (U i (3*σ)) (Q i) u =
      B.drop i • pullOp (U i (3*σ)) (B.charge i) u := by
    simp only [Q, pullOp, mul_apply_eq_comp, smul_apply, ContinuousLinearMap.map_smul_of_tower]
  dsimp only at hBound
  simp_rw [hPull] at hBound
  let copied : Y.E := ∑ i, ((copies.own (row i)).install B.R).pair (X i) (copies.own (row i)).z
  change ‖B.writerDefect sh sectors basis hx V v‖ ≤ ‖copied‖ + (scale*err + scale*err) at hBound
  have hCancel : σ*scale = M := by
    change σ*(M/σ) = M
    rw [mul_comm, div_mul_cancel₀ _ hs.ne']
  calc
    _ ≤ σ * (‖copied‖ + (scale*err + scale*err)) := mul_le_mul_of_nonneg_left hBound hs.le
    _ = σ*‖copied‖ + 2*M*err := by
      simp only [mul_add, ← mul_assoc, hCancel]
      ring
    _ ≤ E₀ + 2*M*err := add_le_add hX le_rfl

end StationSharpRows

end QG.Scalar.Measurements.Stations
