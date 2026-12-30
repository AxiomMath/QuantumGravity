import QG.Scalar.Measurements.Stations.Readout.StationSharpRows
import QG.Scalar.Measurements.Stations.Writing.StationAppliedFixed
import QG.Scalar.Measurements.Stations.Writing.StationAppliedGroupExchange
import QG.Scalar.Measurements.Stations.Writing.StationAppliedIdle
import QG.Scalar.Measurements.Stations.Writing.StationAppliedCopies
import QG.Scalar.Measurements.Stations.Writing.StationEquipmentLabs

/-! The installed sum for the actual writer rows on the two equipment stocks. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Recognition QG.Witness QG.Canonical
open QG.Canonical.Stations QG.Canonical.StationFlags QG.Boson
open QG.ScalarModel.Stations (groupAt)
open scoped Classical InnerProductSpace Interval

namespace QG.Scalar.Measurements.Stations.StationSharpRows

set_option autoImplicit false
set_option maxHeartbeats 2600000

open QG.Scalar.Records (split_commute swapLegs)
open private stationEquipmentLab_commute from QG.Scalar.Measurements.Stations.Writing.StationEquipmentLabs
open private stationLeft_mul from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

theorem stationAppliedSum {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
    {T : PilotPlan w P N L C} {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
    {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y)
    (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis)
    {ι : Type} {Z : ι → Submodule ℂ RealFrameAmbient} [∀ i, CompleteSpace (Z i)]
    (copies : StationCopies x Z) (row : Fin k.s → ι) (hr : Function.Injective row) :
    let σ := (W β).σ
    let h := (W β).h
    let V := fun i => stationDateReturn sh sectors basis hx B.writeLab S (P.z β.val) B.scale
      (2*σ) (W β).T (groupAt k i none)
    let G := fun i => stationOrdinaryCommand B.writeLab L 0 (2*σ) h (B.writeExchange i).cut
      (fun t => (V i t).identify) True
    let H := fun i s => stationWaitedCut B.J₀ (V i (2*σ+s)) (B.writeExchange i).cut L 0 (2*σ+s)
    let Q := fun i => B.J₀.left.pull (stationLevelIndicator (ι := k.Ports) x B.writer
      (stationWriterFlagKey k) B.scale i (true,()))
    ∀ U : Fin k.s → ℝ → Unitary Y Y, (∀ i, StationSolution (fun s => B.J₀.left.pull (G i s)) 0 (U i)) →
    let U₁ := fun i s => U i (2*σ+s)
    let J := fun i v => ∫ s in -σ..σ, deriv h s • (U₁ i s).symm (H i s (U₁ i s v))
    ∀ (Δ : Fin k.s → ℝ) (v : Y.E), v ∈ B.inputs →
    let X := fun i => J i v - Δ i • (U i (3*σ)).symm (Q i (U i (3*σ) v))
    ∀ {d a : ℝ}, 0 ≤ d → 0 ≤ a →
    (∀ i, σ*‖X i‖ ≤ d ∧ ∀ u ∈ B.inputs, σ*‖⟪u,X i⟫_ℂ‖ ≤ a) →
    σ*‖∑ i, ((copies.own (row i)).install B.R).pair (X i) (copies.own (row i)).z‖ ≤
      Real.sqrt k.s * d + (k.s:ℝ) * a := by
  intro σ h V G H Q U hSolution U₁ J Δ v hv X d a hd ha hLocal
  obtain ⟨P₀, hP₀, hComm₀, hWord, hRange, hOff⟩ := stationAppliedGroupExchange k B.writer
  let ground := stationEquipmentBasis A.layout.Ports A.layout.Keys (StationRows.Group k A.layout.rows)
    (StationReaderSlot T.records) ((0, fun _ => true), B.reader.nominal)
  let reader := outer ground ground
  let groundLift := B.R.right.pull (B.U.left.pull (B.X.right.pull reader))
  let P₁ (j : Fin k.s) := B.U.left.pull (B.X.left.pull (P₀ j) * B.X.right.pull reader)
  obtain ⟨hP₁, hComm₁, hTests⟩ :=
    stationAppliedIdle k B.writer.nominal B.reader.nominal B.X B.U P₀ hP₀ hComm₀ hWord hRange
  obtain ⟨hTest, hTestBack⟩ := hTests x B.R
  have hGround (F : Op B.writeLab.H) : Commute (B.J₀.left.pull F) groundLift := by
    apply stationEquipmentLab_commute x.o (Cutoffs.vacuumNorm x.D) B.writeLab.split B.J₀ F
    · intro F₀
      rw [← B.field₀]
      exact (split_commute B.R F₀ (B.U.left.pull (B.X.right.pull reader))).symm
    · intro F₀
      rw [← B.equip₀]
      exact stationPrefixIdle_commute (swapLegs B.R)
        (stationPrefixIdle_commute B.U (split_commute B.X F₀ reader).symm)
  have hPull (j : Fin k.s) :
      B.R.right.pull (P₁ j) = B.J₀.left.pull (B.writeLab.split.right.pull (P₀ j)) * groundLift := by
    change (swapLegs B.R).left.pull
      (B.U.left.pull (B.X.left.pull (P₀ j) * B.X.right.pull reader)) = _
    rw [← stationLeft_mul B.U, ← stationLeft_mul (swapLegs B.R)]
    change B.R.right.pull (B.U.left.pull (B.X.left.pull (P₀ j))) * groundLift = _
    rw [B.equip₀]
  have hFix (i j : Fin k.s) (hij : i ≠ j) : B.R.right.pull (P₁ j) (X i) = X i := by
    obtain ⟨_, hCut, hLevel, hBattery⟩ := hOff B.scale (B.writeExchange i) j hij
    have hvj : B.R.right.pull (P₁ j) v = v := hTest v hv j
    rw [hPull j] at hvj ⊢
    exact (stationAppliedFixed (S := S) k B.writer (P.z β.val) B.scale sh sectors basis hx
      B.J₀ (B.writeExchange i) σ h (P₀ j) groundLift hCut hLevel hBattery hGround
      (U i) (hSolution i)).2 (Δ i) v hvj
  have hσ : 0 ≤ σ := (W β).length.2.2.1.1.le
  have hScaledFix (i j : Fin k.s) (hij : i ≠ j) :
      B.R.right.pull (P₁ j) (σ • X i) = σ • X i := by
    rw [ContinuousLinearMap.map_smul_of_tower, hFix i j hij]
  have hScaled (i : Fin k.s) : ‖σ • X i‖ ≤ d ∧
      ∀ u : B.rest.E, ‖u‖ ≤ 1 → (∀ j, P₁ j u = u) →
        ‖⟪B.R.pair x.o u, σ • X i⟫_ℂ‖ ≤ a := by
    refine ⟨?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ]
      exact (hLocal i).1
    · intro u hu hFixed
      rw [← Complex.coe_smul, inner_smul_right, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hσ]
      exact (hLocal i).2 _ (hTestBack u hu hFixed)
  have hBound := copies.applied B.R row hr P₁ (fun i => σ • X i) hd ha
    hP₁ hComm₁ hScaledFix hScaled
  have hPair (i : Fin k.s) :
      ((copies.own (row i)).install B.R).pair (σ • X i) (copies.own (row i)).z =
        σ • ((copies.own (row i)).install B.R).pair (X i) (copies.own (row i)).z :=
    (pairWith ((copies.own (row i)).install B.R) (copies.own (row i)).z).map_smul_of_tower σ _
  simp_rw [hPair] at hBound
  rw [← Finset.smul_sum, norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ, Fintype.card_fin] at hBound
  exact hBound

end QG.Scalar.Measurements.Stations.StationSharpRows
