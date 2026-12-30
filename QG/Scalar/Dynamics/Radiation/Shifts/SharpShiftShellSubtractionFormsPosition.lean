import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionFormsShell
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionActiveBands
import QG.Scalar.Fields.Newton.Profiles.NewtonColourInterior
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPositionTransfer

/-! Outside-energy estimates for the actual nearby test. -/

noncomputable section

open MeasureTheory Set
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredNearby (nearTest nearTest_position)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries (nearBand)
open QG.Canonical.RadialDelay (Bump)

namespace QG.Scalar.Dynamics.Radiation

open private impulseActiveObservable impulseActiveWeight impulseActiveWeight_measurable
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalGraph
open private positionEnergy_ignores from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPositionTransfer
open private active_total_cut_commute from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionFormsAdditive
open private shell_compressed_active_form from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionFormsShell

set_option autoImplicit false

private theorem active_position_event {c : Constants} {V : Set Space3} (hV : MeasurableSet V)
    (g : Bump) (dist : ℕ → ℝ) (j : ℕ) (hNear : nearBand c j ⊆ V)
    {s : Set ℝ} (hs : MeasurableSet s) :
    Commute (nearTest c g dist j) ((impulseActiveEnergy completedSectors c.hbar hV.compl).P s) := by
  let w := impulseActiveWeight c.hbar Vᶜ
  let hw := impulseActiveWeight_measurable c.hbar hV.compl
  let O := positionEnergyObs w hw
  let L := impulseActiveObservable c.hbar hV.compl
  have hIgnores : O.ignoresActive (nearBand c j) :=
    positionEnergy_ignores hw (fun _ hk => indicator_of_notMem (notMem_compl_iff.mpr (hNear hk)) _)
  have hEq : (O.spectral completedSectors).P s = (L.spectral completedSectors).P s := by
    apply ContinuousLinearMap.ext
    intro v
    apply completedSectors.ext
    intro n
    filter_upwards [O.event completedSectors s hs v n,
      L.spectral_event completedSectors s hs n v] with k hO hL
    funext a
    rw [hL]
    have hh := hO a
    change completedSectors.wave n ((O.spectral completedSectors).P s v) k a =
      (if O.value k a ∈ s then completedSectors.wave n v k a else 0) at hh
    rw [hh, show O.value k a = L.value n k from rfl]
    split_ifs <;> rfl
  change Commute (nearTest c g dist j) ((L.spectral completedSectors).P s)
  rw [← hEq]
  exact (shell_subtraction_near_event g dist j O hIgnores hs).symm

set_option maxHeartbeats 850000 in
/-- The compressed nearby test has a relative capped-power commutator
at its actual total-energy width, uniformly in the outside cap and
with arbitrary spectator energy. -/
theorem shell_subtraction_power_near_test {c : Constants} (g : Bump) (dist : ℕ → ℝ)
    {first j : ℕ} (hj : first ≤ j)
    {V : Set Space3} (hV : MeasurableSet V) (hNear : nearBand c j ⊆ V)
    {w : ℝ} (hw : 0 < w) (hSmall : 4*w ≤ 1)
    (hTransfer : NewtonPositionTransfer c j (nearTest c g dist j) w)
    (b : ℝ) (m : ℕ) (v : completedHilbert.E) :
    let E : Spectrum completedHilbert := (base c).F.energy
    let Q := E.P (Icc 0 (64*(c.mass*r j)))
    let T := Q * nearTest c g dist j * Q
    let X := impulseActiveEnergy completedSectors c.hbar hV
    let W := X.bounded (shellSubtractionWeight b m)
    ‖W (T v) - T (W v)‖ ≤ (24 * (m : ℝ) * w * 2^(m+1)) * ‖W v‖ := by
  intro E Q T X W
  let D := 64*(c.mass*r j)
  let P := E.P (Iic D)
  let J := ContinuousLinearMap.id ℂ completedHilbert.E
  let price := 24 * (m : ℝ) * w * 2^(m+1)
  have hPQ : P * Q = Q := by
    change E.P (Iic D) * E.P (Icc 0 D) = _
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Icc, inter_eq_right.mpr Icc_subset_Iic_self]
  have hQP : Q * P = Q := by
    change E.P (Icc 0 D) * E.P (Iic D) = _
    rw [← E.inter _ _ measurableSet_Icc measurableSet_Iic, inter_eq_left.mpr Icc_subset_Iic_self]
  have hQ : P * T * P = T := by
    change P * (Q * nearTest c g dist j * Q) * P = _
    simp only [← mul_assoc, hPQ, mul_assoc _ Q P, hQP]
    rfl
  have hSpec {s : Set ℝ} (hs : MeasurableSet s) :
      Commute T ((impulseActiveEnergy completedSectors c.hbar hV.compl).P s) :=
    let h := (active_total_cut_commute completedSectors c.hbar hV.compl hs
      (measurableSet_Icc (a := 0) (b := D))).symm
    (h.mul_left (active_position_event hV g dist j hNear hs)).mul_left h
  have hAct {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t)
      (hSep : ∀ x ∈ s, ∀ y ∈ t, 2*w ≤ |x-y|) :
      (X.P s).comp (T.comp (X.P t)) = 0 :=
    shell_subtraction_active_transfer completedSectors c.quantum.le hV T hw hQ hSpec
      (fun hs ht h => hTransfer hs ht h) hs ht hSep
  have hT : ‖T‖ ≤ 1 :=
    (newton_colour_position_bound (nearTest_position c g dist first) hj).1
  have hForm (x y : completedHilbert.E) : ‖⟪x,T y⟫_ℂ‖ ≤ 1 * (‖J x‖ * ‖J y‖) := by
    simp only [J, ContinuousLinearMap.id_apply, one_mul]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (by simpa only [one_mul] using T.le_of_opNorm_le hT y) (norm_nonneg _))
  have hHalf {s : Set ℝ} (_ : MeasurableSet s) {z : ℝ} (hz : 0 ≤ z)
      (_ : s ⊆ Iic z) (u : completedHilbert.E) (_ : X.P s u = u) :
      ‖J u‖ ≤ Real.sqrt (1*(1+z)) * ‖J u‖ := by
    refine le_trans (le_of_eq (one_mul _).symm) (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact Real.one_le_sqrt.mpr (by linarith)
  let z := W (T v) - T (W v)
  have hPair := shell_subtraction_power_band X T J J (show 0 < 2*w by positivity)
    (by linarith only [hSmall]) zero_le_one zero_le_one hForm
    (shell_compressed_active_form completedSectors c.quantum.le hV T D hQ) hAct
    (fun _ _ => rfl) (fun _ _ => rfl) hHalf b m z v
  have hNorm : ‖z‖^2 ≤ (price * ‖W v‖) * ‖z‖ := by
    change ‖⟪z,z⟫_ℂ‖ ≤ _ at hPair
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at hPair
    refine hPair.trans_eq ?_
    dsimp [price, J]
    ring
  by_cases hz : z = 0
  · change ‖z‖ ≤ price * ‖W v‖
    rw [hz, norm_zero]
    positivity
  · rw [pow_two] at hNorm
    exact (mul_le_mul_iff_of_pos_right (norm_pos_iff.mpr hz)).mp hNorm

end QG.Scalar.Dynamics.Radiation
