import QG.Scalar.Integration.Experiments.RegisteredNewtonRows
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadShellColumns
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadMiddleMask
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadShellPrice
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadSmooth

/-! The finite smooth correction preserves selected occupation on the
physical energy window, with one occupation loss per dated shell. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Canonical.RadialDelay QG.Spectral
open QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Scalar.Integration.RegisteredSplitting (Choice ramp profile profile_spec profile_edges)
open Scattering.RadialRegistration (base)
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private radialDyad_pos radialDyad_one_le radialDyad_tendsto
  from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

/-- The retained shells with their smooth multipliers on both sides,
minus the same unmasked shells on the middle energy window. -/
def broadSmoothDifference
    {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W}
    (Y : NewtonRows Z visible Ec δ a) (b : Bool) (j : ℕ) : Op completedHilbert :=
  let D := c.mass * (16 * r j)
  let I := (Finset.range (21 * j)).filter (newtonRawKeep Z.window.d b j)
  let F i := newtonGlobalSmooth c δ a (r j) (r (Z.window.d + i)) (Z.window.J i)
  let S := Z.window.datedShell completedSectors (Y.U D)
  (∑ i ∈ I, F i * S i * F i) - ∑ i ∈ I, S i

/-- Both smooth multipliers preserve the energy cut and the selected
columns. Only the dated shell uses one additional selected particle. -/
theorem broad_smooth_columns {N : ℕ} (c : Constants) (C : WickVertexCubeFamily N) :
    ∀ᶠ j₀ : ℕ in atTop, ∀ {W : Windows} {η : ℝ} (Z : Choice c C 25 η j₀ W)
      {visible : ℕ} {Ec δ a : ℝ} (Y : NewtonRows Z visible Ec δ a), 0 < δ → 0 < a →
      ∀ {j n : ℕ}, broadBandQ (nearBand_measurable c j) n *
          broadEnergyCut c (c.mass * (16 * r j)) = broadEnergyCut c (c.mass * (16 * r j)) →
      ∀ {b : Bool} {U : Set Space3}, U ⊆ nearBand c j → BroadReducing Z.window b U →
      ∀ {ι : Type} {k : ℕ} {X : ι → Op completedHilbert},
        BroadColumns U (nearBand_measurable c j) n (k + 1) X →
        BroadColumns U (nearBand_measurable c j) n k (fun t => broadSmoothDifference Y b j * X t) := by
  filter_upwards [broad_shell_columns c C] with j₀ hShell
  intro W η Z visible Ec δ a Y hδ ha j n hBand b U hU hReducing ι k X hX
  let D := c.mass * (16 * r j)
  let Q := broadEnergyCut c D
  let I := (Finset.range (21 * j)).filter (newtonRawKeep Z.window.d b j)
  let F i := newtonGlobalSmooth c δ a (r j) (r (Z.window.d + i)) (Z.window.J i)
  let S := Z.window.datedShell completedSectors (Y.U D)
  have hD : 0 < D := mul_pos (mass_pos c) (by positivity [radialDyad_pos j])
  have hQ : Q * Q = Q := by
    let E : Spectrum completedHilbert := (base c).F.energy
    change E.P (Iic D) * E.P (Iic D) = E.P (Iic D)
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hSQ (i : ℕ) : Q * S i * Q = S i := by
    let w := Z.window
    let s := r (w.d + i)
    rw [mul_assoc]
    exact wickVertexDyadic_projectedWindowCompatibility C c (ramp c) (profile c) s
      (wickVertexDyadicStageLength (w.J i)) (w.I i) completedSectors
      (w.cap i) (w.F i) (w.C₁ / s) (w.C₂ / s ^ 2) le_rfl (Y.U D i) (Y.U D i)
      (Y.windows D hD.le i) (Y.windows D hD.le i)
  have hLeft (i : ℕ) : Q * S i = S i := calc
    Q * S i = Q * (Q * S i * Q) := congrArg (Q * ·) (hSQ i).symm
    _ = Q * S i * Q := by rw [← mul_assoc Q (Q * S i) Q, ← mul_assoc Q Q, hQ]
    _ = S i := hSQ i
  have hRight (i : ℕ) : S i * Q = S i := calc
    S i * Q = (Q * S i * Q) * Q := congrArg (· * Q) (hSQ i).symm
    _ = Q * S i * Q := by rw [mul_assoc (Q * S i), hQ]
    _ = S i := hSQ i
  have hSX (i : ℕ) (hi : i ∈ I) : BroadColumns U (nearBand_measurable c j) n k
      (fun t => S i * X t) :=
    hShell Z.scheduled Z.start Y.windows hD.le hBand hU hReducing
      i (Finset.mem_filter.mp hi).2.1 hX
  have hQX := hX.energy hU c (fun _ => D)
  have hFQX (i : ℕ) : BroadColumns U (nearBand_measurable c j) n (k + 1)
      (fun t => F i * (Q * X t)) :=
    hQX.smooth hU c D hD (fun t => by change Q * (Q * X t) = _; rw [← mul_assoc, hQ])
      hδ ha ((by norm_num : (2 : ℝ) ≤ 3).trans (Z.window.stage i).1) _ _
  have hFSF (i : ℕ) (hi : i ∈ I) : BroadColumns U (nearBand_measurable c j) n k
      (fun t => (F i * S i * F i) * X t) := by
    have hSFQX : BroadColumns U (nearBand_measurable c j) n k
        (fun t => S i * (F i * (Q * X t))) :=
      hShell Z.scheduled Z.start Y.windows hD.le hBand hU hReducing
        i (Finset.mem_filter.mp hi).2.1 (hFQX i)
    have hF := hSFQX.smooth hU c D hD
      (fun t => by change Q * (S i * (F i * (Q * X t))) = _; rw [← mul_assoc, hLeft])
      hδ ha ((by norm_num : (2 : ℝ) ≤ 3).trans (Z.window.stage i).1) (r j) (r (Z.window.d + i))
    have hComm : Commute (F i) Q :=
      (newton_global_smooth_mask c δ a (r j) (r (Z.window.d + i)) (Z.window.J i)).energy measurableSet_Iic
    have hInsert (t : ι) : S i * (F i * (Q * X t)) = S i * (F i * X t) := by
      rw [← mul_assoc (F i) Q, hComm.eq, mul_assoc Q, ← mul_assoc (S i) Q, hRight]
    change BroadColumns U (nearBand_measurable c j) n k
      (fun t => F i * (S i * (F i * (Q * X t)))) at hF
    simpa only [hInsert, mul_assoc] using hF
  have hMasked := BroadColumns.sum I (fun i t => (F i * S i * F i) * X t) hFSF
  have hUnmasked := BroadColumns.sum I (fun i t => S i * X t) hSX
  change BroadColumns U (nearBand_measurable c j) n k
    (fun t => ((∑ i ∈ I, F i * S i * F i) - ∑ i ∈ I, S i) * X t)
  simpa only [sub_mul, Finset.sum_mul] using hMasked.sub hUnmasked

/-- The finite smooth correction has the same polynomial price as the
compressed mask difference, uniformly in the input count. -/
theorem broad_smooth_difference_price {N : ℕ} (c : Constants) (C : WickVertexCubeFamily N) :
    ∀ᶠ j₀ : ℕ in atTop, ∀ {W : Windows} {η : ℝ} (Z : Choice c C 25 η j₀ W)
      {visible : ℕ} {Ec δ a : ℝ} (Y : NewtonRows Z visible Ec δ a),
        ∀ᶠ j : ℕ in atTop, ∀ b : Bool, ‖broadSmoothDifference Y b j‖ ≤ (r j)^28 := by
  filter_upwards [broad_shell_operator_price C c (ramp c) (profile_spec c).1
    (profile_edges c).1 (profile_edges c).2] with j₀ hShell
  intro W η Z visible Ec δ a Y
  filter_upwards [hShell Z.scheduled Z.start Y.windows,
    radialDyad_tendsto.eventually_ge_atTop (42 : ℝ)] with j hShell hLarge
  intro b
  let D := c.mass * (16 * r j)
  let I := (Finset.range (21 * j)).filter (newtonRawKeep Z.window.d b j)
  let F i := newtonGlobalSmooth c δ a (r j) (r (Z.window.d + i)) (Z.window.J i)
  let S := Z.window.datedShell completedSectors (Y.U D)
  have hF (i : ℕ) : ‖F i‖ ≤ 1 :=
    (F i).opNorm_le_bound zero_le_one fun v => by
      rw [one_mul]
      exact (newton_global_smooth_mask c δ a (r j) (r (Z.window.d + i)) (Z.window.J i)).contract v
  have hS (i : ℕ) (hi : i ∈ I) : ‖S i‖ ≤ (r j)^24 :=
    hShell i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
  have hTerm (i : ℕ) (hi : i ∈ I) : ‖F i * S i * F i - S i‖ ≤ 2 * (r j)^24 := calc
    _ ≤ ‖(F i * S i) * F i‖ + ‖S i‖ := norm_sub_le _ _
    _ ≤ (‖F i‖ * ‖S i‖) * ‖F i‖ + ‖S i‖ :=
      add_le_add ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))) le_rfl
    _ ≤ (1 * (r j)^24) * 1 + (r j)^24 :=
      add_le_add (mul_le_mul
        (mul_le_mul (hF i) (hS i hi) (norm_nonneg _) zero_le_one)
        (hF i) (norm_nonneg _) (by positivity)) (hS i hi)
    _ = 2 * (r j)^24 := by ring
  have hj : (j : ℝ) ≤ r j := by
    have hNat : j ≤ (2 : ℕ)^j := by
      simpa only [Nat.choose_one_right] using Nat.choose_le_two_pow j 1
    change (j : ℝ) ≤ (2 : ℝ)^j
    exact_mod_cast hNat
  have hCard : (I.card : ℝ) ≤ 21 * r j := by
    have hI : I.card ≤ 21 * j :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range _)
    exact (by exact_mod_cast hI : (I.card : ℝ) ≤ 21 * (j : ℝ)).trans (by gcongr)
  change ‖(∑ i ∈ I, F i * S i * F i) - ∑ i ∈ I, S i‖ ≤ _
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _i ∈ I, 2 * (r j)^24 := norm_sum_le_of_le _ hTerm
    _ = (I.card : ℝ) * (2 * (r j)^24) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (21 * r j) * (2 * (r j)^24) := mul_le_mul_of_nonneg_right hCard (by positivity)
    _ = 42 * (r j)^25 := by ring
    _ ≤ r j * (r j)^25 := mul_le_mul_of_nonneg_right hLarge (by positivity)
    _ = (r j)^26 := by ring
    _ ≤ _ := pow_le_pow_right₀ (radialDyad_one_le j) (by norm_num)

end QG.Scalar.Dynamics.Radiation
