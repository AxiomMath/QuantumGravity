import QG.Scalar.Fields.Flight.Instruments.FlightIdleRun
import QG.Scalar.Fields.Flight.Instruments.FlightLabRun
import QG.Scalar.Fields.Flight.Instruments.FlightWriterCut
import QG.Scalar.Measurements.Stations.Writing.PulseEnvelope
import QG.Witness.Dilation

/-! The enabled data drive on the laboratory and its spectator. -/

noncomputable section

open Set
open scoped BigOperators Classical

namespace QG.Scalar.Fields

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Witness
open QG.ScalarModel.Stations (envelope)
open QG.Scalar.Measurements.Stations

set_option autoImplicit false

def flightDataRun {c : Constants} {x : Realized c} (w : Field x) (z : Label)
    (lab : Apparatus x) {K Y : Hilbert} (J : Split lab.H K Y)
    (l a : ℝ) (U : ℝ → Unitary lab.H lab.H) (s : ℝ) : Unitary Y Y :=
  let E := fun t => stationPrefixIdleLift lab.split ((entrance w z l).trans (x.wait (l*t)))
  let D := (stationCopyBattery lab l a s).trans (E s)
  stationPrefixIdleLift J (((E a).trans (U (l*s))).trans D.symm)

theorem flight_data_run {c : Constants} {x : Realized c} (w : Field x) (z : Label)
    (lab : Apparatus x) {K Y : Hilbert} (J : Split lab.H K Y)
    {l a b σ : ℝ} (hl : 0 < l) (hab : a ≤ b)
    {ι : Type} [Fintype ι] {h : ℝ → ℝ} (hp : pulse h σ)
    (t : ι → ℝ) (V : ι → Op lab.H) (enabled : ι → Prop) (U : ℝ → Unitary lab.H lab.H)
    (he : Evolved lab (fun s => ∑ i, if enabled i then
      envelope c l (t i) σ h (1 + V i) s else 0) (l*a) (l*b) U) :
    let W := flightDataRun w z lab J l a U
    let G := fun s => ∑ i, if enabled i then (-Complex.I * (h (s-t i):ℂ)) •
      ((1 : Op Y) + flightDrivenCut w (lab := lab) J z (V i) l a s) else 0
    (∀ v, W a v = v) ∧ (∀ v, ContinuousOn (fun s => W s v) (Icc a b)) ∧
    ∀ s ∈ Ioo a b, ∀ v, HasDerivAt (fun t => W t v) (G s (W s v)) s := by
  intro W G
  let O (r : ℝ) : Op lab.H := ∑ i, if enabled i then
    envelope c l (t i) σ h (1 + V i) r else 0
  let E (s : ℝ) := stationPrefixIdleLift lab.split ((entrance w z l).trans (x.wait (l*s)))
  let B := stationCopyBattery lab l a
  let A (s : ℝ) := ((E a).trans (U (l*s))).trans ((B s).trans (E s)).symm
  let k : ℂ := -Complex.I / c.hbar * (l : ℂ)
  let F (s : ℝ) : Op lab.H := k • pullOp (B s) (pullOp (E s) (O (l*s)))
  have hO : Continuous O := by
    apply continuous_finsetSum Finset.univ
    intro i _
    by_cases hi : enabled i
    · simpa only [ite_eq_left hi] using (stationEnvelope_smooth hp l (t i) (1 + V i)).continuous
    · simpa only [ite_eq_right hi] using (continuous_const : Continuous (fun _ : ℝ => (0 : Op lab.H)))
  obtain ⟨hStart, hCont, hDeriv⟩ :=
    flight_lab_run w z lab hl hab O U hO.continuousOn he
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := l*a) (b := l*b)).exists_bound_of_continuousOn hO.continuousOn
  have hPullNorm (Q : Unitary lab.H lab.H) (T : Op lab.H) : ‖pullOp Q T‖ ≤ ‖T‖ := by
    rw [← rotationPull]
    exact pullNorm (rotation Q).toOperation T
  have hBound (s : ℝ) (hs : s ∈ Ioo a b) : ‖F s‖ ≤ ‖k‖ * max M 0 := by
    have hs' : l*s ∈ Icc (l*a) (l*b) :=
      ⟨mul_le_mul_of_nonneg_left hs.1.le hl.le, mul_le_mul_of_nonneg_left hs.2.le hl.le⟩
    dsimp only [F]
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left
      ((hPullNorm _ _).trans ((hPullNorm _ _).trans ((hM _ hs').trans (le_max_left _ _))))
      (norm_nonneg k)
  have hScale (s : ℝ) (i : ι) :
      k * ((c.hbar / l * h (s-t i) : ℝ) : ℂ) = -Complex.I * (h (s-t i) : ℂ) := by
    have hc : (c.hbar : ℂ) ≠ 0 := by exact_mod_cast c.quantum.ne'
    have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
    dsimp only [k]
    push_cast
    field_simp
  have hLift (s : ℝ) : J.left.pull (F s) = G s := by
    dsimp only [F, O, G]
    simp only [← rotationPull, map_sum, Finset.smul_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : enabled i
    · have hs : l*s/l = s := by field_simp [hl.ne']
      simp only [ite_eq_left hi, stationEnvelope_eq hp, hs, ← Complex.coe_smul, map_smul,
        smul_smul, hScale, map_add, (rotation (E s)).total, (rotation (B s)).total, J.left.total,
        flightDrivenCut, ← rotationPull]
      rfl
    · simp only [ite_eq_right hi, map_zero, smul_zero]
  have hRun := flight_idle_run J A F (mul_nonneg (norm_nonneg k) (le_max_right M 0))
    hBound hStart hCont hDeriv
  have hW (s : ℝ) : stationPrefixIdleLift J (A s) = W s := rfl
  simpa only [hW, hLift] using hRun

end QG.Scalar.Fields
