import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadArcWeight
import QG.Scalar.Dynamics.Radiation.Shares.BroadShareCost
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleInput
import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyLabel

/-! Closing-list label bounds from weighted arc increments. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Einstein
open QG.Scalar.Geometry (xNorm_smul)
open QG.Scalar.Laboratory (newton_energy_label newton_label_norm_le_of_energy)
open private normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

set_option autoImplicit false

/-- The zeroth label bound and normalized energy bounds control every fixed
label order at the share cost. -/
theorem broad_arc_input {c : Constants} {W : Canonical.RadialDelay.Windows}
    {L b : ℕ → ℝ} {δ a : ℝ} {u : ℕ → Amp}
    (hb : ∀ᶠ n in atTop, b n ≠ 0) (h : MiddleInput (fun n => |b n|) u)
    (hir : ∃ K ≥ (0 : ℝ), ∀ᶠ n in atTop,
      normAmp (weightAmp (labelWeight 0) (u n)) ≤ K * (broadShareCost W δ a L b n * (b n)^2))
    (hW : ∀ m, ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, xNorm m (toEnergy c (((b n)^2)⁻¹ • u n)) ≤ C) :
    MiddleInput (fun n => broadShareCost W δ a L b n * (b n)^2) u := by
  refine ⟨h.valid, h.weighted, ?_⟩
  intro m
  obtain ⟨K, hK, hIR⟩ := hir
  obtain ⟨C, hC, hNorm⟩ := hW m
  let P := (2 : ℝ)^m
  let Q := (2 : ℝ)^(m + 1) / Real.sqrt c.hbar
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  refine ⟨P * K + Q * C, add_nonneg (mul_nonneg hP hK) (mul_nonneg hQ hC), ?_⟩
  filter_upwards [hb, hIR, hNorm] with n hbn hIRn hNormn
  let d := (b n)^2
  have hd : 0 ≤ d := sq_nonneg _
  have he : X m (toEnergy c (u n)) :=
    (newton_energy_label c m (h.valid n) (h.weighted n (m + 1))).1
  have hScale : toEnergy c (d⁻¹ • u n) = d⁻¹ • toEnergy c (u n) := by
    funext k
    exact smul_comm (Real.sqrt (c.hbar * ‖k‖)) d⁻¹ (u n k)
  change xNorm m (toEnergy c (d⁻¹ • u n)) ≤ C at hNormn
  rw [hScale, xNorm_smul _ he, abs_of_nonneg (inv_nonneg.mpr hd)] at hNormn
  have hEnergy := mul_le_mul_of_nonneg_left hNormn hd
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hbn), one_mul, mul_comm d C] at hEnergy
  let D := broadShareCost W δ a L b n * d
  have hCost : d ≤ D := le_mul_of_one_le_left hd (broad_share_cost W δ a L b n)
  change normAmp (weightAmp (labelWeight m) (u n)) ≤ (P * K + Q * C) * D
  calc
    _ ≤ P * normAmp (weightAmp (labelWeight 0) (u n)) + Q * xNorm m (toEnergy c (u n)) :=
      newton_label_norm_le_of_energy c m (h.weighted n 0) (h.weighted n m) he
    _ ≤ P * (K * D) + Q * (C * D) :=
      add_le_add (mul_le_mul_of_nonneg_left hIRn hP)
        (mul_le_mul_of_nonneg_left (hEnergy.trans (mul_le_mul_of_nonneg_left hCost hC)) hQ)
    _ = _ := by ring

/-- The zeroth label bound on the arc velocity supplies the corresponding
bound on the endpoint increment. -/
theorem broad_arc_infrared {T : ℝ} {F v : ℕ → ℝ → Amp} {u : ℕ → Amp} {D : ℕ → ℝ}
    (hF : ∀ᶠ n in atTop, ∀ s, Amplitude (F n s))
    (hu : ∀ᶠ n in atTop, u n =ᵐ[volume] F n T - F n 0)
    (hd : ∀ᶠ n in atTop, ∀ s ∈ uIcc (0 : ℝ) T, Amplitude (v n s) ∧
      HasDerivAt (fun r => ampLp (F n r)) (ampLp (v n s)) s)
    (hv : ∃ K ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ uIcc (0 : ℝ) T,
      Amplitude (weightAmp (labelWeight 0) (v n s)) ∧
        normAmp (weightAmp (labelWeight 0) (v n s)) ≤ K * D n) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ n in atTop, normAmp (weightAmp (labelWeight 0) (u n)) ≤ K * D n := by
  obtain ⟨K, hK, hVel⟩ := hv
  refine ⟨K * |T|, mul_nonneg hK (abs_nonneg _), ?_⟩
  have hw₀ (k : Space3) : 0 ≤ labelWeight 0 k := by
    unfold labelWeight
    positivity
  filter_upwards [hF, hu, hd, hVel] with n hFn hun hdn hVeln
  have hStep := (broad_arc_weight hFn (fun s hs => (hdn s hs).1) (fun s hs => (hdn s hs).2)
    (LabelBounds.measurable_labelWeight 0) hw₀ hVeln).2
  have hEq : weightAmp (labelWeight 0) (u n) =ᵐ[volume]
      weightAmp (labelWeight 0) (F n T - F n 0) :=
    hun.mono fun k hk => by simp only [weightAmp, hk]
  rw [normAmp_congr hEq]
  simpa only [mul_right_comm K (D n) |T|] using hStep

end QG.Scalar.Dynamics.Radiation
