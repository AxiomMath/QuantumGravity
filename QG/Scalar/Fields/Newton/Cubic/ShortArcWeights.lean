import QG.Scalar.Fields.Newton.Cubic.ShortArcBounds
import QG.Scalar.Laboratory.Newton.Flow.NewtonInverseFrequency

/-! Simultaneous fixed-order energy and infrared prices for signed arcs. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering
open QG.Scalar.Laboratory (newton_energy_label)
open private weightAmp_real_smul ampLp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private amplitude_of_ae_eq normAmp_ae_eq toAmp_toEnergy_ae from
  QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private weightAmp_budget labelWeight_nonneg from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private inv_sqrt_le_labelWeight from QG.Scalar.Laboratory.Newton.Flow.NewtonInverseFrequency

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

private theorem short_arc_compact_bound {N : ℕ} {c : Constants} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {δ L : ℝ} {j : ℕ} {I : Finset ℕ} {x : Amp} {f : ℝ → Amp}
    (h : ShortArc C w δ j I L x f) (m : ℕ) :
    ∃ B : ℝ, ∀ u ∈ Icc (-1 : ℝ) 1, normAmp (weightAmp (labelWeight m) (f u)) ≤ B := by
  obtain ⟨hL, _, _, hW, hDeriv⟩ := h
  have hL₀ := zero_lt_one.trans_le hL
  have hEq : (fun u => normAmp (weightAmp (labelWeight m) (f u))) =
      fun u => L⁻¹ * ‖ampLp (weightAmp (labelWeight m) (L • f u))‖ := by
    funext u
    rw [weightAmp_real_smul, ampLp_real_smul (hW u m), norm_smul, Real.norm_of_nonneg hL₀.le,
      ampLp_norm (hW u m), inv_mul_cancel_left₀ hL₀.ne']
  have hCont : ContinuousOn (fun u => normAmp (weightAmp (labelWeight m) (f u)))
      (Icc (-1 : ℝ) 1) := by
    rw [hEq]
    intro u hu
    exact ((hDeriv u hu).2.2 m).continuousAt.norm.const_mul _ |>.continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hCont
  exact ⟨B, fun u hu => hB (mem_image_of_mem _ hu)⟩

private theorem short_arc_poly_weight {f : Amp} (hf : Amplitude f) (m : ℕ)
    (hw : Amplitude (weightAmp (labelWeight m) f)) :
    normAmp (weightAmp (fun k => (1 + ‖k‖)^m) f) ≤ normAmp (weightAmp (labelWeight m) f) := by
  have h := weightAmp_budget (w := fun k => (1 + ‖k‖)^m) hf (by fun_prop) hw zero_le_one
    (fun k => by
      rw [one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (labelWeight_nonneg _ _)]
      unfold labelWeight
      exact le_mul_of_one_le_right (by positivity)
        (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)))
  simpa only [one_mul] using h.2

private theorem short_arc_inverse_weight {f : Amp} (hf : Amplitude f)
    (hw : Amplitude (weightAmp (labelWeight 0) f)) :
    Amplitude (weightAmp (fun k => ‖k‖^(-(1/2):ℝ)) f) ∧
      normAmp (weightAmp (fun k => ‖k‖^(-(1/2):ℝ)) f) ≤ normAmp (weightAmp (labelWeight 0) f) := by
  have h := weightAmp_budget (w := fun k => ‖k‖^(-(1/2):ℝ)) hf (by fun_prop) hw zero_le_one
    (fun k => by
      rw [one_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        abs_of_nonneg (labelWeight_nonneg _ _), Real.rpow_neg (norm_nonneg _),
        ← Real.sqrt_eq_rpow]
      exact inv_sqrt_le_labelWeight k)
  simpa only [one_mul] using h

/-- Along any sequence of scales tending to infinity, the signed arcs
have one constant price per order valid simultaneously on a common tail.
Compactness bounds the finite set of dates before each order's own tail. -/
theorem short_arc_weights {N : ℕ} {c : Constants} {C : WickVertexCubeFamily N} {w : SplittingWindows N c}
    {δ : ℝ} {j : ℝ → ℕ} {I : ℝ → Finset ℕ} {x : ℝ → Amp} {p : Amp} {f : ℝ → ℝ → Amp}
    (h : ShortLabels c p x)
    (hArc : ∀ᶠ L in atTop, ShortArc C w δ (j L) (I L) L (x L) (f L))
    (hMove : ∀ m, ∀ ε > (0 : ℝ), ∀ᶠ L in atTop, ∀ u ∈ Icc (-1 : ℝ) 1,
      normAmp (weightAmp (labelWeight m) (f L u - x L)) ≤ ε)
    {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) :
    ∃ D : ℕ → ℝ, ∀ᶠ n in atTop, ∀ u ∈ Icc (-1 : ℝ) 1,
      let y := toEnergy c (f (s n) u)
      SmoothEnergy y ∧ Amplitude (toAmp c y) ∧ ∀ m : ℕ,
        let g := toAmp c y
        let a := weightAmp (fun k => ‖k‖^(-(1/2):ℝ)) g
        xNorm m y ≤ D m ∧ normAmp (weightAmp (fun k => (1 + ‖k‖)^m) g) ≤ D m ∧
          Amplitude a ∧ normAmp a ≤ D m := by
  obtain ⟨n₀, hTail⟩ := eventually_atTop.mp (hs.eventually hArc)
  have hBound (m : ℕ) : ∃ B : ℝ, ∀ n ≥ n₀, ∀ u ∈ Icc (-1 : ℝ) 1,
      normAmp (weightAmp (labelWeight m) (f (s n) u)) ≤ B := by
    obtain ⟨B, hB⟩ := short_arc_label_bounds h hArc hMove m
    obtain ⟨n₁, hLate⟩ := eventually_atTop.mp (hs.eventually hB)
    have hEarly (n : ℕ) : ∃ A : ℝ, n₀ ≤ n → ∀ u ∈ Icc (-1 : ℝ) 1,
        normAmp (weightAmp (labelWeight m) (f (s n) u)) ≤ A := by
      by_cases hn : n₀ ≤ n
      · obtain ⟨A, hA⟩ := short_arc_compact_bound (hTail n hn) m
        exact ⟨A, fun _ => hA⟩
      · exact ⟨0, fun h => (hn h).elim⟩
    choose A hA using hEarly
    let head := ∑ n ∈ Finset.range n₁, max 0 (A n)
    refine ⟨max B head, fun n hn u hu => ?_⟩
    by_cases hLateIndex : n₁ ≤ n
    · exact (hLate n hLateIndex u hu).trans (le_max_left _ _)
    · have hn₁ : n ∈ Finset.range n₁ := Finset.mem_range.mpr (lt_of_not_ge hLateIndex)
      exact (hA n hn u hu).trans ((le_max_right _ _).trans
        ((Finset.single_le_sum (fun i _ => le_max_left 0 (A i)) hn₁).trans (le_max_right B head)))
  choose B hB using hBound
  let D (m : ℕ) := max (Real.sqrt c.hbar * B (m + 1)) (max (B m) (B 0))
  refine ⟨D, eventually_atTop.mpr ⟨n₀, fun n hn u hu => ?_⟩⟩
  obtain ⟨_, hf, _, hW, _⟩ := hTail n hn
  let v := f (s n) u
  let y := toEnergy c v
  let g := toAmp c y
  have hg : g =ᵐ[volume] v := toAmp_toEnergy_ae c v
  have hTransfer (ω : Space3 → ℝ) : weightAmp ω g =ᵐ[volume] weightAmp ω v :=
    hg.mono fun k he => by simp only [weightAmp, he]
  have hEnergy (m : ℕ) := newton_energy_label c m (hf u) (hW u (m + 1))
  refine ⟨fun m => (hEnergy m).1, amplitude_of_ae_eq (hf u) hg.symm, fun m => ?_⟩
  obtain ⟨hInv, hInvBound⟩ := short_arc_inverse_weight (hf u) (hW u 0)
  refine ⟨(hEnergy m).2.trans ((mul_le_mul_of_nonneg_left (hB (m + 1) n hn u hu)
    (Real.sqrt_nonneg _)).trans (le_max_left _ _)), ?_, amplitude_of_ae_eq hInv (hTransfer _).symm, ?_⟩
  · rw [normAmp_ae_eq (hTransfer _)]
    exact (short_arc_poly_weight (hf u) m (hW u m)).trans
      ((hB m n hn u hu).trans ((le_max_left _ _).trans (le_max_right _ _)))
  · rw [normAmp_ae_eq (hTransfer _)]
    exact hInvBound.trans ((hB 0 n hn u hu).trans ((le_max_right _ _).trans (le_max_right _ _)))

end QG.Scalar.Fields
