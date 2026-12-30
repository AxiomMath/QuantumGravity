import QG.Scalar.Integration.Splitting.RegisteredGroupCeiling
import QG.Scalar.Integration.Splitting.RegisteredGroupColours

/-! Remove the external energy clips from the group action of a colour row. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Scattering
open Scattering.RadialRegistration (base)
open private fieldEnergy_family_norm_le from QG.Scalar.Scattering.LowerClock.FieldFamilyCut
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

theorem groupRow_uncut {N : ℕ} {c : Constants} {w : SplittingWindows N c}
    {U : ℝ → ℕ → Op completedHilbert} {B : ℕ → Op completedHilbert}
    {keep : ℕ → Prop} [DecidablePred keep] {K : ℕ → Op completedHilbert}
    (hB : ∀ i, NewtonColourMask c (B i)) (h : NewtonColourAt w U B keep K)
    (n : ℕ) (out : Bool)
    (hClip : ∀ D ≥ (0 : ℝ),
      let P : Op completedHilbert := (base c).F.energy.P (Iic D)
      FieldAction out (groupFamilies (base c)) (groupFamilies (base c))
        (P * K n * P * ColourSeries.groupInput c)) :
    FieldAction out (groupFamilies (base c)) (groupFamilies (base c))
      (K n * ColourSeries.groupInput c) := by
  let x := base c
  let E : Spectrum completedHilbert := x.F.energy
  let P (d : ℝ) : Op completedHilbert := E.P (Iic d)
  let G := ColourSeries.groupInput c
  let T := K n * G
  have hG (d : ℝ) : P d * G = G * P d := by
    let Q : Op completedHilbert := x.F.number.P (Iic 4)
    have hCount : Q * P d = P d * Q := (number_energy_commute x 4 d).eq
    change P d * (1 - Q) = (1 - Q) * P d
    rw [mul_sub, sub_mul, mul_one, one_mul, hCount]
  have hC : 0 < w.C₁ := lt_of_lt_of_le (mul_pos (by norm_num) c.quantum) w.energy
  have hPhase (phase : ℝ → Op completedHilbert)
      (hMem : ∀ v, (fun t => phase t v) ∈ groupFamilies x)
      (hNorm : ∀ t v, ‖phase t v‖ ≤ ‖v‖)
      (hComm : ∀ {A : Set ℝ}, MeasurableSet A → ∀ t v,
        phase t (E.P A v) = E.P A (phase t v))
      (v : completedHilbert.E) :
      (fun t => T (phase t v)) ∈ fieldClose out (groupFamilies x) := by
    apply fieldClose_approx
    intro ε hε
    let δ := ε / (‖T‖ + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨d, hd⟩ := (Metric.tendsto_nhds.mp (spectrum_Iic_tendsto E v) δ hδ).exists
    have hNear : ‖P d v - v‖ < δ := by
      simpa only [dist_eq_norm] using hd
    let D := (d : ℝ) + 2 * w.C₁
    have hle : (d : ℝ) ≤ D := le_add_of_nonneg_right (by positivity)
    have hD : 0 ≤ D := (Nat.cast_nonneg d).trans hle
    have hFixed : P d (P d v) = P d v := by
      change (E.P (Iic (d : ℝ)) * E.P (Iic (d : ℝ))) v = E.P (Iic (d : ℝ)) v
      rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
    have hInput (t : ℝ) : boundedEnergy x d (G (phase t (P d v))) := by
      have hEnergy : P d (phase t (P d v)) = phase t (P d v) := by
        exact (hComm (A := Iic (d : ℝ)) measurableSet_Iic t (P d v)).symm.trans
          (congrArg (phase t) hFixed)
      change (P d * G) (phase t (P d v)) = G (phase t (P d v))
      rw [hG]
      exact congrArg G hEnergy
    have hRead (t : ℝ) : (P D * K n * P D * G) (phase t (P d v)) =
        T (phase t (P d v)) := by
      have hIn := boundedEnergy_mono hle (hInput t)
      have hOut := groupRow_step hB h n (hInput t)
      change P D (G (phase t (P d v))) = G (phase t (P d v)) at hIn
      change P D (K n (G (phase t (P d v)))) = K n (G (phase t (P d v))) at hOut
      simp only [T, mul_apply_eq_comp, hIn, hOut]
    have hApprox : (fun t => T (phase t (P d v))) ∈ fieldClose out (groupFamilies x) := by
      rw [← funext hRead]
      exact hClip D hD _ (hMem (P d v))
    refine ⟨_, hApprox, Eventually.of_forall fun t => ?_⟩
    change ‖T (phase t v) - T (phase t (P d v))‖ ≤ ε
    rw [← T.map_sub, ← (phase t).map_sub]
    have hDiff : ‖v - P d v‖ ≤ δ := by
      rw [norm_sub_rev]
      exact hNear.le
    calc
      ‖T (phase t (v - P d v))‖ ≤ ‖T‖ * ‖phase t (v - P d v)‖ := T.le_opNorm _
      _ ≤ (‖T‖ + 1) * δ :=
        mul_le_mul (le_add_of_nonneg_right zero_le_one)
          ((hNorm t _).trans hDiff) (norm_nonneg _) (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  apply groupFamilies_action
  · apply FieldAction.families
    intro k e v
    exact hPhase (fun t => fieldSectorPhase x e.measurable t)
      (fun u => groupFamilies_field x (e.mem x u))
      (fun t u => fieldEnergy_family_norm_le x e u t)
      (fun hA t u => e.energy x hA u t) v
  · exact hPhase (fun t => x.F.free t) (groupFamilies_free x)
      (fun t v => (free_norm (x := x) t v).le)
      (fun hA t v => (delayFreeCommutation_of_energyProjection x hA t v).symm)

end QG.Scalar.Integration.RegisteredSplitting
