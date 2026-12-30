import QG.Scalar.Dynamics.Einstein.Fluctuations.JointColumns
import QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice
import QG.Scalar.Laboratory.Communication.Probes.PlanePrice

/-! Uniform first free-energy order on subpower incident caps. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Einstein
open QG.Scalar.Measurements.Laboratory.PlanePrice (bound_enlarge bound_smul)
open private positivePower_of_upper_support from QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice

set_option autoImplicit false

/-- Preservation of all ordinary free-energy graph columns gives a
uniform first-order graph bound below any subpower free-energy cap. -/
theorem response_uniform_free {c : Constants} {x : Realized c} {L B : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) (hB : subpower atTop L B 0)
    (hB₀ : ∀ᶠ n in atTop, 1 ≤ B n) (U : ℕ → Unitary x.H x.H)
    (h : ∀ v, JointColumn x.F.energy L v → JointColumn x.F.energy L (fun n => U n (v n))) :
    ∃ C : ℕ → ℝ, subpower atTop L C 0 ∧ ∀ᶠ n in atTop, 0 ≤ C n ∧
      ∀ v : x.H.E, (∀ᵐ r ∂x.F.energy.law v, r ≤ B n) →
        x.F.energy.graphBound 1 (U n v) (C n * ‖v‖) := by
  classical
  let E := x.F.energy
  have hE : E.nonnegative := (freeOrbit x.F c.quantum).positive
  have hL₁ := hL.eventually_ge_atTop (1 : ℝ)
  let Support (n : ℕ) (v : x.H.E) := ∀ᵐ r ∂E.law v, r ≤ B n
  have hSupport_smul (n : ℕ) (z : ℂ) {v : x.H.E} (hv : Support n v) : Support n (z • v) := by
    have hp := (lawZero E (measurableSet_Iic (a := B n)).compl v).mp (ae_iff.mp hv)
    exact ae_iff.mpr ((lawZero E (measurableSet_Iic (a := B n)).compl (z • v)).mpr
      (by rw [map_smul, hp, smul_zero]))
  have hSupport_zero (n : ℕ) : Support n 0 :=
    ae_iff.mpr ((lawZero E (measurableSet_Iic (a := B n)).compl 0).mpr (map_zero _))
  have hInput (v : ℕ → x.H.E) (hv : ∀ n, ‖v n‖ ≤ 1 ∧ Support n (v n)) :
      JointColumn E L v := by
    intro m p hp
    let δ := p / ((m : ℝ)+1)
    have hDenom : 0 < (m : ℝ)+1 := by positivity
    have hδ : 0 < δ := div_pos hp hDenom
    have hExp : δ * (m : ℝ) ≤ p := (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by norm_num)) hδ.le).trans_eq (div_mul_cancel₀ _ hDenom.ne')
    refine ⟨(2 : ℝ)^m, by positivity, ?_⟩
    filter_upwards [hL₁, hB₀, hB δ hδ] with n hLn hBn hSize
    have hLn₀ := zero_lt_one.trans_le hLn
    have hBbound : B n ≤ L n ^ δ := (le_abs_self _).trans (by simpa only [zero_add] using hSize)
    have hPrice : 1+B n ≤ 2 * L n ^ δ := by
      have hOne := Real.one_le_rpow hLn hδ.le
      linarith only [hBbound, hOne]
    have hBnonneg := zero_le_one.trans hBn
    refine bound_enlarge
      (positivePower_of_upper_support E hE (Nat.cast_nonneg m) hBnonneg (hv n).2) ?_
    rw [Real.rpow_natCast]
    calc
      _ ≤ (2 * L n ^ δ)^m * 1 :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hPrice m) (hv n).1
          (norm_nonneg _) (by positivity)
      _ = (2 : ℝ)^m * (L n)^ (δ * (m : ℝ)) := by
        rw [mul_one, mul_pow, Real.rpow_mul hLn₀.le, Real.rpow_natCast]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hLn hExp) (by positivity)
  let GoodUnit (n : ℕ) (K : ℝ) :=
    ∀ v : x.H.E, ‖v‖ = 1 → Support n v → E.graphBound (1 : ℕ) (U n v) K
  let Good (n : ℕ) (K : ℝ) :=
    ∀ v : x.H.E, Support n v → E.graphBound (1 : ℕ) (U n v) (K * ‖v‖)
  have hNormalize {n : ℕ} {K : ℝ} (hUnit : GoodUnit n K) : Good n K := by
    intro v hv
    by_cases hZero : v = 0
    · subst v
      rw [map_zero, norm_zero, mul_zero]
      exact ⟨0, graphMem.mpr (E.power (1 : ℕ)).graph.zero_mem, by rw [norm_zero]⟩
    let z : ℂ := ‖v‖
    let w := z⁻¹ • v
    have hNorm : ‖z‖ = ‖v‖ := by simp [z]
    have hNorm₀ : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hZero
    have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr hNorm₀
    have hw : ‖w‖ = 1 := by
      change ‖z⁻¹ • v‖ = 1
      rw [norm_smul, norm_inv, hNorm, inv_mul_cancel₀ hNorm₀]
    have hRe : z • w = v := by
      change z • (z⁻¹ • v) = v
      rw [smul_smul, mul_inv_cancel₀ hz, one_smul]
    have hSw : Support n w := hSupport_smul n z⁻¹ hv
    have hScaled : E.graphBound (1 : ℕ) (z • U n w) (‖z‖ * K) :=
      bound_smul (E := E) (m := 1) z (hUnit w hw hSw)
    have hMap : z • U n w = U n v := by rw [← map_smul, hRe]
    simpa only [hMap, hNorm, mul_comm ‖v‖ K] using hScaled
  have hUniform (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, Good n (L n ^ ε) := by
    let Bad (n : ℕ) (v : x.H.E) :=
      ‖v‖ = 1 ∧ Support n v ∧ ¬ E.graphBound (1 : ℕ) (U n v) (L n ^ ε)
    have hPick (n : ℕ) :
        ∃ v : x.H.E, (‖v‖ ≤ 1 ∧ Support n v) ∧ ((∃ w, Bad n w) → Bad n v) := by
      by_cases hBad : ∃ w, Bad n w
      · obtain ⟨v, hv⟩ := hBad
        exact ⟨v, ⟨hv.1.le, hv.2.1⟩, fun _ => hv⟩
      · exact ⟨0, ⟨by simp, hSupport_zero n⟩, fun hn => (hBad hn).elim⟩
    choose v hv using hPick
    have hvOut := h v (hInput v (fun n => (hv n).1))
    obtain ⟨A, _, hOut⟩ := hvOut 1 (ε/2) (half_pos hε)
    filter_upwards [hL₁, hOut, ((tendsto_rpow_atTop (half_pos hε)).comp hL).eventually_ge_atTop A]
      with n hLn hn hA
    apply hNormalize
    intro u hu hs
    by_contra hBad
    have hvBad := (hv n).2 ⟨u, hu, hs, hBad⟩
    apply hvBad.2.2
    refine bound_enlarge (E := E) (m := 1) hn ?_
    calc
      _ ≤ (L n)^(ε/2) * (L n)^(ε/2) :=
        mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg (zero_le_one.trans hLn) _)
      _ = L n ^ ε := by rw [← Real.rpow_add (zero_lt_one.trans_le hLn), add_halves]
  let Prices (n : ℕ) : Set ℝ := {a | 0 ≤ a ∧ Good n a}
  let C (n : ℕ) := sInf (Prices n) + 1
  have hBdd (n : ℕ) : BddBelow (Prices n) := ⟨0, fun _ ha => ha.1⟩
  have hAvail : ∀ᶠ n in atTop, (Prices n).Nonempty := by
    filter_upwards [hL₁, hUniform 1 zero_lt_one] with n hLn hn
    exact ⟨L n ^ (1 : ℝ), Real.rpow_nonneg (zero_le_one.trans hLn) _, hn⟩
  have hC₀ {n : ℕ} (hn : (Prices n).Nonempty) : 0 ≤ C n :=
    add_nonneg (le_csInf hn (fun _ ha => ha.1)) zero_le_one
  refine ⟨C, ?_, ?_⟩
  · intro ε hε
    have hHalf := half_pos hε
    filter_upwards [hL₁, hAvail, hUniform (ε/2) hHalf,
      ((tendsto_rpow_atTop hHalf).comp hL).eventually_ge_atTop (2 : ℝ)] with n hLn hn hg hLarge
    have hZ : 1 ≤ L n ^ (ε/2) := le_trans (by norm_num) hLarge
    have hInf : sInf (Prices n) ≤ L n ^ (ε/2) :=
      csInf_le (hBdd n) (show L n ^ (ε/2) ∈ Prices n from
        ⟨Real.rpow_nonneg (zero_le_one.trans hLn) _, hg⟩)
    rw [abs_of_nonneg (hC₀ hn), zero_add]
    calc
      C n ≤ L n ^ (ε/2) + 1 := add_le_add hInf le_rfl
      _ ≤ 2 * L n ^ (ε/2) := by linarith only [hZ]
      _ ≤ L n ^ (ε/2) * L n ^ (ε/2) :=
        mul_le_mul_of_nonneg_right hLarge (zero_le_one.trans hZ)
      _ = L n ^ ε := by rw [← Real.rpow_add (zero_lt_one.trans_le hLn), add_halves]
  · filter_upwards [hAvail] with n hn
    obtain ⟨a, ha, hlt⟩ := exists_lt_of_csInf_lt hn
      (show sInf (Prices n) < C n from lt_add_of_pos_right _ zero_lt_one)
    refine ⟨hC₀ hn, fun v hv => ?_⟩
    have hBound : E.graphBound (1 : ℕ) (U n v) (C n * ‖v‖) :=
      bound_enlarge (E := E) (m := 1) (ha.2 v hv)
        (mul_le_mul_of_nonneg_right hlt.le (norm_nonneg _))
    simpa only [Nat.cast_one] using hBound

end QG.Scalar.Fields
