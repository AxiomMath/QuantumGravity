import QG.Scalar.Dynamics.Einstein.Fluctuations.KickControl
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListBroad

/-! Broad graph transport under the comoving quadratic kick. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral
open QG.Scalar.Dynamics.Radiation (BroadComparison)
open QG.Scalar.Measurements.Laboratory.PlanePrice (bound_enlarge)

set_option autoImplicit false

/-- The quadratic Wick action and its inverse preserve each incident
graph order with any fixed positive power loss. -/
theorem ScaleLabel.broad_kick {c : Constants} {x : Realized c} {L : ℕ → ℝ} {g : ℕ → Amp}
    (hg : ScaleLabel L g) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) (hL : Tendsto L atTop atTop) (τ : ℝ) :
    let Q (n : ℕ) := (scaleKickForm A (L n) (g n)).action S B τ
    BroadComparison x L Q Q ∧ BroadComparison x L (fun n => (Q n).symm) (fun n => (Q n).symm) := by
  intro Q
  let s : ResponseScale := ⟨L, fun _ => 1, hL,
    (hL.eventually_ge_atTop 1).mono fun _ hn => ⟨le_rfl, Real.one_le_rpow hn (by norm_num)⟩⟩
  let P (n : ℕ) := scaleKickForm A (L n) (g n)
  have hg' : ScaleLabel s.L g := hg
  obtain ⟨K, hControl, hSize, hThird⟩ := hg'.kick_control A S B
  rw [← hF] at hControl hThird
  have hAction (t : ℝ) : BroadComparison x L
      (fun n => (P n).action S B t) (fun n => (P n).action S B t) := by
    constructor
    · intro m _ ξ hξ
      let δ := ξ / (3*(m : ℝ)+1)
      have hδ : 0 < δ := div_pos hξ (by positivity)
      let T := 3*((m : ℝ)+2)*|t| + 5
      let C := (4*T^3*Real.exp 2)^m
      have hSmall : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (m+1), K n j ≤ (L n)^δ :=
        (eventually_all_finset (Finset.range (m+1))).mpr fun j _ => hSize j δ hδ
      have hGrow : ∀ᶠ n in atTop, C ≤ (L n)^δ :=
        ((tendsto_rpow_atTop hδ).comp hL).eventually_ge_atTop C
      refine ⟨m, le_rfl, ?_⟩
      filter_upwards [hL.eventually_ge_atTop 1, hControl, hThird, hSmall, hGrow]
        with n hn hK hScalar hSmall hGrow
      intro R _ _ v D _ hv
      let X := (L n)^δ
      have hX : 1 ≤ X := Real.one_le_rpow hn hδ.le
      let N := ∑ j ∈ Finset.range (m+1), K n j
      have hN₀ : 0 ≤ N := Finset.sum_nonneg fun j _ => hK.nonneg j
      have hN : N ≤ ((m : ℝ)+1)*X := by
        calc
          N ≤ ∑ _ ∈ Finset.range (m+1), X := Finset.sum_le_sum hSmall
          _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      have hBase : 1 + N ≤ ((m : ℝ)+2)*X := (add_le_add hX hN).trans_eq (by ring)
      have hTime : 3*(1+N)*|t| + 5 ≤ T*X := by
        calc
          _ ≤ 3*(((m : ℝ)+2)*X)*|t| + 5*X := add_le_add
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBase (by norm_num)) (abs_nonneg t))
            (le_mul_of_one_le_right (by norm_num) hX)
          _ = _ := by dsimp only [T]; ring
      have hFactor : (4*(3*(1+N)*|t|+5)^3*Real.exp 2)^m ≤ (L n)^ξ := by
        calc
          _ ≤ (4*(T*X)^3*Real.exp 2)^m := by gcongr
          _ = C*(X^3)^m := by
            rw [show 4*(T*X)^3*Real.exp 2 = (4*T^3*Real.exp 2)*X^3 by ring, mul_pow]
          _ ≤ X*(X^3)^m := mul_le_mul_of_nonneg_right hGrow (by positivity)
          _ = (L n)^ξ := by
            rw [mul_comm X, ← pow_mul, ← pow_succ, ← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hn)]
            push_cast
            rw [div_mul_cancel₀ _ (by positivity : 3*(m : ℝ)+1 ≠ 0)]
      obtain ⟨z, hz, hzN⟩ := hv
      apply bound_enlarge (QG.Scalar.Integration.wickPowerPolynomial_of_scalarThirdDifference S B (P n)
        (freeOrbit x.F c.quantum).positive hK hScalar m t hz)
      change (4*(3*(1+N)*|t|+5)^3*Real.exp 2)^m * ‖z‖ ≤ (L n)^ξ*D*R^m
      calc
        _ ≤ (L n)^ξ*(D*R^m) := mul_le_mul hFactor hzN (norm_nonneg _) (by positivity)
        _ = _ := (mul_assoc _ _ _).symm
    · intro ξ _
      refine ⟨1, le_rfl, ?_⟩
      filter_upwards [hL.eventually_ge_atTop 1] with n hn
      intro R hR _ v D hD _
      rw [sub_self, norm_zero]
      positivity [zero_le_one.trans hn, zero_le_one.trans hR, (norm_nonneg v).trans hD]
  have hInv (n : ℕ) (v : x.H.E) : (P n).action S B (-τ) v = (Q n).symm v := by
    change (P n).action S B (-τ) v = ((P n).action S B τ).symm v
    rw [LinearIsometryEquiv.eq_symm_apply, WickForm.group, add_neg_cancel, WickForm.action_zero]
  exact ⟨hAction τ, (hAction (-τ)).congr (Eventually.of_forall hInv) (Eventually.of_forall hInv)⟩

end QG.Scalar.Fields
