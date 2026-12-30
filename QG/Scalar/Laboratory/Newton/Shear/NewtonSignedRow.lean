import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedMotion
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedQuadratic
import QG.Scalar.Laboratory.Newton.Shear.NewtonThirdCorrection
import QG.Scalar.Laboratory.Newton.Shear.NewtonTurnPrices

/-! The unpropagated displaced column of one signed Einstein row.
The low projection of its third term is retained in the summed column. -/

noncomputable section

open Filter Set
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Fields QG.Spectral
open private ordinaryStone_exists from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {H : Hilbert}

/-- A single row takes the same incident ball as the colour column.
Its first variation is fixed before the incident vector. -/
def NewtonSignedRow (c : Constants) (S : Sectors H) (T : Op H) (L M B : ℝ) (x D : Amp) : Prop :=
  Amplitude D ∧ Amplitude (weightAmp (labelWeight 17) D) ∧
    normAmp (weightAmp (labelWeight 17) D) ≤ L^(1/2:ℝ) ∧
    let E := S.jointEnergy c.hbar 1
    let V := (S.displacement (L • x)).trans (S.scaling L)
    ∀ v y, E.P (Iic (L^(1/8:ℝ))) v = v → Graph (E.power 320) v y → ‖y‖ ≤ L^(1/4:ℝ) →
      ∀ G : Spectrum H, Stone G (fun r => S.displacement (r • D)) →
      ∀ l, Graph G.operator v l →
        ∃ q z : H.E, E.graphBound 16 q (L/20) ∧
          (∀ w, Graph (E.power (320+320)) v w → |(⟪w,q⟫_ℂ).im| ≤ c.hbar*M*‖y‖^2) ∧
          E.graphBound 40 z (L^(-63/64:ℝ)*‖y‖) ∧
          ‖T (V v) - V ((L*B) • v + l + L⁻¹ • (q+z))‖ ≤ L^(-2:ℝ)

/-- A single propagation weight covers the sum over the whole near list.
Each row keeps its own first variation, scalar and expansion error. -/
theorem newton_signed_rows (c : Constants) (S : Sectors H) :
    ∀ᶠ L : ℝ in atTop, ∀ {M A : ℝ} {x : Amp} {I : Finset ℕ} {T : ℕ → Op H}
      {B μ : ℕ → ℝ} {D : ℕ → Amp}, 0 ≤ M → 0 < A → A ≤ L^(1/64:ℝ) → I.card ≤ 5 →
      (∀ i ∈ I, μ i + c.hbar⁻¹ ≤ M) →
      (∀ i ∈ I, NewtonSignedRow c S (T i) L (μ i) (B i) x (D i)) →
      let E := S.jointEnergy c.hbar 1
      let V := (S.displacement (L • x)).trans (S.scaling L)
      ∀ v y, E.P (Iic (L^(1/8:ℝ))) v = v → Graph (E.power 320) v y →
        ‖y‖ ≤ (1+L^(1/(16*320):ℝ))^(320:ℝ)*A →
        ∀ l : ℕ → H.E, (∀ i ∈ I, ∀ G : Spectrum H,
          Stone G (fun r => S.displacement (r • D i)) → Graph G.operator v (l i)) →
        ∃ q : ℕ → H.E, E.graphBound 16 (∑ i ∈ I, q i) (L/2) ∧
          (∀ w, Graph (E.power (320+320)) v w →
            |(⟪w, ∑ i ∈ I, q i⟫_ℂ).im| ≤ c.hbar * (5*M) * ‖y‖^2) ∧
          ∀ i ∈ I, ‖T i (V v) - V ((L*B i) • v + l i + L⁻¹ • q i)‖ ≤ L^(-255/128:ℝ) := by
  have hE := S.joint_nonnegative c.quantum zero_le_one
  filter_upwards [newton_third_row hE c.quantum,
    newton_turn_prices (by norm_num : (17:ℝ) ≤ 320) one_pos,eventually_ge_atTop (1:ℝ)]
    with L cut prices hL M A x I T B μ D hM hA hPrice hI rate rows E V v y hv hy hN l hl
  have hOne : 1 ≤ L^(1/64:ℝ) := Real.one_le_rpow hL (by norm_num)
  have hSize := hN.trans ((prices one_pos hA one_pos hOne hPrice hOne).2.2.1.trans
    (min_le_right _ _))
  have row (i : ℕ) (hi : i ∈ I) : ∃ Q : H.E, E.graphBound 16 Q (L/10) ∧
      (∀ w, Graph (E.power (320+320)) v w → |(⟪w,Q⟫_ℂ).im| ≤ c.hbar*M*‖y‖^2) ∧
      ‖T i (V v) - V ((L*B i) • v + l i + L⁻¹ • Q)‖ ≤ L^(-255/128:ℝ) := by
    obtain ⟨hd,_,_,expand⟩ := rows i hi
    obtain ⟨G,hG⟩ := ordinaryStone_exists S hd
    obtain ⟨q,z,hq,form,hz,err⟩ := expand v y hv hy hSize G hG (l i) (hl i hi G hG)
    obtain ⟨Q,graph,test,error⟩ :=
      cut hy hN hPrice hq form hz V ((L*B i) • v + l i) (T i (V v)) err
    exact ⟨Q,graph,fun w hw => (test w hw).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (rate i hi) c.quantum.le) (sq_nonneg _)),error⟩
  choose! q size form err using row
  obtain ⟨graph,test⟩ := newton_signed_quadratic E (p := 320)
    (zero_le_one.trans hL) c.quantum.le hM hI (fun i hi => ⟨size i hi,form i hi⟩)
  exact ⟨q,graph,test,err⟩

end QG.Scalar.Laboratory
