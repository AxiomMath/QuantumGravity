import QG.Scalar.Fields.Newton.Cubic.NewtonCubicProfile
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicJetPrice

/-! Lift the actual order-eleven affine multiplier and its quadratic
jet with a common price at every order needed on either side. -/

noncomputable section

open Filter
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- The two coefficients, the full multiplier and the scaled error
on one fixed finite set of orders. The lifted linear and additive
columns retain their Stone graph and real pairing. -/
theorem newton_cubic_profile_bounds (c : Constants) {δ D : ℝ}
    (hδ : 0 < δ) (hD : 0 < D) (n : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ {j : ℝ}, 2 ≤ j → j ≤ L^(1/256:ℝ) →
      ∀ {f : Amp}, Amplitude f → (∀ k, Amplitude (weightAmp (labelWeight k) f)) →
        normAmp (weightAmp (labelWeight (n+8)) f) ≤ D →
      ∀ {B t : ℝ} (V : NewtonProfileInsertion completedSectors c L B t f) (y : ℝ),
        let S := completedSectors
        let J := S.jointEnergy c.hbar 1
        let I := newtonJointToFree S c
        let ψ := newtonColourAffineFactor δ j
        let F := newtonCubicProfile ψ y L V.additive V.linear
        let G := newtonCubicJet ψ y L V.additive V.linear
        (∀ m ≤ n, movingCoreBound F m (m+44) (L^(1/64:ℝ))) →
        (∀ m ≤ n, movingCoreBound (F-G) m (m+44) (L^(-3+1/64:ℝ))) →
        ∃ A U : Module.End ℂ (movingEnergyCore J),
          let P := newtonCubicProfile ψ y L A U
          let Y := newtonCubicJet ψ y L A U
          let K := L^(1/32:ℝ)
          (∀ v, I (P v) = F (I v)) ∧ (∀ v, Graph V.X.operator v.val (U v).val) ∧
          (∀ (p : ℕ) (v : movingEnergyCore J) {u}, Graph (J.power ((p:ℝ)+p)) v.val u →
            (⟪u,(A v).val⟫_ℂ).im = 0) ∧
          ∀ m ≤ n, movingCoreBound P m (m+47) K ∧
            movingCoreBound (newtonProfileLinearCoefficient ψ y U) m (m+47) K ∧
            movingCoreBound (newtonProfileQuadraticCoefficient ψ y A U) m (m+47) K ∧
            movingCoreBound (P-Y) m (m+47) (K*(L⁻¹)^3) := by
  obtain ⟨B₀,_,lift⟩ := newton_cubic_profile
  obtain ⟨B₁,_,jet⟩ := newton_cubic_jet_price c hδ hD n
  obtain ⟨B₂,hB₂⟩ := ((Set.finite_Iic n).image B₀).bddAbove
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/64)).eventually_ge_atTop (max B₁ B₂)]
    with L hL hLarge j hj hStage f hf hw hNorm B t V y S J I ψ F G hF hG
  obtain ⟨A,U,hA,hU,hIm⟩ := newton_cubic_insertion c hL hf hw V
  obtain ⟨eq,_,full,error⟩ := lift c hL hf hw V ψ y A U hA hU
  refine ⟨A,U,?_⟩
  intro P Y K
  refine ⟨eq,?_,?_,?_⟩
  · intro v
    have hv := V.linear_graph (I v)
    rw [← hU v] at hv
    exact hv
  · intro p v u hu
    have hg : Graph (J.power ((p:ℝ)+p)) v.val (movingCorePower J (p+p) v) := by
      simpa only [Nat.cast_add] using movingCorePower_graph J (p+p) v
    rw [graphUnique hu hg]
    exact hIm p v
  intro m hm
  have hL₀ := zero_lt_one.trans_le hL
  have hj₀ : 0 ≤ j := by linarith only [hj]
  have hB : B₀ m ≤ L^(1/64:ℝ) :=
    (show B₀ m ≤ B₂ from hB₂ ⟨m,hm,rfl⟩).trans ((le_max_right _ _).trans hLarge)
  have hJ : B₁*j^2 ≤ K := by
    calc
      _ ≤ L^(1/64:ℝ)*(L^(1/256:ℝ))^2 :=
        mul_le_mul ((le_max_left _ _).trans hLarge) (pow_le_pow_left₀ hj₀ hStage _)
          (sq_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_mul_natCast hL₀.le,← Real.rpow_add hL₀]
        exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  obtain ⟨lin,quad⟩ := jet hL hf hw hNorm V A U hA hU j hj y m hm
  refine ⟨movingCoreBound_mono ?_ (full m _ (by positivity) (hF 0 (Nat.zero_le _)) (hF m hm)),
    movingCoreBound_mono hJ lin, movingCoreBound_mono hJ quad,
    movingCoreBound_mono ?_ (error m _ (by positivity) (hG 0 (Nat.zero_le _)) (hG m hm))⟩
  · refine (mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ L^(1/64:ℝ))).trans_eq ?_
    rw [← Real.rpow_add hL₀]
    norm_num [K]
  · refine (mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ L^(-3+1/64:ℝ))).trans_eq ?_
    unfold K
    rw [← Real.rpow_add hL₀,inv_pow,← Real.rpow_natCast L 3,← Real.rpow_neg hL₀.le,
      ← Real.rpow_add hL₀]
    norm_num

end QG.Scalar.Fields
