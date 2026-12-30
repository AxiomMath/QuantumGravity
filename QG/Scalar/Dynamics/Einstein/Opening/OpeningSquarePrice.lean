import QG.Scalar.Dynamics.Einstein.MarkedWords.ClippedPrice
import QG.Scalar.Fields.Newton.Profiles.NewtonColourPrefix

/-! Vanishing coefficients in the square-energy shell estimate at late dates. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting (Scheduled occupation)

set_option autoImplicit false

/-- On all sufficiently late scheduled shells, the square-energy price has
an arbitrarily small coefficient for exponential parameters up to the radius. -/
theorem opening_square_price {c : Constants} {N j₀ : ℕ} {W : Windows}
    {w : SplittingWindows N c} (hw : Scheduled W j₀ w)
    {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let r := (2 : ℝ)^(w.d+n)
      let ℓ := wickVertexDyadicStageLength (w.J n)
      let e := c.hbar/(24*r*ℓ)
      let δ := K*ℓ^120*r⁻¹*Real.sqrt ((w.cap n : ℝ)+1)
      1 ≤ ℓ ∧ wickVertexDyadic_annulus r ℓ ⊆ {k | ‖k‖ ≤ 2} ∧
        2*(w.C₂/r^2) ≤ r⁻¹ ∧
        ∀ θ ∈ Icc (0 : ℝ) r,
          6*δ*(Real.exp (2*θ*(2*(w.C₂/r^2)))-1) ≤ ε*θ*(e^2/ℓ) := by
  have hħ := c.quantum
  have hC₂ : 0 < w.C₂ := (mul_pos (by norm_num) (sq_pos_of_pos hħ)).trans_le w.square
  let M := 48*K*w.C₂*(24/c.hbar)^2
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hM₁ : 0 < M + 1 := by positivity
  let a₀ := ε / (M + 1)
  have ha₀ : 0 < a₀ := div_pos hε hM₁
  have hMε : M*a₀ ≤ ε := calc
    _ ≤ (M + 1)*a₀ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ha₀.le
    _ = ε := mul_div_cancel₀ _ hM₁.ne'
  obtain ⟨jmin, _, hStage⟩ := wickVertexDyadic_graphStage_uniform 123 ha₀
  have hRadius : Tendsto (fun n : ℕ => (2 : ℝ)^(w.d+n)) atTop atTop := by
    refine ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
      (tendsto_add_atTop_nat w.d)).congr fun n => ?_
    exact congrArg (fun m : ℕ => (2 : ℝ)^m) (Nat.add_comm n w.d)
  have hJt : Tendsto w.J atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (W.unbounded.comp hRadius)).congr fun n => (hw.index n).symm
  filter_upwards [hRadius.eventually_ge_atTop 4, hRadius.eventually_ge_atTop (4*w.C₂),
    hJt.eventually_ge_atTop jmin] with n hr hC₂r hj
  intro r ℓ e δ
  have hr₀ : 0 < r := (by norm_num : (0 : ℝ) < 4).trans_le hr
  have hr₂ : 2 ≤ r := (by norm_num : (2 : ℝ) ≤ 4).trans hr
  have hℓ : 1 ≤ ℓ :=
    (wickVertexDyadic_stagePrice (one_le_pow₀ (by norm_num)) (w.stage n).1 (w.stage n).2).1
  have hℓ₀ := zero_lt_one.trans_le hℓ
  have hCap : (w.cap n : ℝ) ≤ 2*r^2*(w.J n)^(-1/8 : ℝ) := by
    rw [hw.cap n, occupation, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
    have hJ₀ : 0 ≤ w.J n := (by norm_num : (0 : ℝ) ≤ 3).trans (w.stage n).1
    exact mul_le_mul_of_nonneg_left
      (Nat.floor_le (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hJ₀ _))) (by norm_num)
  have hPrice : ℓ^123 * (Real.sqrt ((w.cap n : ℝ)+1)/r) ≤ a₀ := by
    rw [← mul_div_assoc]
    exact hStage hr₂ hj (w.stage n).2 hCap
  have hShort : 2*(w.C₂/r^2) ≤ r⁻¹ := calc
    _ = (2*w.C₂/r)/r := by field_simp
    _ ≤ 1/r := div_le_div_of_nonneg_right
      ((div_le_iff₀ hr₀).mpr (by linarith only [hC₂.le, hC₂r])) hr₀.le
    _ = _ := one_div _
  refine ⟨hℓ, fun k hk => hk.2.trans ((div_le_iff₀ hr₀).mpr (by linarith only [hr])), hShort, ?_⟩
  intro θ hθ
  let a := 2*θ*(2*(w.C₂/r^2))
  have ha : 0 ≤ a := by dsimp only [a]; positivity [hθ.1]
  have hStep : a ≤ 1 := calc
    _ ≤ 2*r*(2*(w.C₂/r^2)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ.2 (by norm_num)) (by positivity)
    _ = 4*w.C₂/r := by
      field_simp
      norm_num
    _ ≤ 1 := (div_le_iff₀ hr₀).mpr (by simpa only [one_mul] using hC₂r)
  have hExp : Real.exp a - 1 ≤ 2*a := by
    have h := Real.abs_exp_sub_one_le (by rwa [abs_of_nonneg ha] : |a| ≤ 1)
    rw [abs_of_nonneg ha] at h
    exact (le_abs_self _).trans h
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hCoeff : M * (ℓ^123 * (Real.sqrt ((w.cap n : ℝ)+1)/r)) ≤ ε :=
    (mul_le_mul_of_nonneg_left hPrice hM).trans hMε
  refine (mul_le_mul_of_nonneg_left hExp (mul_nonneg (by norm_num) hδ)).trans ?_
  calc
    _ = M * (ℓ^123 * (Real.sqrt ((w.cap n : ℝ)+1)/r)) * θ * (e^2/ℓ) := by
      dsimp only [M, δ, a, e]
      field_simp
      ring
    _ ≤ ε * θ * (e^2/ℓ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeff hθ.1) (by positivity)

end QG.Scalar.Dynamics.Einstein
