import QG.Scalar.Fields.Newton.Activation.NewtonJetColumn
import QG.Scalar.Fields.Newton.Activation.NewtonJetSplit

/-! Lower jet errors on the same common energy domain as the full column. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel QG.Spectral

set_option autoImplicit false

variable {H : Hilbert} {J : Spectrum H}

local notation "CoreEnd" => Module.End ℂ (movingEnergyCore J)
local notation "CoreMap" => movingEnergyCore J →ₗ[ℂ] H.E

/-- The error after retaining degrees below one, two, or three costs
only the shifted power corresponding to that truncation order. -/
theorem NewtonJetBounds.truncate {V : Unitary H H} {T : Op H} {L b C : ℝ}
    {U Q R : CoreEnd} (h : NewtonJetBounds V T L b U Q R C)
    (hJ : J.nonnegative) (hL : 1 ≤ L) :
    (∀ v : movingEnergyCore J,
      ‖T (V v.val) - V (newtonJetColumn L b 0 0 0 v : movingEnergyCore J).val‖ ≤
        6 * C * (L⁻¹ * ‖movingCorePower J 32 v‖)) ∧
    (∀ v : movingEnergyCore J,
      ‖T (V v.val) - V (newtonJetColumn L b U 0 0 v).val‖ ≤
        6 * C * (L⁻¹ ^ 2 * ‖movingCorePower J 64 v‖)) ∧
    (∀ v : movingEnergyCore J,
      ‖T (V v.val) - V (newtonJetColumn L b U Q 0 v).val‖ ≤
        6 * C * (L⁻¹ ^ 3 * ‖movingCorePower J 96 v‖)) := by
  have hC : 0 ≤ C := (norm_nonneg T).trans h.op
  have hInv : 0 ≤ L⁻¹ := inv_nonneg.mpr (zero_le_one.trans hL)
  let s : ℂ := (L⁻¹ : ℝ)
  have hs : ‖s‖ = L⁻¹ := Complex.norm_of_nonneg hInv
  let weight (k : ℕ) (w : movingEnergyCore J) := L⁻¹ ^ k * ‖movingCorePower J (32 * k) w‖
  let W : CoreMap := V.toLinearMap.comp (movingEnergyCore J).subtype
  let F := T.toLinearMap.comp W
  let A₀ := (b : ℂ) • W
  let A₁ := s • W.comp U
  let A₂ := s ^ 2 • W.comp Q
  let A₃ := s ^ 3 • W.comp R
  let P₁ := F - A₀
  let P₂ := P₁ - A₁
  let P₃ := P₂ - A₂
  let E := P₃ - A₃
  have hZero (w : movingEnergyCore J) : movingCorePower J 0 w = w.val :=
    ((powerZero J _ _).mp (by simpa only [Nat.cast_zero] using movingCorePower_graph J 0 w)).symm
  have hF (w : movingEnergyCore J) : ‖F w‖ ≤ C * weight 0 w := by
    simp only [weight, pow_zero, Nat.mul_zero, hZero, one_mul]
    change ‖T (V w.val)‖ ≤ _
    simpa only [V.norm_map] using
      (T.le_opNorm (V w.val)).trans (mul_le_mul_of_nonneg_right h.op (norm_nonneg _))
  have hA₀ (w : movingEnergyCore J) : ‖A₀ w‖ ≤ C * weight 0 w := by
    simp only [A₀, LinearMap.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      weight, pow_zero, Nat.mul_zero, hZero, one_mul]
    change |b| * ‖V w.val‖ ≤ _
    rw [V.norm_map]
    exact mul_le_mul_of_nonneg_right h.scalar (norm_nonneg _)
  have hTerm (k : ℕ) (A : CoreEnd) (hA : movingCoreBound A 0 (32 * k) C)
      (w : movingEnergyCore J) : ‖(s ^ k • W.comp A) w‖ ≤ C * weight k w := by
    have hNorm : ‖W (A w)‖ = ‖movingCorePower J 0 (A w)‖ := by
      rw [hZero]
      exact V.norm_map _
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, norm_smul, norm_pow, hs, hNorm]
    exact (mul_le_mul_of_nonneg_left (hA w) (pow_nonneg hInv _)).trans_eq (by
      dsimp [weight]
      ring)
  have hA₁ (w : movingEnergyCore J) : ‖A₁ w‖ ≤ C * weight 1 w := by
    simpa only [pow_one] using hTerm 1 U (h.linear 0 (by decide)) w
  have hA₂ (w : movingEnergyCore J) : ‖A₂ w‖ ≤ C * weight 2 w :=
    hTerm 2 Q (h.quadratic 0 (by decide)) w
  have hA₃ (w : movingEnergyCore J) : ‖A₃ w‖ ≤ C * weight 3 w :=
    hTerm 3 R (h.cubic 0 (by decide)) w
  have hE (w : movingEnergyCore J) : ‖E w‖ ≤ C * weight 4 w := by
    have hEq : E w = T (V w.val) - V (newtonJetColumn L b U Q R w).val := by
      change E w = F w - W (newtonJetColumn L b U Q R w)
      simp only [E, P₃, P₂, P₁, A₀, A₁, A₂, A₃, s, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, newtonJetColumn, LinearMap.add_apply, Module.End.one_apply,
        map_add, map_smul]
      abel
    rw [hEq]
    exact h.error w
  have price {d x : ℝ} (hd : d ≤ x) : C * d ≤ C * x := mul_le_mul_of_nonneg_left hd hC
  have low₃ (w : movingEnergyCore J) (x : ℝ) (h₃ : weight 3 w ≤ x) (h₄ : weight 4 w ≤ x) :
      ‖P₃ w‖ ≤ 2 * C * x := by
    rw [show P₃ w = E w + A₃ w by simp [E, LinearMap.sub_apply]]
    linarith [norm_add_le (E w) (A₃ w), (hE w).trans (price h₄), (hA₃ w).trans (price h₃)]
  have low₂ (w : movingEnergyCore J) (x : ℝ) (h₂ : weight 2 w ≤ x)
      (h₃ : weight 3 w ≤ x) (h₄ : weight 4 w ≤ x) : ‖P₂ w‖ ≤ 3 * C * x := by
    rw [show P₂ w = P₃ w + A₂ w by simp [P₃, LinearMap.sub_apply]]
    linarith [norm_add_le (P₃ w) (A₂ w), low₃ w x h₃ h₄, (hA₂ w).trans (price h₂)]
  have low₁ (w : movingEnergyCore J) (x : ℝ) (h₁ : weight 1 w ≤ x)
      (h₂ : weight 2 w ≤ x) (h₃ : weight 3 w ≤ x) (h₄ : weight 4 w ≤ x) :
      ‖P₁ w‖ ≤ 4 * C * x := by
    rw [show P₁ w = P₂ w + A₁ w by simp [P₂, LinearMap.sub_apply]]
    linarith [norm_add_le (P₂ w) (A₁ w), low₂ w x h₂ h₃ h₄, (hA₁ w).trans (price h₁)]
  have high₁ (w : movingEnergyCore J) (x : ℝ) (h₀ : weight 0 w ≤ x) :
      ‖P₁ w‖ ≤ 2 * C * x := by
    rw [show P₁ w = F w - A₀ w from rfl]
    linarith [norm_sub_le (F w) (A₀ w), (hF w).trans (price h₀), (hA₀ w).trans (price h₀)]
  have high₂ (w : movingEnergyCore J) (x : ℝ) (h₀ : weight 0 w ≤ x) (h₁ : weight 1 w ≤ x) :
      ‖P₂ w‖ ≤ 3 * C * x := by
    rw [show P₂ w = P₁ w - A₁ w from rfl]
    linarith [norm_sub_le (P₁ w) (A₁ w), high₁ w x h₀, (hA₁ w).trans (price h₁)]
  have high₃ (w : movingEnergyCore J) (x : ℝ) (h₀ : weight 0 w ≤ x)
      (h₁ : weight 1 w ≤ x) (h₂ : weight 2 w ≤ x) : ‖P₃ w‖ ≤ 4 * C * x := by
    rw [show P₃ w = P₂ w - A₂ w from rfl]
    linarith [norm_sub_le (P₂ w) (A₂ w), high₂ w x h₀ h₁, (hA₂ w).trans (price h₂)]
  have splitBound (i : ℕ) (P : CoreMap) (c d : ℝ) (hcd : c + d = 6)
      (hLow : ∀ l x, (∀ k ≥ i, weight k l ≤ x) → ‖P l‖ ≤ c * C * x)
      (hHigh : ∀ r x, (∀ k ≤ i, weight k r ≤ x) → ‖P r‖ ≤ d * C * x)
      (v : movingEnergyCore J) : ‖P v‖ ≤ 6 * C * weight i v := by
    obtain ⟨l, r, he, hlo, hhi⟩ := newton_jet_split J hJ hL i v
    calc
      ‖P v‖ = ‖P l + P r‖ := by rw [he, map_add]
      _ ≤ ‖P l‖ + ‖P r‖ := norm_add_le _ _
      _ ≤ c * C * weight i v + d * C * weight i v :=
        add_le_add (hLow l _ hlo) (hHigh r _ hhi)
      _ = _ := by rw [← add_mul, ← add_mul, hcd]
  have h₁ := splitBound 1 P₁ 4 2 (by norm_num)
    (fun l x hl => low₁ l x (hl 1 (by decide)) (hl 2 (by decide)) (hl 3 (by decide))
      (hl 4 (by decide))) (fun r x hr => high₁ r x (hr 0 (by decide)))
  have h₂ := splitBound 2 P₂ 3 3 (by norm_num)
    (fun l x hl => low₂ l x (hl 2 (by decide)) (hl 3 (by decide)) (hl 4 (by decide)))
    (fun r x hr => high₂ r x (hr 0 (by decide)) (hr 1 (by decide)))
  have h₃ := splitBound 3 P₃ 2 4 (by norm_num)
    (fun l x hl => low₃ l x (hl 3 (by decide)) (hl 4 (by decide)))
    (fun r x hr => high₃ r x (hr 0 (by decide)) (hr 1 (by decide)) (hr 2 (by decide)))
  refine ⟨fun v => ?_, fun v => ?_, fun v => ?_⟩
  · change ‖F v - W (newtonJetColumn L b 0 0 0 v)‖ ≤ _
    simpa only [P₁, A₀, LinearMap.sub_apply, LinearMap.smul_apply, newtonJetColumn,
      LinearMap.add_apply, Module.End.one_apply, LinearMap.zero_apply, smul_zero,
      add_zero, map_smul, weight, pow_one] using h₁ v
  · change ‖F v - W (newtonJetColumn L b U 0 0 v)‖ ≤ _
    convert h₂ v using 2
    simp only [P₂, P₁, A₀, A₁, s, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, newtonJetColumn, LinearMap.add_apply, Module.End.one_apply,
      smul_zero, add_zero, map_add, map_smul]
    abel
  · change ‖F v - W (newtonJetColumn L b U Q 0 v)‖ ≤ _
    convert h₃ v using 2
    simp only [P₃, P₂, P₁, A₀, A₁, A₂, s, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, newtonJetColumn, LinearMap.add_apply, Module.End.one_apply,
      smul_zero, add_zero, map_add, map_smul]
    abel

end QG.Scalar.Fields
