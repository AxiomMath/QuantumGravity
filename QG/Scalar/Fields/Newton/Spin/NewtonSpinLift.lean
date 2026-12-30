import QG.Scalar.Fields.Newton.Spin.NewtonSpinImag

/-! Lifting a symmetric spin row from its spectral cap estimates. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel QG.Spectral
open private reached_wait_capped_power from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- A symmetric row with bounded additive transfer and a degree-n cap
price preserves the common energy domain. A single constant controls
the low graph orders and the midpoint imaginary part at degree one. -/
theorem newton_spin_lift (n : ℕ) (d : ℝ) (hd : 1 ≤ d) :
    ∃ C ≥ (0 : ℝ), ∀ {H : Hilbert} (E : Spectrum H), E.nonnegative →
      ∀ (Z : movingEnergyCore E →ₗ[ℂ] H.E),
        (∀ x y : movingEnergyCore E, ⟪Z x,y.val⟫_ℂ = ⟪x.val,Z y⟫_ℂ) →
      ∀ {K : ℝ}, 0 ≤ K →
        (∀ b : ℝ, 0 ≤ b → ∀ v : movingEnergyCore E, E.P (Iic b) v.val = v.val →
          E.P (Iic (b+d)) (Z v) = Z v ∧ ‖Z v‖ ≤ K*(1+b)^n*‖v.val‖) →
        ∃ A : Module.End ℂ (movingEnergyCore E), (∀ v, (A v).val = Z v) ∧
          (∀ m : ℕ, m ≤ 320 → movingCoreBound A m (m+n+2) (C*K)) ∧
          (n = 1 → ∀ v : movingEnergyCore E,
            |(⟪movingCorePower E 640 v, (A v).val⟫_ℂ).im| ≤ C*K*‖movingCorePower E 320 v‖^2) := by
  choose M hM price using fun m => newton_cubic_power_degree m n d hd
  obtain ⟨I, hI, hImag⟩ := newton_spin_imaginary 320 (by decide) d hd
  let C := (∑ m ∈ Finset.range 321, M m) + I
  have hSum : 0 ≤ ∑ m ∈ Finset.range 321, M m := Finset.sum_nonneg fun m _ => hM m
  refine ⟨C, add_nonneg hSum hI, ?_⟩
  intro H E hE Z hSym K hK hCap
  have hDomain (b : ℝ) (hb : 0 ≤ b) (u : H.E) (hu : E.P (Iic b) u = u) :
      u ∈ movingEnergyCore E := by
    apply (Submodule.mem_iInf _).mpr
    intro m
    obtain ⟨y, hy, _⟩ := reached_wait_capped_power E hE hb (Nat.cast_nonneg m) hu
    exact graphExists.mpr ⟨y, hy⟩
  have hGraph (m : ℕ) (v : movingEnergyCore E) :
      E.graphBound (m : ℝ) (Z v) (M m * K * ‖movingCorePower E (m+n+2) v‖) :=
    price m E hE (movingEnergyCore E) hDomain Z hSym hK
      (fun b hb u hu => (hCap b hb u hu).1) (fun b hb u hu => (hCap b hb u hu).2)
      v (movingCorePower_graph E (m+n+2) v)
  have hRange (v : movingEnergyCore E) : Z v ∈ movingEnergyCore E :=
    (Submodule.mem_iInf _).mpr fun m => (hGraph m v).choose_spec.1.1
  let A := Z.codRestrict (movingEnergyCore E) hRange
  refine ⟨A, fun _ => rfl, ?_, ?_⟩
  · intro m hm v
    have hMC : M m ≤ C :=
      (Finset.single_le_sum (fun i _ => hM i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).trans
        (le_add_of_nonneg_right hI)
    obtain ⟨y, hy, hyN⟩ := hGraph m v
    rw [graphUnique (movingCorePower_graph E m (A v)) hy]
    exact hyN.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hMC hK) (norm_nonneg _))
  · intro hn v
    have hIC : I ≤ C := le_add_of_nonneg_left hSum
    have h := hImag E hE Z hSym K hK (by simpa only [hn, pow_one] using hCap) v
    change |(⟪movingCorePower E 640 v, Z v⟫_ℂ).im| ≤ C*K*‖movingCorePower E 320 v‖^2
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hIC hK) (sq_nonneg _))

end QG.Scalar.Fields
