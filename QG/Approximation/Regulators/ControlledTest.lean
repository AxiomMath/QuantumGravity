import QG.Approximation.Regulators.GroundCost
import QG.Approximation.Regulators.PolynomialTest

/-! Linear perturbation cost at a fixed step of the induction in `sp:I:ct:one-action`. The
constants are independent of the input symbol, the individual trial vector and the added
matrix error within the stated uniform bounds. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral

variable {H : Hilbert} {g s : ℕ} {a R hbar : ℝ} (hh : 0 < hbar)
    (U : H.E ≃ₗᵢ[ℂ] Osc (g+s))
local notation "b" => occupationBasis hh U

theorem controlled_test (w u k m : ℕ) (hu : 1 ≤ u) (C Δ : ℝ) (D : ℕ → ℝ)
    (ha : 0 < a) (hr : 0 ≤ R) :
    ∃ M : ℝ, 0 < M ∧ ∀ {δ T V O W r κ},
      ControlledModel b w u C D T (O : ScalarModel.Oscillator H hbar g s) →
      ControlledModel b w u C D V (W : ScalarModel.Oscillator H hbar g s) →
      EntryOrder w u δ (T-V) →
      Cutoffs.Trial O r κ Δ → Cutoffs.Oriented O.dyn r →
      Cutoffs.Trial W r κ Δ → Cutoffs.Oriented W.dyn r →
      |O.bottom-W.bottom| ≤ M * δ ∧
      MixedCost hh U O.dyn.energy W.dyn.energy O.dyn.S.vacuum W.dyn.S.vacuum k m a R (M * δ) := by
  obtain ⟨K,hK,hf⟩ := polynomial_test hh U w u k m hu (C+C) (fun p => D p * D p) ha hr
  let p := productOrder u k m
  let Y := max (groundBound C D p) (groundCost (g+s) w u C Δ D p)
  let L := bottomCost (g+s) w u C D
  let M := max 1 (max L (K * (1+L) * max 1 Y))
  refine ⟨M,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro δ T V O W r κ h h' he ht ho ht' ho'
  have hc := h.close h' he
  have hv := h.vacuum_error h' hc.error ht ho ht' ho' p
  rw [mul_comm (groundCost _ _ _ _ _ _ _)] at hv
  have hw := (h'.ground p).mono (le_max_left _ (groundCost (g+s) w u C Δ D p))
  have hb := hf hc hw (hv.mono (mul_le_mul_of_nonneg_left (le_max_right _ _) hc.error.nonneg))
  refine ⟨(h.bottoms h' he).trans (mul_le_mul_of_nonneg_right
    ((le_max_left _ _).trans (le_max_right _ _)) he.nonneg),hb.mono le_rfl le_rfl le_rfl ?_⟩
  have hm : K * (1+L) * max 1 Y ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  exact (le_of_eq (show K*((1+L)*δ)*max 1 Y = K*(1+L)*max 1 Y*δ by ring)).trans
    (mul_le_mul_of_nonneg_right hm he.nonneg)

end QG.Approximation
