import QG.Scalar.Fields.Newton.Spin.NewtonWickColumn
import QG.Scalar.Fields.Newton.Spin.NewtonCartesianInput
import QG.Scalar.Fields.Newton.Spin.NewtonCartesianOutput
import QG.Scalar.Fields.Newton.Spin.NewtonCartesianMatrix
import QG.Scalar.Fields.Newton.Spin.NewtonCartesianDual
import QG.Scalar.Fields.Newton.Spin.NewtonCartesianCore
import QG.Scalar.Fields.Newton.Spin.NewtonSpinBudget

/-! The ordinary Cartesian Wick column on the full spectator space. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace TensorProduct

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 2048

variable (c : Constants) (j : ℕ) {m n : ℕ} {R C : ℝ}
    {K : Spins (m+2) → Spins (n+2) → Shell (m+2) × Shell (n+2) → ℂ}
    (hR : 0 ≤ R) (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
    (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

local notation "hV" => trialPhysicalAnnulus_measurable c j 1
local notation "P" => newtonSpinRow c hR hmK hC hK
local notation "φ[" k "," hf "]" => newtonSpinProduct k (newton_indicator_amp hV hf)

/-- The zero-time Cartesian value with its original ordered spin kernel. -/
def newtonCartesianValue (f : {f : Amp // Amplitude f}) : ℂ :=
  ⟪φ[m+2,f.property],P (φ[n+2,f.property])⟫_ℂ

set_option maxHeartbeats 2000000 in
/-- Every fixed degree and both orientations have a common price before
the radius is chosen. The one-graph input can have arbitrary occupation
outside the physical annulus. -/
theorem newton_cartesian_column {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hSupport : ∀ y, B < y → trialAnnularEnergyWindow j a y = 0) :
    NewtonWickColumn c j a
      (fun x _ hr => trialWindowedCartesianFockSeries x hV hR hmK hC hK hr hB
        (trialAnnularEnergyWindow j a) 0)
      (newtonCartesianValue c j hR hmK hC hK) := by
  obtain ⟨γ,hγ,A,hA,hActive,hSpin⟩ := newton_spin_budget c j ha
  have hA₀ := zero_le_one.trans hA
  obtain ⟨I,hI,hInput⟩ := newton_cartesian_input c.quantum hV hγ hActive j a (n+2) hA₀
  obtain ⟨D,hD,hOutput⟩ := newton_cartesian_output c.quantum hV hγ hActive j a (m+2) hA₀
  let b := Real.sqrt (1+trialAnnularEnergyBudget j a) ^ (m+2)
  let M := b * ‖P‖ * I + D * (‖P‖ * A^(n+2))
  let U := trialAnnularRowPrice B (m+2) (n+2) (trialCartesianSpinPrice m n R C)
  let V := A^(m+2) * (‖P‖ * A^(n+2))
  let L := max M (max U V)
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hL : 0 ≤ L := hM.trans (le_max_left _ _)
  refine ⟨L,hL,?_,?_⟩
  · intro x r hr
    exact (trialWindowedCartesianFockSeries_norm_le x hV hR hmK hC hK hr hB
      (trialAnnularEnergyWindow j a) (trialAnnularEnergyWindow_bound j a) 0).trans
        ((le_max_left _ _).trans (le_max_right _ _))
  intro f hf hBudget
  have hA' := hSpin f.property hf hBudget
  let X := φ[n+2,f.property]
  let Y := φ[m+2,f.property]
  refine ⟨?_,?_⟩
  · refine (norm_inner_le_norm Y (P X)).trans (le_trans ?_
      ((le_max_right U V).trans (le_max_right _ _)))
    exact mul_le_mul (hA' _) (((P).le_opNorm X).trans
      (mul_le_mul_of_nonneg_left (hA' _) (norm_nonneg _))) (norm_nonneg _) (by positivity)
  intro x S hFree r hr v y hy
  let T := trialWindowedCartesianFockSeries x hV hR hmK hC hK hr hB (trialAnnularEnergyWindow j a) 0
  let W := newtonCountWindow (S.fock c.hbar) hV j a r
  refine newton_cartesian_core S c.quantum f.property T
    (newtonCountWindow x.F hV j a r 0) _ r L hr hL ?_ hy
  intro v' y' hy' κ instκ p hp d u hu ι instι g hg z w
  let α (i : ι) := ((r:ℂ)^(m+2))⁻¹ • φ[m+2,hg i]
  let Z (i : ι) := W (m+2) (S.expVec (g i))
  let Q := ∑ i, d i • ((((r:ℂ)^(n+2))⁻¹ • φ[n+2,hp i]) ⊗ₜ[ℂ] W (n+2) (S.expVec (p i)))
  have hPair : ⟪w,T u⟫_ℂ =
      ⟪∑ i, z i • (α i ⊗ₜ[ℂ] Z i), (P).rTensor x.H.E Q⟫_ℂ := by
    have h := newton_cartesian_matrix x hV hR hmK hC hK j a hr hB hSupport g hg z p hp d
    rw [hFree] at h
    rw [hu]
    exact h
  have hr₀ := zero_lt_one.trans_le hr
  let δ := ‖y'‖/r + ‖u - W 0 u‖
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have h := newton_cartesian_dual P X Y w u Q α Z z hδ hI hb hD
    (pow_nonneg hA₀ (n+2)) le_rfl (hA' (n+2)) (hInput S hr f.property hA' hy' p hp d hu)
    (newton_window_combination (S.fock c.hbar) hV j a hr₀ (le_refl (m+2)) g hg z)
    (hOutput S hr f.property hA' hy' p hp d hu g hg z)
  rw [hPair,hFree]
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left M (max U V)) hδ) (norm_nonneg w))

end QG.Scalar.Fields
