import QG.Scalar.Fields.Probes.Moments.ResponseSquareHalfEnergy
import QG.Scalar.Geometry.Normalization.CalibrationLinearRemovalExact

/-! Half an ordinary energy graph with the exact infrared removal weight. -/

noncomputable section

open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral Fields Removal
open private halfOrder half_kernel_bounded half_kernel_pair half_kernel_zero_pair
  response_inverse_real_graph response_inverse_real_self response_half_graph_extend
  from QG.Scalar.Fields.Probes.Moments.ResponseSquareHalfEnergy

variable {H : Hilbert} {c : Constants}

private theorem softConcentration_half_energy (S : Sectors H)
    (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ (p : ℝ), 0 ≤ p → p ≤ m →
      ∀ {g : Amp}, Amplitude g →
      Amplitude (weightAmp (linearRemovalWeight m) g) →
      ∀ {X : Spectrum H}, Stone X (fun t => S.displacement (t • g)) →
      ∀ {v u : H.E}, Graph ((S.fock c.hbar).energy.power (p + halfOrder)) v u →
      ∃ z, Graph X.operator v z ∧ (S.fock c.hbar).energy.graphBound p z
        (C * normAmp (weightAmp (linearRemovalWeight m) g) * ‖u‖) := by
  let h := c.hbar
  let C₀ := (1+h)^m / min 1 (Real.sqrt h)
  have hC₀ : 0 < C₀ := by dsimp [C₀, h]; positivity [c.quantum]
  obtain ⟨C₁, hC₁, hlinear⟩ := linear_symbols_exact m
  refine ⟨2 * (9*C₀) * Real.sqrt C₁, by positivity,
    fun p hp hpm {g} hg hw {X} hX {v u} hu => ?_⟩
  obtain ⟨K₁, K₂, ⟨h₁, hc₁, hn₁⟩, ⟨h₂, hc₂, hn₂⟩, hsymbol⟩ := hlinear g hg hw
  have hmp : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  obtain ⟨T₁, hT₁, hPT₁⟩ := half_kernel_bounded S c.quantum
    (by decide : 1+0=1) m le_rfl hmp hc₁
  obtain ⟨T₂, hT₂, hPT₂⟩ := half_kernel_bounded S c.quantum
    (by decide : 0+1=1) m le_rfl hmp hc₂
  obtain ⟨U₁, hU₁, hPU₁⟩ := half_kernel_bounded S c.quantum
    (by decide : 1+0=1) m hp hpm hc₁
  obtain ⟨U₂, hU₂, hPU₂⟩ := half_kernel_bounded S c.quantum
    (by decide : 0+1=1) m hp hpm hc₂
  let E := (S.fock h).energy
  let G := inversePower E
  let T : Op H := (-Complex.I) • T₁ + Complex.I • T₂
  let U : Op H := (-Complex.I) • U₁ + Complex.I • U₂
  have hT : ∀ w, Graph X.operator (G halfOrder w) (T w) :=
    response_half_graph_extend S hg hX T fun {f} hf w hw' {a} ha => by
      obtain ⟨hPa, hPf⟩ := hsymbol a f ha hf
      have hN₁ : normal S K₁ (S.expVec a) (S.expVec f) =
          pairAmp a g * Complex.exp (pairAmp a f) := (normal_coherent S h₁ ha hf).trans
            (congrArg (· * Complex.exp (pairAmp a f)) hPa)
      have hN₂ : normal S K₂ (S.expVec a) (S.expVec f) =
          pairAmp g f * Complex.exp (pairAmp a f) := (normal_coherent S h₂ ha hf).trans
            (congrArg (· * Complex.exp (pairAmp a f)) hPf)
      simp only [T, add_apply, smul_apply, inner_add_right, inner_smul_right,
        hPT₁, hPT₂, half_kernel_zero_pair, hw', hN₁, hN₂]
      ring
  have hE := (S.energyScale c.quantum).nonnegative
  have hhalf : 0 ≤ halfOrder := by norm_num [halfOrder]
  have hGp (w : H.E) : G halfOrder (G p w) = G (p+halfOrder) w := by
    have h₁g := (response_inverse_real_graph (c := c) S halfOrder hhalf
      (G halfOrder (G p w)) (G p w)).mpr rfl
    have h₂g := (response_inverse_real_graph (c := c) S p hp (G p w) w).mpr rfl
    have hall := (powerAdd hE halfOrder hp _ _).mpr ⟨_, h₁g, h₂g⟩
    rw [add_comm] at hall
    exact (response_inverse_real_graph (c := c) S _ (add_nonneg hp hhalf) _ _).mp hall
  have hInter (w : H.E) : T (G p w) = G p (U w) := by
    have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (response_inverse_real_self (c := c) S p hp)
    apply ext_inner_left ℂ
    intro a
    rw [← (show ⟪G p a,U w⟫_ℂ = ⟪a,G p (U w)⟫_ℂ from hsym a (U w))]
    simp only [T, U, add_apply, smul_apply, inner_add_right, inner_smul_right,
      hPT₁, hPT₂, hPU₁, hPU₂, half_kernel_zero_pair]
    rw [hGp]
    have hp₁ := half_kernel_pair (c := c) (K := K₁) S p hp a w
    have hp₂ := half_kernel_pair (c := c) (K := K₂) S p hp a w
    change Removal.form S _ (G p a) w = normal S K₁ a (G (p+halfOrder) w) at hp₁
    change Removal.form S _ (G p a) w = normal S K₂ a (G (p+halfOrder) w) at hp₂
    rw [hp₁, hp₂]
  have hJ := (response_inverse_real_graph S _ (add_nonneg hp hhalf) _ _).mp hu
  have hz : Graph X.operator v (T (G p u)) := by
    rw [hJ, ← hGp]
    exact hT (G p u)
  have hroot : ∀ {D : ℝ}, D ≤ C₁ * normAmp (weightAmp (linearRemovalWeight m) g)^2 →
      Real.sqrt D ≤ Real.sqrt C₁ * normAmp (weightAmp (linearRemovalWeight m) g) := by
    intro D hD
    refine (Real.sqrt_le_sqrt hD).trans_eq ?_
    rw [Real.sqrt_mul hC₁.le, Real.sqrt_sq]
    exact (ampLp_norm hw) ▸ norm_nonneg _
  have hCnorm : ‖U‖ ≤ 2 * (9 * C₀) * Real.sqrt C₁ *
      normAmp (weightAmp (linearRemovalWeight m) g) := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, norm_neg, Complex.norm_I, one_mul]
    calc
      _ ≤ (9*C₀) * (Real.sqrt C₁ * normAmp (weightAmp (linearRemovalWeight m) g)) +
          (9*C₀) * (Real.sqrt C₁ * normAmp (weightAmp (linearRemovalWeight m) g)) :=
        add_le_add (hU₁.trans (mul_le_mul_of_nonneg_left (hroot hn₁) (by positivity)))
          (hU₂.trans (mul_le_mul_of_nonneg_left (hroot hn₂) (by positivity)))
      _ = _ := by ring
  refine ⟨T (G p u), hz, U u, ?_, (U.le_opNorm u).trans ?_⟩
  · rw [hInter]
    exact (response_inverse_real_graph S p hp _ _).mpr rfl
  · exact mul_le_mul_of_nonneg_right hCnorm (norm_nonneg _)

end QG.Scalar.Dynamics.Radiation
