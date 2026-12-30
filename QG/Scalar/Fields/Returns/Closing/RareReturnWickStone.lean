import QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit
import QG.Boson.SmoothCut

/-! Maximal Stone graphs of the commuting Wick factors. -/

noncomputable section

open Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Boson.WickForm

open ScalarModel Recognition QG.Spectral Removal

variable {H : Hilbert} (P : WickForm) (S : Sectors H) (B : WhiteBasis)

/-- The Gaussian second moment yields strong continuity of the Wick group
by testing first on the total commuting coherent orbit. -/
theorem continuous_action (v : H.E) : Continuous fun t => P.action S B t v := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply unitary_tendsto_of_total S.M_total
  intro u
  rw [tendsto_iff_dist_tendsto_zero]
  have ht : Tendsto (fun a : ℝ => Real.sqrt (P.moment B) * |a - t|)
      (𝓝 t) (𝓝 0) := by
    have hc : Continuous fun a : ℝ => |a - t| :=
      continuous_abs.comp (continuous_id.sub continuous_const)
    simpa only [sub_self, abs_zero, mul_zero] using (hc.tendsto t).const_mul (Real.sqrt (P.moment B))
  refine squeeze_zero (fun _ => dist_nonneg) (fun a => ?_) ht
  have he : P.action S B a (S.M u S.vac) =
      P.action S B t (P.action S B (a - t) (S.M u S.vac)) := by
    rw [P.group]
    congr 2
    ring
  rw [he, LinearIsometryEquiv.dist_map, dist_eq_norm]
  exact P.orbit_bound S B u (a - t)

def stoneSpectrum : Spectrum H :=
  (stone_exists (P.action S B) (P.group S B) (P.continuous_action S B)).choose

theorem stone_action : Stone (P.stoneSpectrum S B) (P.action S B) :=
  (stone_exists _ (P.group S B) (P.continuous_action S B)).choose_spec

private theorem coherent_derivative (u v : realFrameSpace) :
    HasDerivAt (fun t => ⟪S.expVec (configuration u),
      P.action S B t (S.expVec (configuration v))⟫_ℂ)
      (Complex.I * ((P.r : ℂ) - Complex.I * P.L (v-u) - P.B (v-u) (v-u)) *
        Complex.exp (pairAmp (configuration u) (configuration v))) 0 := by
  rw [← S.coherent_pair (config_valid u) (config_valid v)]
  simp only [S.expVec_M, map_smul, inner_smul_left, inner_smul_right, S.M_vac_pair]
  have hd := ((P.derivative S B v u).const_mul (gaussFactor v)⁻¹).const_mul
    (conj (gaussFactor u)⁻¹)
  simp only [WickForm.fourier] at hd
  convert hd using 1
  · funext t
    ring
  · ring

/-- The full Stone graph on a commuting coherent input, with the polynomial
symbol normalized by the coherent overlap. -/
theorem coherent_graph (v : realFrameSpace) :
    ∃ y, Graph (P.stoneSpectrum S B).operator (S.expVec (configuration v)) y ∧
      ∀ u : realFrameSpace, ⟪S.expVec (configuration u), y⟫_ℂ =
        ((P.r : ℂ) - Complex.I * P.L (v-u) - P.B (v-u) (v-u)) *
          Complex.exp (pairAmp (configuration u) (configuration v)) := by
  let Id : ℝ → Unitary H H := fun _ => LinearIsometryEquiv.refl ℂ H.E
  have hProd : Stone (P.stoneSpectrum S B)
      (fun t => (P.action S B t).trans (Id t)) := by
    simpa [Id] using P.stone_action S B
  have hLocal : ∃ C : ℝ, ∀ᶠ t : ℝ in 𝓝 0,
      ‖P.action S B t (S.expVec (configuration v)) - S.expVec (configuration v)‖ ≤ C * |t| := by
    refine ⟨‖(gaussFactor v)⁻¹‖ * Real.sqrt (P.moment B), Eventually.of_forall fun t => ?_⟩
    rw [S.expVec_M, map_smul, ← smul_sub, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (P.orbit_bound S B v t) (norm_nonneg _)
  have hId : ∃ C : ℝ, ∀ᶠ t : ℝ in 𝓝 0,
      ‖Id t (S.expVec (configuration v)) - S.expVec (configuration v)‖ ≤ C * |t| :=
    ⟨0, Eventually.of_forall fun t => by simp [Id]⟩
  obtain ⟨y, hy, hWeak⟩ := stone_product Id (P.action S B) hProd
    (fun _ => rfl) (P.action_zero S B) (S.expVec (configuration v)) hId hLocal
  refine ⟨y, hy, fun u => mul_left_cancel₀ Complex.I_ne_zero ?_⟩
  have hz : HasDerivAt
      (fun t => ⟪S.expVec (configuration u), Id t (S.expVec (configuration v))⟫_ℂ) 0 0 := by
    change HasDerivAt (fun _ : ℝ =>
      ⟪S.expVec (configuration u), S.expVec (configuration v)⟫_ℂ) 0 0
    exact hasDerivAt_const _ _
  have h := hWeak (S.expVec (configuration u)) 0 _ continuousAt_const hz
    (P.coherent_derivative S B u v)
  simpa only [zero_add, mul_assoc] using h

end QG.Boson.WickForm

namespace QG.Boson.Shear

open ScalarModel Recognition QG.Spectral Removal

variable {H : Hilbert} {c : Constants} {A : Spectrum H}
    (a : Shear c) (S : Sectors H) (B : WhiteBasis) (ha : PowerScale S c.hbar A)

include ha in
set_option maxHeartbeats 700000 in
/-- Realize the genuine quadratic Wick generator on a fixed shifted energy
graph, with a bound linear in the weighted input label. -/
theorem wick_quadratic_graph_estimates (m : ℕ) :
    ∃ C > 0, ∀ f : Amp, Amplitude f → Amplitude (weightAmp (labelWeight 0) f) →
      let G := graphInverse A
      let Qf := (a.form (shift f)).quadraticPart
      let Gf := Qf.stoneSpectrum S B
      let bound := C * normAmp (weightAmp (labelWeight 0) f)
      ∃ T U K : Op H, ‖T‖ ≤ bound ∧ ‖U‖ ≤ bound ∧ ‖K‖ ≤ bound ∧
        (∀ v, Graph Gf.operator (G 1 v) (T v)) ∧
        (∀ v, T (G m v) = G m (U v)) ∧
        (∀ v, T (G m v) - G m (T v) = G m (K (G 1 v))) := by
  obtain ⟨s, hs, hw⟩ := ha.inverse
  obtain ⟨C, hC, h⟩ := a.realizes_quadratic S hs _ (graphInverse_self ha.nonnegative) hw m
  refine ⟨c.hbar * C, mul_pos c.quantum hC, fun f hf hfW => ?_⟩
  have H := (h f hf hfW).smul (-(c.hbar : ℂ))
  rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg c.quantum.le, ← mul_assoc] at H
  refine extend_realization c.quantum ha.nonnegative (ha.core zero_le_one) H ?_
  intro v
  let Qf := (a.form (shift f)).quadraticPart
  obtain ⟨y, hy, hCoeff⟩ := Qf.coherent_graph S B v
  refine ⟨y, hy, fun u => ?_⟩
  rw [hCoeff]
  simp only [Qf, WickForm.quadraticPart, zero_apply, Complex.ofReal_zero, mul_zero, sub_zero,
    zero_sub, Shear.form_B, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hc : (c.hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.quantum.ne'
  field_simp [hc]

end QG.Boson.Shear
