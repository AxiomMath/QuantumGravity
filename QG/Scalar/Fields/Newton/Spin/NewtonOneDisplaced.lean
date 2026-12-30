import QG.Scalar.Fields.Newton.Spin.NewtonOneCreation
import QG.Scalar.Fields.Newton.Spin.NewtonWindowTensor
import QG.Boson.Ordinary

/-! One active changed leg on a translated coherent combination. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace TensorProduct

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering
open private window_weighted_inner from QG.Scalar.Fields.Newton.Spin.NewtonWindowTensor

set_option autoImplicit false

private theorem newton_one_shift_spin {V : Set Space3} (hV : MeasurableSet V)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) (r : ℝ) :
    newtonSpinProduct 1 (newton_indicator_amp hV (amplitude_add (amplitude_neg (line_valid hf r)) hg)) =
      newtonSpinProduct 1 (newton_indicator_amp hV hg) -
        (r : ℂ) • newtonSpinProduct 1 (newton_indicator_amp hV hf) := by
  let X := newtonSpinProduct 1 (newton_indicator_amp hV hf)
  let Y := newtonSpinProduct 1 (newton_indicator_amp hV hg)
  apply Lp.ext
  filter_upwards [newtonSpinProduct_ae_eq 1
      (newton_indicator_amp hV (amplitude_add (amplitude_neg (line_valid hf r)) hg)),
    newtonSpinProduct_ae_eq 1 (newton_indicator_amp hV hf),
    newtonSpinProduct_ae_eq 1 (newton_indicator_amp hV hg),
    Lp.coeFn_sub Y ((r : ℂ) • X), Lp.coeFn_smul (r : ℂ) X] with k hShift hX hY hSub hSmul
  apply PiLp.ext
  intro i
  change newtonSpinProduct 1
      (newton_indicator_amp hV (amplitude_add (amplitude_neg (line_valid hf r)) hg)) k i =
    (Y - (r : ℂ) • X) k i
  rw [hShift i, hSub]
  simp only [Pi.sub_apply, PiLp.sub_apply, hSmul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
  change (∏ a, (V.indicator (-(r • f) + g)) (k a) (i a)) =
    newtonSpinProduct 1 (newton_indicator_amp hV hg) k i -
      (r : ℂ) * newtonSpinProduct 1 (newton_indicator_amp hV hf) k i
  rw [hY i, hX i]
  simp only [Fin.prod_univ_one]
  by_cases hk : k 0 ∈ V <;> simp [hk, Complex.real_smul, sub_eq_add_neg, add_comm]

section Graph

variable {H : Hilbert} (S : Sectors H) {h : ℝ} (hh : 0 < h)
    {V : Set Space3} (hV : MeasurableSet V) {γ : ℝ} (hγ : 0 < γ)
    (hActive : ∀ k ∈ V, γ ≤ h * ‖k‖) {v y : H.E}
    (hy : Graph ((S.fock h).energy.power 1) v y)

local notation "φ[" hf "]" => newtonSpinProduct 1 (newton_indicator_amp hV hf)
local notation "Z[" g "]" => Fock.expVec (Sectors.fock S h) g

include hh hγ hActive hy in
private theorem newton_one_tensor_graph {ι : Type} [Fintype ι]
    (g : ι → Amp) (hg : ∀ i, Amplitude (g i)) (c : ι → ℂ)
    (hv : v = ∑ i, c i • Z[g i]) :
    ‖∑ i, c i • (φ[hg i] ⊗ₜ[ℂ] Z[g i])‖ ≤ (1+γ⁻¹) * ‖y‖ := by
  let F := S.fock h
  let P (z : ℕ × ℕ) := trialAnnularProjection F hV z.1 z.2
  let T (z : ℕ × ℕ) := ∑ i, c i • (φ[hg i] ⊗ₜ[ℂ] P z (Z[g i]))
  let U := ∑ i, c i • (φ[hg i] ⊗ₜ[ℂ] Z[g i])
  have hEntry (i l : ι) :
      HasSum (fun z => ⟪φ[hg i] ⊗ₜ[ℂ] P z (Z[g i]), φ[hg l] ⊗ₜ[ℂ] P z (Z[g l])⟫_ℂ)
        ⟪φ[hg i] ⊗ₜ[ℂ] Z[g i], φ[hg l] ⊗ₜ[ℂ] Z[g l]⟫_ℂ := by
    simp only [TensorProduct.inner_tmul]
    exact (newton_annular_pair F hV (Z[g i]) (Z[g l])).mul_left ⟪φ[hg i], φ[hg l]⟫_ℂ
  have hInner : HasSum (fun z => ⟪T z, T z⟫_ℂ) ⟪U, U⟫_ℂ := by
    have hSum := hasSum_sum (s := Finset.univ) fun i _ =>
      hasSum_sum (s := Finset.univ) fun l _ => (hEntry i l).mul_left (conj (c i) * c l)
    change HasSum _ ⟪∑ i, c i • (φ[hg i] ⊗ₜ[ℂ] Z[g i]), ∑ i, c i • (φ[hg i] ⊗ₜ[ℂ] Z[g i])⟫_ℂ
    rw [window_weighted_inner c (fun i => φ[hg i] ⊗ₜ[ℂ] Z[g i])]
    exact hSum.congr_fun fun z => window_weighted_inner c (fun i => φ[hg i] ⊗ₜ[ℂ] P z (Z[g i]))
  have hSq : HasSum (fun z => ‖T z‖ ^ 2) (‖U‖ ^ 2) := by
    have hs := Complex.hasSum_re hInner
    rw [show (⟪U, U⟫_ℂ).re = ‖U‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) U] at hs
    exact hs.congr_fun fun z => (inner_self_eq_norm_sq (𝕜 := ℂ) (T z)).symm
  let e : (ℕ × ℕ) ↪ (ℕ × ℕ) :=
    ⟨fun z => (z.1+1, z.2), by
      intro z z' he
      have h₁ := congrArg Prod.fst he
      have h₂ := congrArg Prod.snd he
      exact Prod.ext (Nat.add_right_cancel h₁) h₂⟩
  have hT (z : ℕ × ℕ) : ‖T z‖ = Real.sqrt (1+(z.1 : ℝ)) * ‖P (e z) v‖ := by
    rw [hv]
    exact newton_one_creation_tensor_norm F hV z.1 z.2 g hg c
  change ‖U‖ ≤ (1+γ⁻¹) * ‖y‖
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  apply le_of_tendsto' hSq
  intro D
  calc
    _ ≤ ∑ z ∈ D, (1+((e z).1 : ℝ)) * ‖P (e z) v‖ ^ 2 := by
      refine Finset.sum_le_sum fun z _ => ?_
      rw [hT z, mul_pow, Real.sq_sqrt (by positivity)]
      have he : (z.1 : ℝ) ≤ ((e z).1 : ℝ) := by
        exact_mod_cast Nat.le_succ z.1
      exact mul_le_mul_of_nonneg_right (add_le_add le_rfl he) (sq_nonneg _)
    _ = ∑ z ∈ D.map e, (1+(z.1 : ℝ)) * ‖P z v‖ ^ 2 := by rw [Finset.sum_map]
    _ ≤ _ := newton_annular_graph_sum S hh hV hγ hActive hy (D.map e)

variable (f : Amp) (hf : Amplitude f) (r : ℝ)
    {ι : Type} [Fintype ι] (g : ι → Amp) (hg : ∀ i, Amplitude (g i)) (c : ι → ℂ)

local notation "D" => S.displacement (-(r • f))
local notation "gShift" => fun i => -(r • f) + g i
local notation "cShift" => fun i => c i * shiftCoeff (-(r • f)) (g i)
local notation "hgShift" => fun i => amplitude_add (amplitude_neg (line_valid hf r)) (hg i)

include hf hg in
omit [Fintype ι] in
private theorem newton_one_shift_coherent (i : ι) :
    D (Z[g i]) = shiftCoeff (-(r • f)) (g i) • Z[gShift i] :=
  S.ordinary (amplitude_neg (line_valid hf r)) (hg i)

include hf hg in
private theorem newton_one_shift_sum :
    D (∑ i, c i • Z[g i]) = ∑ i, cShift i • Z[gShift i] := by
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [newton_one_shift_coherent S (h := h) f hf r g hg i, smul_smul]

include hh hγ hActive hy in
/-- Backward displacement centers the active output leg and preserves
the norm of the coherent test combination. -/
theorem newton_one_out :
    ‖∑ i, c i • (⟪S.displacement (r • f) v, Z[g i]⟫_ℂ •
      (φ[hg i] - (r : ℂ) • φ[hf]))‖ ≤ (1+γ⁻¹) * ‖y‖ * ‖∑ i, c i • Z[g i]‖ := by
  have hCancel : D (S.displacement (r • f) v) = v := by
    rw [← S.displacement_symm (line_valid hf r), LinearIsometryEquiv.symm_apply_apply]
  have hPair (i : ι) : ⟪S.displacement (r • f) v, Z[g i]⟫_ℂ =
      shiftCoeff (-(r • f)) (g i) * ⟪v, Z[gShift i]⟫_ℂ := by
    rw [← (D).inner_map_map, hCancel, newton_one_shift_coherent S (h := h) f hf r g hg i, inner_smul_right]
  have hOut :
      (∑ i, c i • (⟪S.displacement (r • f) v, Z[g i]⟫_ℂ • (φ[hg i] - (r : ℂ) • φ[hf]))) =
        ∑ i, cShift i • (⟪v, Z[gShift i]⟫_ℂ • φ[hgShift i]) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hPair i, ← newton_one_shift_spin hV hf (hg i) r]
    simp only [smul_smul, mul_assoc]
  rw [hOut, ← (D).norm_map (∑ i, c i • Z[g i]), newton_one_shift_sum S (h := h) f hf r g hg c]
  exact newton_one_creation S hh hV hγ hActive hy gShift hgShift cShift

include hh hγ hActive hy in
/-- Backward displacement on the second tensor factor reduces the
centered input leg to the first-energy-graph estimate. -/
theorem newton_one_in (hu : S.displacement (r • f) v = ∑ i, c i • Z[g i]) :
    ‖∑ i, c i • ((φ[hg i] - (r : ℂ) • φ[hf]) ⊗ₜ[ℂ] Z[g i])‖ ≤ (1+γ⁻¹) * ‖y‖ := by
  let G : Type := Lp (EuclideanSpace ℂ (Spins 1)) 2 (volume : Measure (Shell 1))
  let L := (D).toLinearIsometry.lTensor G
  have hCancel : D (S.displacement (r • f) v) = v := by
    rw [← S.displacement_symm (line_valid hf r), LinearIsometryEquiv.symm_apply_apply]
  have hv : v = ∑ i, cShift i • Z[gShift i] := by
    rw [← hCancel, hu, newton_one_shift_sum S (h := h) f hf r g hg c]
  have hL :
      L (∑ i, c i • ((φ[hg i] - (r : ℂ) • φ[hf]) ⊗ₜ[ℂ] Z[g i])) =
        ∑ i, cShift i • (φ[hgShift i] ⊗ₜ[ℂ] Z[gShift i]) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, ← newton_one_shift_spin hV hf (hg i) r]
    change c i • (φ[hgShift i] ⊗ₜ[ℂ] D (Z[g i])) = _
    rw [newton_one_shift_coherent S (h := h) f hf r g hg i, TensorProduct.tmul_smul, smul_smul]
  rw [← L.norm_map, hL]
  exact newton_one_tensor_graph S hh hV hγ hActive hy gShift hgShift cShift hv

end Graph

end QG.Scalar.Fields
