import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylSharpNorm

/-! Exact frequency and species support on the retained Gram subspace. -/

noncomputable section

open Filter FourierTransform MeasureTheory Function Set QG.ScalarModel QG.Boson QG.Boson.TensorTests
open scoped FourierTransform InnerProductSpace ComplexConjugate

namespace QG.Scalar.Binding.PressureFillingRetainedSupport

open PressureFillingSemiclassical (Spatial radialGate radialGate_support positiveSymbol)
open PressureFillingWeylHilbert (ComponentSpace FillingOperators componentOperator
  componentOperator_adjoint)
open PressureFillingWeylTraceRemainder (HasMomentumMultiplier fillingTT_gate)
open PressureFillingWeylPhaseVolume (scalarTTProjection scalarTTProjection_screen
  scalarTTProjection_hermitian)
open private average from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylProduct
open private Fourier_component_gate_read from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylSharpNorm

private abbrev F := Lp.fourierTransformₗᵢ Space3 ℂ

private theorem multiplier_adjoint_of_conjugate_read {m n : Space3 → ℂ} {K : ℝ}
    {T U : Spatial →L[ℂ] Spatial} (hT : HasMomentumMultiplier m K T)
    (hU : HasMomentumMultiplier n K U) (h : ∀ p, conj (n p) = m p) :
    T.adjoint = U := by
  ext u : 1
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left, ← F.inner_map_map u (T v),
    ← F.inner_map_map (U u) v, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hT v, hU u] with p ht hu
  change ⟪(𝓕 u : Spatial) p, (𝓕 (T v) : Spatial) p⟫_ℂ =
    ⟪(𝓕 (U u) : Spatial) p, (𝓕 v : Spatial) p⟫_ℂ
  rw [ht, hu]
  simp only [RCLike.inner_apply, map_mul, h]
  ring

private theorem fillingTT_gate_hermitian {α β d : ℝ} (p : Space3) (i j : Component) :
    conj (fillingTT_gate α β d p j i) = fillingTT_gate α β d p i j := by
  have h := (scalarTTProjection_hermitian p).apply i j
  change conj (scalarTTProjection p j i) = _ at h
  simp [fillingTT_gate, Matrix.smul_apply, smul_eq_mul, h]

/-- The wider scalar-plus-TT gate is self-adjoint on the whole component
Hilbert carrier, by its pointwise Hermitian Fourier symbol. -/
theorem fillingTT_gate_adjoint {b α β δ ε αGate βGate d K : ℝ}
    (W : FillingOperators b α β δ ε αGate βGate d K) :
    (componentOperator W.gate).adjoint = componentOperator W.gate := by
  rw [componentOperator_adjoint]
  congr 1
  funext i j
  exact multiplier_adjoint_of_conjugate_read (W.gate_read j i) (W.gate_read i j)
    (fun p => fillingTT_gate_hermitian p j i)

/-- Every frequency in the retained range lies in the exact annulus and
obeys the pointwise scalar-plus-TT screen. The annulus and screen use
the same scaled momentum as the literal Fourier reads. -/
theorem retained_fourier_support {b α β δ ε αGate βGate d K : ℝ}
    (hβGate : 0 ≤ βGate) (hd : 0 < d)
    (W : FillingOperators b α β δ ε αGate βGate d K)
    (E : Submodule ℂ (ComponentSpace Component)) (Ainv : E ≃L[ℂ] E)
    (hInv : ∀ x, (Ainv x : ComponentSpace Component) = (W.sandwich.adjoint.comp W.sandwich) x)
    (x : E) :
    ∀ᵐ p ∂volume,
      let k := average K p 0
      let v := fun i : Component => (𝓕 ((x : ComponentSpace Component) i) : Spatial) p
      (¬ (αGate < ‖k‖ ∧ ‖k‖ < βGate) → v = 0) ∧ Screen k v := by
  let G := componentOperator W.gate
  let T := componentOperator W.ungated
  let y := Ainv.symm x
  let z := T.adjoint (G (W.sandwich y))
  have hG : G.adjoint = G := fillingTT_gate_adjoint W
  have hx : (x : ComponentSpace Component) = G z := by
    calc
      _ = (Ainv y : ComponentSpace Component) := by rw [ContinuousLinearEquiv.apply_symm_apply]
      _ = (W.sandwich.adjoint.comp W.sandwich) y := hInv y
      _ = G z := by
        change (G.comp (T.comp G)).adjoint (W.sandwich y) = G z
        simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply, hG, z]
  rw [hx]
  filter_upwards [ae_all_iff.mpr (Fourier_component_gate_read W.gate_read z)] with p hp
  dsimp only
  let k := average K p 0
  let w : Fibre := fun j => (𝓕 (z j) : Spatial) p
  let a := radialGate αGate βGate d ‖k‖
  have hv : (fun i : Component => (𝓕 (G z i) : Spatial) p) =
      (a : ℂ) • (scalarTTProjection k).toLin' w := by
    funext i
    rw [hp i]
    change (∑ j, (a : ℂ) * scalarTTProjection k i j * w j) =
      (a : ℂ) * ∑ j, scalarTTProjection k i j * w j
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hv]
  refine ⟨fun hout => ?_, screen_smul (a : ℂ) (scalarTTProjection_screen k w)⟩
  have hz : a = 0 := by_contra fun h =>
    hout (radialGate_support hβGate hd (norm_nonneg k) h)
  simp [hz]

end QG.Scalar.Binding.PressureFillingRetainedSupport
