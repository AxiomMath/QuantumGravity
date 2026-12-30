import QG.Scalar.Fields.Transfers.MovingOrderedGraph
import QG.Scalar.Fields.Operators.StrongGalerkin
import QG.Scalar.Laboratory.Newton.Shear.NewtonTangentForm
import QG.Scalar.Scattering.Collision.Generators.CoreDense
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadCutDerivative

/-! Strong convergence of cuts controlled on the common energy core. -/

noncomputable section

open Filter Set
open scoped Topology NNReal

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Recognition QG.Spectral
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense

set_option autoImplicit false

/-- Uniform propagation of the priced core norm permits the two-sided
strong Galerkin limit on the whole Hilbert space. -/
theorem broad_galerkin {H : Hilbert} {J : Spectrum H} (hJ : J.nonnegative)
    (A : ℕ → ℝ → Op H) (hA : ∀ n t, (A n t).adjoint = -A n t)
    (hc : ∀ n v, Continuous (fun t => A n t v))
    (hB : ∀ n (a b : ℝ), ∃ M : ℝ≥0, ∀ t ∈ Icc a b, ‖A n t‖ ≤ M)
    {k : ℕ} {T : ℝ → Module.End ℂ (movingEnergyCore J)}
    (hDiff : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s (v : movingEnergyCore J),
      ‖A n s v.1 - (T s v).1‖ ≤ ε * ‖movingCorePower J k v‖) :
    let V n := strongCutEvolution (A n) (hA n) (hc n) (hB n)
    (∀ r t, ∃ M ≥ (0 : ℝ), ∀ n s, s ∈ uIcc r t → ∀ v : movingEnergyCore J,
      ∃ w : movingEnergyCore J, V n r s v.1 = w.1 ∧
        ‖movingCorePower J k w‖ ≤ M * ‖movingCorePower J k v‖) →
    ∃ U : ℝ → ℝ → Unitary H H,
      (∀ r t v, Tendsto (fun n => V n r t v) atTop (𝓝 (U r t v))) ∧
      (∀ r v, U r r v = v) ∧ ∀ r s t v, U s t (U r s v) = U r t v := by
  intro V hProp
  have hTotal : Total (fun v : movingEnergyCore J => v.1) := by
    apply (totalSpan _).mpr
    intro v
    apply mem_closure_of_tendsto (spectrum_Iic_tendsto J v)
    refine Eventually.of_forall fun n => Submodule.subset_span ?_
    have hCore : J.P (Iic (n : ℝ)) v ∈ movingEnergyCore J := by
      apply (Submodule.mem_iInf _).mpr
      intro p
      obtain ⟨z, hz, _⟩ := QG.Scalar.Laboratory.newton_projected_power hJ
        (Nat.cast_nonneg (α := ℝ) p) (Nat.cast_nonneg (α := ℝ) n) v
      exact graphExists.mpr ⟨z, hz⟩
    exact ⟨⟨_, hCore⟩, rfl⟩
  apply exists_strongGalerkin hTotal A hA hc hB
  intro v r t ε hε
  obtain ⟨M, hM, hPropM⟩ := hProp r t
  let price := M * ‖movingCorePower J k v‖
  have hPrice : 0 ≤ price := mul_nonneg hM (norm_nonneg _)
  let δ := ε / (1 + 2 * price)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hDiff δ hδ)
  refine ⟨N, fun n hn m hm s hs => ?_⟩
  obtain ⟨w, hw, hwPrice⟩ := hPropM n s hs v
  change ‖A n s (V n r s v.1) - A m s (V n r s v.1)‖ ≤ ε
  rw [hw]
  calc
    _ ≤ ‖A n s w.1 - (T s w).1‖ + ‖(T s w).1 - A m s w.1‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ δ * ‖movingCorePower J k w‖ + δ * ‖movingCorePower J k w‖ := by
      rw [norm_sub_rev (T s w).1]
      exact add_le_add (hN n hn s w) (hN m (hn.trans hm) s w)
    _ ≤ δ * price + δ * price := by
      have h := mul_le_mul_of_nonneg_left hwPrice hδ.le
      exact add_le_add h h
    _ ≤ δ * (1 + 2 * price) := by linarith
    _ = ε := div_mul_cancel₀ _ (by positivity)

/-- The limiting orbit has the uncut generator as its derivative at its
initial date on each incident core vector. -/
theorem broad_galerkin_deriv {H : Hilbert} {J : Spectrum H}
    (A : ℕ → ℝ → Op H) (hA : ∀ n t, (A n t).adjoint = -A n t)
    (hc : ∀ n v, Continuous (fun t => A n t v))
    (hB : ∀ n (a b : ℝ), ∃ M : ℝ≥0, ∀ t ∈ Icc a b, ‖A n t‖ ≤ M)
    {k : ℕ} {T : ℝ → Module.End ℂ (movingEnergyCore J)}
    (hDiff : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s (v : movingEnergyCore J),
      ‖A n s v.1 - (T s v).1‖ ≤ ε * ‖movingCorePower J k v‖)
    (hT : ∀ v : movingEnergyCore J, Continuous (fun s => (T s v).1))
    (hBound : ∀ v : movingEnergyCore J, ∃ B ≥ (0 : ℝ), ∀ n s, ‖A n s v.1‖ ≤ B)
    {U : ℝ → ℝ → Unitary H H}
    (hU : (∀ r t v, Tendsto (fun n => strongCutEvolution (A n) (hA n) (hc n) (hB n) r t v)
        atTop (𝓝 (U r t v))) ∧
      (∀ r v, U r r v = v) ∧ ∀ r s t v, U s t (U r s v) = U r t v) :
    ∀ (r : ℝ) (v : movingEnergyCore J), HasDerivAt (fun t => U r t v.1) (T r v).1 r := by
  intro r v
  refine broad_cut_derivative (A := A) (g := fun s => (T s v).1)
    (fun n s x => strongCutEvolution_deriv (A n) (hA n) (hc n) (hB n) r s x)
    (fun n x => strongCutEvolution_at (A n) (hA n) (hc n) (hB n) r x)
    (fun t => hU.1 r t v.1) (hT v).continuousAt rfl ?_ (hBound (T r v))
  intro ε hε
  let δ := ε / (1 + ‖movingCorePower J k v‖)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [hDiff δ hδ] with n hn s
  calc
    _ ≤ δ * ‖movingCorePower J k v‖ := hn s v
    _ ≤ δ * (1 + ‖movingCorePower J k v‖) :=
      mul_le_mul_of_nonneg_left (by linarith) hδ.le
    _ = ε := div_mul_cancel₀ _ (by positivity)

end QG.Scalar.Dynamics.Radiation
