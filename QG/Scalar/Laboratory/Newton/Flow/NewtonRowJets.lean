import QG.Scalar.Laboratory.Newton.Flow.NewtonMiddleJets
import QG.Scalar.Laboratory.Newton.Flow.NewtonMiddlePair
import QG.Scalar.Laboratory.Newton.Densities.NewtonScaledProduct
import QG.Scalar.Laboratory.Newton.Densities.NewtonScaledRow

/-! The full rescaled cutoff rows have uniform strong jets and a
weak Hessian price independent of the compact ratio interval. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Fields Scattering Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open Geometry.Dirichlet
open private edge_parameters from QG.Scalar.Fields.Newton.Angular.NewtonEdgeLimit
open private strongFree strongFree_hasFDerivAt
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace

theorem NewtonJets.lower {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {x : X} {f : X → Y} {C : ℝ} {m n : ℕ}
    (h : NewtonJets n x f C) (hmn : m ≤ n) :
    NewtonJets m x f C :=
  ⟨h.smooth,fun i hi => h.bound i (hi.trans hmn)⟩

theorem NewtonKernelJets.lower {x : E} {f : E → ℝ} {A B C : ℝ} {m n : ℕ}
    (h : NewtonKernelJets n x f A B C) (hmn : m ≤ n) :
    NewtonKernelJets m x f A B C :=
  ⟨h.derivative,h.value.lower hmn,h.gradient.lower hmn,
    fun v => (h.first v).lower hmn,fun v w => (h.second v w).lower hmn,h.nonneg⟩

/-- All fitted rows are smooth and representable on the entire phase.
Jet prices are asserted where the scaled point fits the Taylor ball. -/
theorem newton_row_jets (c : Constants) {T : ℝ} (hT : 0 < T) :
    ∃ r K M : ℝ, 0 < r ∧ 0 < K ∧ 0 < M ∧
      ∀ {x : Realized c} {U : RadialDelay.UpperMesh} {a C₀ : ℝ}
        {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c U)
        {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀),
        let t := T * Real.sqrt a
        t ≤ r → K*t^7 ≤ P.b₀*a^3 → P.b₀*a^3 ≤ 1 →
        Tendsto b atTop atTop → Tendsto ℓ atTop atTop →
        ∀ (S : ℝ) (k : ℕ), ∃ B > (0:ℝ),
          ∀ᶠ i : ℕ in atTop, ∀ {L : ℝ} (hL : 0 < L), L/scale i ∈ Icc 1 S →
            let D := newtonPhaseDilation (div_pos hL (by unfold scale; positivity : 0 < scale i))
            let f := newtonPhysicalRow d P hL i
            NewtonKernelPair f ∧ ∀ z : E, ‖D z‖ ≤ t →
              NewtonKernelJets 0 z f B B (M * Real.sqrt a) ∧ NewtonKernelJets k z f B B B := by
  obtain ⟨r,K,V,hr,hK,hV,middle⟩ := newton_middle_jets c
  obtain ⟨M,hM,product⟩ := newton_scaled_product c hT hK
  refine ⟨min r 1,V,M,lt_min hr zero_lt_one,hV,hM,?_⟩
  intro x U a C₀ m b ℓ d A P t htr hVt hBudget hb hℓ S k
  have ht := mul_pos hT (Real.sqrt_pos.mpr A.a_pos)
  obtain ⟨htr',ht₁⟩ := le_min_iff.mp htr
  obtain ⟨W,hW,price⟩ := middle k
  obtain ⟨B,hB,scalePrice⟩ := product A.a_pos ht₁ S k hW
  have stage : Tendsto (fun i => d.windows.stage (scale i)) atTop atTop :=
    d.windows.unbounded.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  have hb' : Tendsto (fun i => (b (d.windows.stage (scale i)) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hb.comp stage)
  have hβ := (edge_parameters a stage).2
  refine ⟨B,hB,?_⟩
  filter_upwards [eventually_ge_atTop m,stage.eventually_ge_atTop (k+2),
    (hℓ.comp stage).eventually_ge_atTop 1,hβ.eventually_lt_const ht,
    (tendsto_inv_atTop_zero.comp hb').eventually_lt_const ht,
    stage.eventually (newton_cut_middle_pair d P hℓ)]
    with i hi hk hWidth hBias hReserve hPair L hL hs D f
  let j : {j : ℕ // P.first ≤ j} := ⟨d.windows.stage (scale i),(P.onset i hi).choose⟩
  let F (y : E) := newtonMassCut c a (strongFree y) * newtonPhysicalMiddle d P j y
  have pair : NewtonKernelPair F := hPair j.property
  have hf : f = fun z => (L/scale i)⁻¹ * F (D z) := newton_scaled_row d P hL hi
  rw [hf]
  refine ⟨NewtonKernelPair.of_exists fun z => ⟨_,
    newton_dilated_pair (zero_lt_one.trans_le hs.1) (pair (D z))⟩,?_⟩
  intro z hz
  obtain ⟨low,high⟩ := price d P ht htr' hVt hBudget j hk hWidth hBias.le hReserve.le (D z) hz
  obtain ⟨⟨_,_,h0⟩,h⟩ := scalePrice hs.1 hs.2 pair hz low high
  have h' := h.lower (Nat.zero_le k)
  exact ⟨⟨h'.derivative,h'.value,h'.gradient,h'.first,h0.second,h0.nonneg⟩,h⟩

end QG.Scalar.Laboratory
