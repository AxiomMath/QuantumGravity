import QG.Scalar.Fields.Newton.Profiles.NewtonProfileJets
import QG.Spectral.Powers

/-! Taylor expansions of bounded Newton profiles on spectral graph columns. -/

noncomputable section

open Filter MeasureTheory
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

theorem newtonColourLogFactor_abs_le_one (δ a j q : ℝ) :
    |newtonColourLogFactor δ a j q| ≤ 1 :=
  newtonColourCut_bound δ a j q 0

theorem newtonColourAffineFactor_abs_le_one (δ j y : ℝ) :
    |newtonColourAffineFactor δ j y| ≤ 1 :=
  newtonColourCut_bound δ 0 j 0 y

/-- The spectral Taylor polynomial uses the given centered graph columns.
The next centered column controls the remainder in the Hilbert norm. -/
theorem newton_profile_taylor {H : Hilbert} (A : Spectral H ℝ)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hb : IsBoundedBorel (fun q => (χ q : ℂ)))
    (n : ℕ) {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ z, ‖iteratedDeriv (n+1) χ z‖ ≤ M)
    (a : ℝ) (v : H.E) (u : ℕ → H.E)
    (hu : ∀ i ≤ n+1, Graph (A.mult ((fun q : ℝ => ((q-a : ℝ) : ℂ))^i)) v (u i)) :
    ‖A.bounded (fun q => (χ q : ℂ)) v -
        ∑ i ∈ Finset.range (n+1), ((iteratedDeriv i χ a / i.factorial : ℝ) : ℂ) • u i‖ ≤
      M * ‖u (n+1)‖ := by
  let d (q : ℝ) : ℂ := ((q-a : ℝ) : ℂ)
  let g (q : ℝ) : ℂ := (χ q : ℂ)
  let c (i : ℕ) : ℂ := ((iteratedDeriv i χ a / i.factorial : ℝ) : ℂ)
  let P := ∑ i ∈ Finset.range (n+1), c i • d^i
  let w := ∑ i ∈ Finset.range (n+1), c i • u i
  have hd : Measurable d := (measurable_id.sub_const a).complex_ofReal
  have hPoly (s : Finset ℕ) (hs : ∀ i ∈ s, i ≤ n+1) :
      Measurable (∑ i ∈ s, c i • d^i) ∧
        Graph (A.mult (∑ i ∈ s, c i • d^i)) v (∑ i ∈ s, c i • u i) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨measurable_const, by simpa only [Pi.zero_def, zero_smul] using graphConst A v 0⟩
    | @insert i s hi ih =>
      have hdi := hd.pow_const i
      have hmi := hdi.const_smul (c i)
      have hgi := graphSmul hdi (hu i (hs i (Finset.mem_insert_self i s))) (c i)
      obtain ⟨hms, hgs⟩ := ih (fun k hk => hs k (Finset.mem_insert_of_mem hk))
      simp only [Finset.sum_insert hi]
      exact ⟨hmi.add hms, graphAdd hmi hms hgi hgs⟩
  have hRange (i : ℕ) (hi : i ∈ Finset.range (n+1)) : i ≤ n+1 := (Finset.mem_range.mp hi).le
  obtain ⟨hPm, hPG⟩ := hPoly (Finset.range (n+1)) hRange
  have hGraph : Graph (A.mult (g-P)) v (A.bounded g v - w) := by
    apply (graphAddIff (hb.1.sub hPm) hPm hPG).mp
    rw [sub_add_cancel, sub_add_cancel]
    exact graphBounded A hb v
  have hDom (q : ℝ) : ‖(g-P) q‖ ≤ M * ‖(d^(n+1)) q‖ := by
    have hPq : P q =
        ((∑ i ∈ Finset.range (n+1), iteratedDeriv i χ a / i.factorial * (q-a)^i : ℝ) : ℂ) := by
      simp only [P, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.pow_apply, c, d,
        Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
    simpa only [Pi.sub_apply, hPq, g, Pi.pow_apply, norm_pow, d, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] using newton_profile_remainder χ hχ n hM a q
  obtain ⟨z, hz, hNorm⟩ := graphOfDomination (hb.1.sub hPm) (hd.pow_const (n+1))
    (hu (n+1) le_rfl) hM₀ (Eventually.of_forall hDom)
  rw [graphUnique hz hGraph] at hNorm
  exact hNorm

end QG.Scalar.Fields
