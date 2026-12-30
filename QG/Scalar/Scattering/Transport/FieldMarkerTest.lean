import QG.Scalar.Scattering.Transport.FieldCutTest
import QG.Scalar.Scattering.Transport.FieldMarkerPhase
import QG.Scalar.Scattering.Transport.FieldFiniteFibre

/-! A scalar cut test from finite-dimensional sections in relative marker coordinates. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate ENNReal Topology

namespace QG.Scalar.Scattering

open ScalarModel Canonical.CellFrame

open private fieldMarkerChart fieldMarkerChart_measurePreserving
  from QG.Scalar.Scattering.Transport.FieldMarkerPhase

set_option autoImplicit false

/-- A bounded test sequence whose relative marker sections lie in a common
finite-dimensional subspace at almost every spectator and total momentum
defines a Cartesian cut test. -/
theorem FieldCutTest.of_marker (c : Constants) (g m n : ℕ) (hm : 2 ≤ m)
    (v : ℕ → Shell (m+1+n) → ℂ) (hv : ∀ j, MemLp (v j) 2 volume)
    (hbound : ∃ C : ℝ, ∀ j, (∫ q, ‖v j q‖ ^ 2) ≤ C)
    (hfinite :
      ∀ᵐ b : Shell n × Space3 ∂(volume : Measure (Shell n)).prod (volume : Measure Space3),
        ∃ V : Submodule ℂ (Lp ℂ 2 (volume : Measure (Shell m))), FiniteDimensional ℂ V ∧
          ∀ j, ∃ z ∈ V, ∀ᵐ u ∂(volume : Measure (Shell m)),
            z u = v j (Fin.append (atSpatial c b.2 u) b.1)) :
    FieldCutTest c g v := by
  refine ⟨hv, fun f hf hL t ht s => ?_⟩
  let σ := (volume : Measure (Shell n)).prod (volume : Measure Space3)
  let ρ := (volume : Measure (Shell m))
  let μ := Real.toNNReal ((c.hbar ^ 3)⁻¹) • σ
  let A := fieldMarkerChart c m n
  have hA : MeasurePreserving A (μ.prod ρ) volume := by
    change MeasurePreserving A ((ENNReal.ofReal ((c.hbar ^ 3)⁻¹) • σ).prod ρ) volume
    rw [Measure.prod_smul_left]
    exact fieldMarkerChart_measurePreserving c m n
  have hμ : μ ≪ σ := Measure.smul_absolutelyContinuous
  have hIntegral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : Shell (m+1+n) → E}
      (ha : AEStronglyMeasurable a volume) : (∫ z, a (A z) ∂μ.prod ρ) = ∫ q, a q := by
    have ha' : AEStronglyMeasurable a ((μ.prod ρ).map A) := hA.map_eq.symm ▸ ha
    rw [← integral_map hA.measurable.aemeasurable ha', hA.map_eq]
  obtain ⟨d, hd, hD⟩ := hf.majorant s
  let u' (j : ℕ) (z : (Shell n × Space3) × Shell m) := f (t j) (A z) s
  let v' (j : ℕ) (z : (Shell n × Space3) × Shell m) := v j (A z)
  have hu' (j : ℕ) : MemLp (u' j) 2 (μ.prod ρ) := (hL (t j) s).comp_measurePreserving hA
  have hv' (j : ℕ) : MemLp (v' j) 2 (μ.prod ρ) := (hv j).comp_measurePreserving hA
  have hdom' : ∃ d' : (Shell n × Space3) × Shell m → ℝ, MemLp d' 2 (μ.prod ρ) ∧
      ∀ j, ∀ᵐ z ∂μ.prod ρ, ‖u' j z‖ ≤ d' z :=
    ⟨d ∘ A, hd.comp_measurePreserving hA, fun j => hA.quasiMeasurePreserving.ae (hD (t j))⟩
  have hbound' : ∃ C : ℝ, ∀ j, (∫ z, ‖v' j z‖ ^ 2 ∂μ.prod ρ) ≤ C := by
    obtain ⟨C, hC⟩ := hbound
    refine ⟨C, fun j => ?_⟩
    have hSq := (memLp_two_iff_integrable_sq_norm (hv j).aestronglyMeasurable).mp (hv j)
    exact (hIntegral hSq.aestronglyMeasurable).le.trans (hC j)
  have hweak' : ∀ᵐ b ∂μ, ∀ z : Shell m → ℂ, MemLp z 2 ρ →
      Tendsto (fun j => ∫ u, conj (z u) * u' j (b,u) ∂ρ) atTop (𝓝 0) := by
    apply hμ.ae_le
    filter_upwards [fieldCutPhase_markerPairing_tendsto c hm hf ht] with b hb
    exact fun z hz => hb z hz s
  have hfinite' : ∀ᵐ b ∂μ, ∃ V : Submodule ℂ (Lp ℂ 2 ρ), FiniteDimensional ℂ V ∧
      ∀ j, ∃ z ∈ V, ∀ᵐ u ∂ρ, z u = v' j (b,u) := hμ.ae_le hfinite
  refine (fieldFiniteFibre_pair_tendsto u' v' hu' hv' hdom' hbound' hweak' hfinite').congr fun j => ?_
  have hConj := Complex.continuous_conj.comp_aestronglyMeasurable (hv j).aestronglyMeasurable
  exact hIntegral (hConj.mul (hL (t j) s).aestronglyMeasurable)

end QG.Scalar.Scattering
