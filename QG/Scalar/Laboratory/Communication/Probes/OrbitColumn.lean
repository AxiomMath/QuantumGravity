import QG.Scalar.Fields.SplitStress.LabSplitGram

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {H : Hilbert}

/-- After removing the coherent displacement, the three mutually
orthogonal contributions are a quadratic vacuum column, an ordinary
one-particle column and a multiple of the vacuum. -/
def OrbitColumn (S : Sectors H) (k d : Amp) (m : ℝ) (q y : H.E) : Prop :=
  Amplitude d ∧ ⟪S.vac, q⟫_ℂ = 0 ∧
    (∀ {f : Amp}, Amplitude f → ∀ {A : Spectrum H},
      Stone A (fun t => S.displacement (t • f)) →
      ∀ {v : H.E}, Graph A.operator S.vac v → ⟪v, q⟫_ℂ = 0) ∧
    ∃ (F : Spectrum H) (u : H.E), Stone F (fun t => S.displacement (t • d)) ∧
      Graph F.operator S.vac u ∧
      y = Complex.exp (pairAmp k k / 2) • S.displacement k (q + u + m • S.vac)

theorem OrbitColumn.gram {S : Sectors H} {k d e : Amp}
    {m l : ℝ} {q r y z : H.E} (hy : OrbitColumn S k d m q y)
    (hz : OrbitColumn S k e l r z) :
    ⟪y,z⟫_ℂ = (⟪q,r⟫_ℂ + pairAmp d e + (m : ℂ) * l) * Complex.exp (pairAmp k k) := by
  obtain ⟨hd, hqVac, hqOrth, F, u, hF, hu, hyEq⟩ := hy
  obtain ⟨he, hrVac, hrOrth, G, v, hG, hv, hzEq⟩ := hz
  have hVacOrdinary {f : Amp} (hf : Amplitude f) {A : Spectrum H}
      (hA : Stone A (fun t => S.displacement (t • f))) {w : H.E}
      (hw : Graph A.operator S.vac w) : ⟪S.vac, w⟫_ℂ = 0 := by
    obtain ⟨w', hw', hSymbol⟩ := ordinary_vacuum_graph S hf hA
    rw [graphUnique hw hw']
    simpa [Sectors.vac, pairAmp] using hSymbol zero_amplitude
  have hReverse {a b : H.E} (h : ⟪a, b⟫_ℂ = 0) : ⟪b, a⟫_ℂ = 0 := by
    rw [← inner_conj_symm, h, map_zero]
  have hVac : ⟪S.vac, S.vac⟫_ℂ = 1 := by
    simp [inner_self_eq_norm_sq_to_K, S.vac_norm]
  have hGram : ⟪q + u + m • S.vac, r + v + l • S.vac⟫_ℂ =
      ⟪q, r⟫_ℂ + pairAmp d e + (m : ℂ) * l := by
    rw [← Complex.coe_smul m, ← Complex.coe_smul l]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, hrVac, hReverse hqVac, hReverse (hqOrth he hG hv), hrOrth hd hF hu,
      hVacOrdinary he hG hv, hReverse (hVacOrdinary hd hF hu),
      labSplitGram_vacuum S hd he hF hG hu hv, hVac, mul_one, mul_zero, zero_add, add_zero]
    rw [mul_comm (l : ℂ) (m : ℂ)]
  have hScale : conj (Complex.exp (pairAmp k k / 2)) * Complex.exp (pairAmp k k / 2) =
      Complex.exp (pairAmp k k) := by
    rw [← Complex.exp_conj, map_div₀, map_ofNat, pair_conj, ← Complex.exp_add]
    congr 1
    ring
  rw [hyEq, hzEq, inner_smul_left, inner_smul_right, (S.displacement k).inner_map_map,
    hGram, ← mul_assoc, hScale, mul_comm]

end QG.Scalar.Measurements.Laboratory
