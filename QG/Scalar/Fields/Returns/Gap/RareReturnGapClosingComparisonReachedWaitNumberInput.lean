import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitGenerator

/-! Test the pre-kick Duhamel residual in the joint energy and occupation graph. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

open private response_uniform_cuts_graph from QG.Scalar.Fields.Probes.Moments.ResponseWeightedClockComparison

variable {c : Constants} {x : Realized c}

/-- The compensated pre-kick residual can be measured in any maximal
spectral power graph. Apply the signed Duhamel bound in Hilbert norm
after each bounded cut of that graph, at the same endpoint. -/
theorem rareReturn_closing_wait_transport_graph (P : Spectrum x.H) (L t p : ℝ)
    {v v' : x.H.E} (hv : Graph x.F.energy.operator v v') (Q : Op x.H)
    {M : ℝ} (hM : 0 ≤ M) (source primitive : ℝ → x.H.E) :
    let U := x.J.trans x.energyMap
    let D := (x.F.scaling L).symm
    (∀ σ ∈ Icc (0 : ℝ) 1, HasDerivAt primitive ((-t / c.hbar) • (Complex.I • source σ)) σ) →
    (∀ σ ∈ Icc (0 : ℝ) 1, ∃ a : x.H.E,
      Graph x.F.energy.operator (U (x.F.free (t*σ) v)) a ∧
      P.graphBound p (Q (D (x.F.free (t-t*σ) (a - U (x.F.free (t*σ) v'))) - source σ)) M) →
    P.graphBound p
      (Q (D (x.F.free t (U v) - U (x.F.free t v)) - (primitive 1 - primitive 0)))
      (|t| / c.hbar * M) := by
  intro U D hPrim hGap
  apply response_uniform_cuts_graph P (powerMeas p) _
    (mul_nonneg (div_nonneg (abs_nonneg _) c.quantum.le) hM)
  intro k
  let B := P.bounded (cut (powerSymbol p) k)
  have hCut {r z : x.H.E} (hz : Graph (P.power p) r z) : ‖B r‖ ≤ ‖z‖ := by
    dsimp only [B]
    rw [(graphBandIff P (powerMeas p)).mp hz k, ← boundedInd P (bandMeas (powerMeas p) k)]
    have hNorm : ‖P.bounded (ind (band (powerSymbol p) k))‖ ≤ 1 :=
      boundedNorm _ (indBB (bandMeas (powerMeas p) k)) zero_le_one (fun e => by
        by_cases he : e ∈ band (powerSymbol p) k <;> simp [ind, he])
    simpa only [one_mul] using (P.bounded _).le_of_opNorm_le hNorm z
  have hZero (r : x.H.E) : Graph (x.F.energy.power 0) r r := (powerZero _ _ _).mpr rfl
  obtain ⟨u, hu, huN⟩ :=
    rareReturn_closing_wait_transport_source L t 0 hv (B.comp Q) hM source primitive hPrim
      (fun σ hσ => by
        obtain ⟨a, ha, z, hz, hzN⟩ := hGap σ hσ
        exact ⟨a, ha, _, hZero _, (hCut hz).trans hzN⟩)
  rw [powerZero] at hu
  exact hu.symm ▸ huN


/-- A graph identification and a joint moment for the installed-generator
remainder suffice on the same reached orbit. The compensated primitive
uses the physical remaining wait and the installed energy map. -/
theorem rareReturn_closing_wait_installed_graph (P : Spectrum x.H) (L t p : ℝ)
    {v v' : x.H.E} (hv : Graph x.F.energy.operator v v') (Q : Op x.H)
    {M : ℝ} (hM : 0 ≤ M) (trial : ℝ → x.H.E) :
    let U := x.J.trans x.energyMap
    let D := (x.F.scaling L).symm
    let carry (σ : ℝ) (u : x.H.E) := D (x.F.free (t-t*σ) (x.energyMap u))
    let source (σ : ℝ) := carry σ (trial σ)
    Continuous source →
    (∀ σ ∈ Icc (0 : ℝ) 1, ∃ e,
      Graph x.D.energy.operator (x.J (x.F.free (t*σ) v))
        (x.J (x.F.free (t*σ) v') + trial σ + e) ∧
      P.graphBound p (Q (carry σ e)) M) →
    P.graphBound p
      (Q (D (x.F.free t (U v) - U (x.F.free t v)) -
        ∫ σ in (0 : ℝ)..1, (-t/c.hbar) • (Complex.I • source σ)))
      (|t| / c.hbar * M) := by
  intro U D carry source hSource hLocal
  let primitive (a : ℝ) := ∫ σ in (0 : ℝ)..a, (-t/c.hbar) • (Complex.I • source σ)
  have hPrim (σ : ℝ) (_hσ : σ ∈ Icc (0 : ℝ) 1) :
      HasDerivAt primitive ((-t/c.hbar) • (Complex.I • source σ)) σ :=
    rareReturn_closing_source_primitive t source hSource σ
  have hL (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) : ∃ a,
      Graph x.F.energy.operator (U (x.F.free (t*σ) v)) a ∧
      P.graphBound p (Q (D (x.F.free (t-t*σ) (a - U (x.F.free (t*σ) v'))) - source σ)) M := by
    obtain ⟨e, he, hErr⟩ := hLocal σ hσ
    let a := x.energyMap (x.J (x.F.free (t*σ) v') + trial σ + e)
    refine ⟨a, (transportGraph (sharpReturn_energy_transport x) freqMeas _ _).mp he, ?_⟩
    have hEq : D (x.F.free (t-t*σ) (a - U (x.F.free (t*σ) v'))) - source σ = carry σ e := by
      simp only [a, U, D, carry, source, LinearIsometryEquiv.trans_apply, map_add, map_sub]
      abel
    rwa [hEq]
  have hResult :=
    rareReturn_closing_wait_transport_graph P L t p hv Q hM source primitive hPrim hL
  simpa only [primitive, intervalIntegral.integral_same, sub_zero] using hResult

end QG.Scalar.Fields
