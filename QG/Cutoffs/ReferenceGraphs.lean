import QG.Cutoffs.ReferenceModel
import QG.Spectral.Continuous

/-! The benchmark is specified by its columns. The reference core
fixes the operator and hence all flights, even if the spectral
calculus came from a different construction. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Oscillator Spectral QG.Approximation Recognition

variable {H : Hilbert} {ι : Type} {A E : Spectrum H}

theorem sameMatrixOperator {b : HilbertBasis ι ℂ H.E} {T : ι → ι → ℂ}
    (ha : MatrixColumns A.operator b T) (he : MatrixColumns E.operator b T)
    (hc : IsGraphCore A.operator (Submodule.span ℂ (Set.range b) : Set H.E)) :
    A.operator = E.operator := by
  have hA : IsSelfAdjoint A.operator := A.real id measurable_id
  have hE : IsSelfAdjoint E.operator := E.real id measurable_id
  have sub (x y : H.E) (h : Graph E.operator x y) : Graph A.operator x y := by
    apply (hc.test hA x y).mpr
    intro v hv w hw
    obtain ⟨s,f,rfl⟩ := exists_basis_sum b hv
    obtain ⟨u,hu,hu'⟩ := ha.action s f
    obtain ⟨z,hz,hz'⟩ := he.action s f
    have heq : u = z :=
      b.repr.injective (lp.ext (funext fun i => (hu' i).trans (hz' i).symm))
    rw [graphUnique hw hu,heq]
    exact symmetricPair (symmetricOfSelfAdjoint hE) h hz
  apply graphExt
  exact fun x y => ⟨fun h => (selfAdjointGraph hE x y).mpr fun v w hw =>
    symmetricPair (symmetricOfSelfAdjoint hA) h (sub v w hw),sub x y⟩

theorem sameFlights (he : A.operator = E.operator) (z : Date) :
    Oscillator.flight A z = Oscillator.flight E z := by
  let f (x : ℝ) := Complex.exp (-z.val * (max 0 x : ℝ))
  have hf : IsBoundedBorel f := by
    refine ⟨by unfold f; fun_prop,1,fun x => ?_⟩
    simpa only [flightFactor,zero_div,Complex.ofReal_zero,mul_zero,add_zero] using
      flightBound z 1 0 x
  have h := inverseAtI A
  rw [he] at h
  have hr := h.unique (inverseAtI E)
  ext v
  have ht : ∀ x, Tendsto (fun _ : ℕ => A.bounded (inverseShift id) x) atTop
      (𝓝 (E.bounded (inverseShift id) x)) := by rw [hr]; exact fun _ => tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds (boundedContinuousLimits
    (A := fun _ : ℕ => A) (B := E) ht (show Continuous f by unfold f; fun_prop) hf v)

variable {hbar : ℝ} {g s : ℕ} (hh : 0 < hbar)
    (B : Resolution g s) (U : H.E ≃ₗᵢ[ℂ] Osc (g+s))

theorem sameProducts (he : A.operator = E.operator) (p : List ProductLetter) :
    productGraph hh B U A p = productGraph hh B U E p := by
  have step (q : ProductLetter) :
      productStep hh B U A q = productStep hh B U E q := by
    funext x y
    cases q with
    | generator => rw [productStep,productStep,he]
    | time ζ => rw [productStep,productStep,sameFlights he]
    | displacement | field => rfl
  induction p with
  | nil => rfl
  | cons q p ih =>
    funext x y
    rw [productGraph,productGraph,ih,step]

variable {c : Constants} {L : Bands} {a : Site} {P : WeightedAxes}
    {x : Outcome (oscillatorSpace (a.g+a.s))}

theorem benchmarkOperator (P : WeightedAxes)
    (hx : (L.input (counts a)).Benchmark c (L.δ (counts a)) (siteParameters a) x) :
    (bandLaw c P L a).dyn.energy.operator = x.energy.operator :=
  let h := bandModel c P L a
  sameMatrixOperator (A := (bandLaw c P L a).dyn.energy) (E := x.energy)
    h.benchmark.columns hx.columns h.core

theorem benchmarkColumns (P : WeightedAxes)
    (hx : (L.input (counts a)).Benchmark c (L.δ (counts a)) (siteParameters a) x) :
    computed c.quantum (P.basis a) (coordinates (a.g+a.s)) x = bandColumns c P L a := by
  have hr := bandModel c P L a
  have hv : x.vacuum = (bandLaw c P L a).dyn.S.vacuum :=
    hx.vacuum.trans hr.benchmark.vacuum.symm
  funext n w z
  apply computed_eq
  rw [hv,← sameProducts _ _ _ (benchmarkOperator P hx)]
  exact run_graph hr.runs hr.displacement hr.field w z

end QG.Cutoffs
