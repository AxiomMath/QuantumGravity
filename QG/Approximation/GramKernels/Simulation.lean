import QG.Approximation.GramKernels.SettledBands
import QG.Approximation.GramKernels.GaugeOrbit

/-! Uniform real signed orthonormal approximation in one occupation band. The same sites, lines and band serve every pair of tested mixed columns. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Boson

variable {c : Constants} {C : Continuum c.hbar} {S : Sectors C.H} {L : LabelLists}
    {l : ℕ → ℕ} {k : ℕ}

theorem simulates (P : WeightedAxes) (a : PricedLists (c := c) C.D L l)
    (ha : SmoothActions C.D C.D.energy) (hg : ExpGrowth C.D)
    (hp : LetterSymmetries S C.D.S) (j : ℕ) (d : Levels k) (v : Fin k → C.H.E)
    (ho : Orthonormal ℂ v) (hv : ∀ i, v i ∈ admissible C.D S (d.sign i)) :
    Simulates c P (current C.D) L j d v := by
  apply Simulates.ofOrbit
  intro ε he
  have ht := a.orbit.tame.small j (v := v) (fun i => (hv i).1)
  obtain ⟨δ,hδ,hd⟩ := settle_bands ht ho c P d k le_rfl he
  obtain ⟨N,hN⟩ := band_grams (C := C) P a.orbit L.orbit_mirrors ha hg hp j d hv hδ
  refine ⟨N,fun B hb => ?_⟩
  obtain ⟨r,f,hf,hc⟩ := hN B hb
  obtain ⟨u,hu,ho,hg⟩ := hd hf hc
  exact ⟨r,u,⟨hu.varies,fun θ => ⟨(ho θ).complete,hu.band θ,hu.signed θ⟩⟩,hg⟩

theorem prepare_priced (P : WeightedAxes) (a : PricedLists (c := c) C.D L l)
    (ha : SmoothActions C.D C.D.energy) (hg : ExpGrowth C.D)
    (hp : LetterSymmetries S C.D.S) {Z : Cutoffs.Values C.H}
    (hz : Cutoffs.Runs C.D Z) : Prepares c P Z L.samples :=
  prepares_from_grams (continuum_dimension (c := c) P C) (a.matrix hp hz)
    (fun j _ _ d v => simulates (C := C) P a ha hg hp j d v)

end QG.Approximation
