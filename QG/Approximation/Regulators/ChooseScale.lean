import QG.Approximation.Regulators.BlockChecks

/-! Choose the endpoint and the common scale. The first matrix test, the old comparisons, both floors, a uniform strict cap, and the coefficient prices all precede the interpolation. -/

noncomputable section
open Filter Finset
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Geometry QG.Oscillator

variable {c : Constants} {A : Counts} {P : WeightedAxes} {C : Chart c} {β : Series}
    {r : Permanent c} {t : BlockTests} {J D i a b : ℕ} {μ : ℝ}

def Room (r : Permanent c) (A : Counts) (M : AtCounts a b A) (J D : ℕ) (μ : ℝ) :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ θ,
    quadratic c.quantum (coordinates (A.g+A.s)) (r.here A θ).r (weyl c.hbar (M θ)) +
      μ * (r.here A θ).cost (J/2) (D/2) + ε ≤ (r.here A θ).limit

theorem Permanent.room {M : AtCounts a b A} (h : SymbolFamily M)
    (hv : r.Valid A M) (J D : ℕ) : ∀ᶠ μ in 𝓝[>] (0:ℝ), Room r A M J D μ := by
  obtain ⟨l,hl⟩ := r.band A
  obtain ⟨ε,hε,he⟩ := r.slack h hv
  have hε' : 0 < ε/2 := by positivity
  filter_upwards [self_mem_nhdsWithin,small_cost hε'
    (bandCost c.hbar (A.g+A.s) (J/2) (D/2) l)] with μ hμ hm
  refine ⟨ε/2,hε',fun θ => ?_⟩
  have hb := bandCost_bound (g := r.here A θ) (hl (A.box θ) rfl) (J/2) (D/2)
  have hu := (mul_le_mul_of_nonneg_left hb (le_of_lt (show 0 < μ from hμ))).trans_lt hm
  linarith only [hu,he θ]

def RadialCost (c : Constants) (A : Counts) (i J D : ℕ) (μ : ℝ) :=
  μ * ∑ j ∈ Ioc (J/2) (D/2), radialCeiling c.hbar (A.g+A.s) j (i+1) < Cutoffs.dyadic (i+1)

theorem small_radial_costs (c : Constants) (i J D : ℕ) :
    ∀ᶠ μ in 𝓝[>] (0:ℝ), ∀ A : Counts, A.index ≤ i → RadialCost c A i J D μ :=
  eventually_counts i (P := fun A => RadialCost c A i J D) fun A _ =>
    small_cost (by unfold Cutoffs.dyadic; positivity) _

structure Ready (r : Permanent c) (P : WeightedAxes) (C : Chart c) (t : BlockTests)
    (β : Series) (i J D : ℕ) (U : EnvelopeSymbols i) (μ : ℝ) : Prop where
  adjusted : Adjustment (i+1) (i+1) J U
  degree : ∀ θ, (U θ).totalDegree < D
  old : ∀ A : Counts, A.index ≤ i → ∀ θ, InnerBox (i+1) θ → onCount A U θ = 0
  valid : ∀ A : Counts, A.index ≤ i+1 → r.Valid A (baseFamily P C β J U A)
  room : ∀ A : Counts, A.index ≤ i+1 → Room r A (baseFamily P C β J U A) J D μ
  costs : ∀ A : Counts, A.index ≤ i → LayerCosts c A J D μ
  radial : ∀ A : Counts, A.index ≤ i → RadialCost c A i J D μ
  retain : t.Retains P C β i J D μ
  first : ∀ θ e, Within c (Counts.visit i) J D e →
    t.first ((Counts.visit i).box θ) (addPairs c J D μ
      (weyl c.hbar (baseFamily P C β J U (Counts.visit i) θ)) e)

theorem CanCompare.prepare (h : CanCompare r P C t) (hv : Active r P C β i J)
    (he : Even J) (hj : 4 ≤ J) :
    ∃ D, Even D ∧ J < D ∧ ∃ U μ, 0 < μ ∧ Ready r P C t β i J D U μ := by
  obtain ⟨U,hu,hn,hv',hz⟩ := hv.extend he h.refit (h.newest i J he hj)
  obtain ⟨k,hk⟩ := hu.box.family.degree
  let D := 2 * (k + J + 1)
  have hd : Even D := even_two_mul _
  have hJ : J < D := by unfold D; omega
  have hdU (θ) : (U θ).totalDegree < D := (hk θ).trans_lt (by unfold D; omega)
  have hM (θ) : (baseFamily P C β J U (Counts.visit i) θ).totalDegree < D := by
    unfold baseFamily onCount
    exact (MvPolynomial.totalDegree_add _ _).trans_lt (max_lt
      ((jetSymbol_degree ..).trans_lt hJ) ((resize_degree _).trans_lt (hdU θ)))
  have hb : ∀ᶠ μ in 𝓝[>] (0:ℝ), ∀ A : Counts, A.index ≤ i+1 →
      Room r A (baseFamily P C β J U A) J D μ :=
    eventually_counts (i+1) (P := fun A μ => Room r A (baseFamily P C β J U A) J D μ)
      fun A ha => Permanent.room (base_polynomial P C β hu A).family (hv' A ha) J D
  have hm : ∀ᶠ μ in 𝓝[>] (0:ℝ), 0 < μ := self_mem_nhdsWithin
  have hc := (small_layer_costs c i J D).and (small_radial_costs c i J D)
  obtain ⟨μ,hμ,hroom,⟨hcost,hrad⟩,hret,hfirst⟩ := (hm.and (hb.and (hc.and
    ((h.old β i J D hv he hj hd hJ).and (hn D hd hJ hM))))).exists
  exact ⟨D,hd,hJ,U,μ,hμ,hu,hdU,hz,hv',hroom,hcost,hrad,hret,hfirst⟩

end QG.Approximation
