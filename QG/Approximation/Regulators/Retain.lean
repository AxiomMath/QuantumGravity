import QG.Approximation.Regulators.Arrival

/-! Retain each original test and impose the entire growing list through the current visit, with a common strength for all intermediate degrees. -/

noncomputable section
open Filter Finset
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral

variable {c : Constants} {P : WeightedAxes} {C : Chart c} {β : Series}
    {J i D : ℕ} {L : Bands}

theorem Counts.square (A : Counts) (i : ℕ) (θ : Box i i) : InBox i (A.box θ) :=
  (A.box_mem θ).mono (max_le le_rfl le_rfl)

def retainsAt (c : Constants) (A : Counts) (P : WeightedAxes) (C : Chart c)
    (β : Series) (L : Bands) (t : Demand) (i J D : ℕ) (μ : ℝ) :=
  ∀ d ∈ Ioc J D, Even d → ∀ θ : Box (i+1) (i+1), ∀ e, Within c A J D e →
    let T := jetBox P C β J A θ
    laterTest (A := A) ((L.permanent c).here A θ) t i T (addPairs c J d μ T e)

theorem retain (hv : Active (L.permanent c) P C β i J)
    (he : Even J) (hj : 4 ≤ J) (A : Counts) (hA : A.index ≤ i) (t : Demand) (D : ℕ) :
    ∀ᶠ μ in 𝓝[>] (0:ℝ), retainsAt c A P C β L t i J D μ := by
  obtain ⟨σ,ht⟩ := hv A hA
  have ho := jet_control P C β (L.permanent c) A he hj (a := i+1) (b := i+1)
    (fun θ => ht (A.box θ) rfl (A.square _ θ))
  unfold retainsAt
  rw [eventually_all_finset]
  intro d hd
  by_cases hd' : Even d
  · obtain ⟨hl,hu⟩ := mem_Ioc.mp hd
    filter_upwards [ho.pairs L he hd' hl hu t.toWordTest (t.spend_pos i),
      ho.pairs L he hd' hl hu (largeTest (i+1)) (half_pos (dyadic_pos (i+1)))]
      with μ ha hb
    exact fun _ θ e h => ⟨ha θ e h,hb θ e h⟩
  exact Eventually.of_forall fun _ h => (hd' h).elim

theorem Bands.canCompare (L : Bands) (c : Constants) (P : WeightedAxes)
    (C : Chart c) (t : Counts → Demand) :
    CanCompare (L.permanent c) P C (wordTests L c t) := by
  refine ⟨L.refit c,fun i J he _ => L.arrival c P t i J he,?_⟩
  intro β i J D hv he hj _ _
  filter_upwards [eventually_counts i (P := fun A => retainsAt c A P C β L (t A) i J D)
    (fun A ha => retain hv he hj A ha (t A) D)] with μ hμ
  exact fun s ha hb e ht d hd hd' =>
    hμ (counts s) ha d hd hd' (inside s hb) e ht

end QG.Approximation
