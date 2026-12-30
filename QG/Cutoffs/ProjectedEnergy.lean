import QG.Cutoffs.EnergyConvergence
import QG.Cutoffs.ProjectionWords

/-! The same unitary carries both entries of the energy graph.
With the whole ground projection on the right, comparison holds
in operator norm on the ambient continuum space. -/

noncomputable section
open Filter InnerProductSpace
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Recognition

variable {H K : Hilbert} {hbar : ℝ} {n : ℕ}

def EnergyClose (D : Dynamics H hbar) (E : Dynamics K hbar) (U : Unitary H K)
    (p : ℝ) (w : Pattern n) (d : List (Fin n)) (z : Sample n) (ε : ℝ) : Prop :=
  ∃ x y u v, ColumnAt D w z.1 d z.2 x ∧ ColumnAt E w z.1 d z.2 y ∧
    Graph (D.energy.power p) x u ∧ Graph (E.energy.power p) y v ∧
    dist (U x) y < ε ∧ dist (U u) v < ε ∧
    ∃ P Q, Projected D (D.energy.power p) w d z P ∧
      Projected E (E.energy.power p) w d z Q ∧ dist (carry U P) Q < ε

theorem carryRank (U : Unitary H K) (x y : H.E) :
    carry U (rankOne ℂ x y) = rankOne ℂ (U x) (U y) := by
  ext v
  obtain ⟨u,rfl⟩ := U.surjective v
  rw [carryAt,rankOne_apply,rankOne_apply,U.inner_map_map,map_smul]

variable {A : Arrays hbar} {C : Continuum hbar}
    {U : ∀ i, Unitary (A.H i) C.H} {X : ∀ i, Values (A.H i)} {Z : Values C.H}

theorem RawLimit.energyColumns (h : RawLimit A.grid.tail U X Z)
    (hx : ∀ i, Runs (A.osc i).dyn (X i)) (hz : Runs C.D Z)
    (hs : ∀ᶠ i in A.grid.tail, (A.osc i).dyn.simple) (hc : IsLimit A C (asIso U))
    (p : ℝ) (w : Pattern n) (d : List (Fin n)) {B : Set (Sample n)}
    (hB : IsCompact B) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in A.grid.tail, ∀ z ∈ B, EnergyClose (A.osc i).dyn C.D (U i) p w d z ε := by
  let L := derivatives hbar w d
  have hv := h.energyOutputs hc.products hz L p hB
  have hr := uniformRank hB (hz.energyOutputContinuous L p hB) hv
    (v := fun i => U i (A.osc i).dyn.S.vacuum) hc.grounds
    (fun i => ((U i).norm_map _).trans (vacuumNorm _))
  filter_upwards [hs,Metric.tendstoUniformlyOn_iff.mp (h.terms hz L hB) ε he,
    Metric.tendstoUniformlyOn_iff.mp hv ε he,Metric.tendstoUniformlyOn_iff.mp hr ε he]
    with i hi hw hv' hr' z hz'
  have h₁ := (hx i).mixed (oscillatorHalfStep _) w d z
  have h₂ := hz.mixed (continuumHalfStep _) w d z
  have h₃ := (hx i).energyOutputGraph L p z
  have h₄ := hz.energyOutputGraph L p z
  refine ⟨_,_,_,_,h₁,h₂,h₃,h₄,?_,?_,_,_,projectedLine hi h₁ h₃,
    projectedLine C.simple h₂ h₄,?_⟩
  · rw [dist_comm]
    exact hw z hz'
  · rw [dist_comm]
    exact hv' z hz'
  · rw [carryRank,dist_comm]
    exact hr' z hz'

end QG.Cutoffs
