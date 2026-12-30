import QG.Scalar.Scattering.LateTime.Angles.LatePairChart
import QG.Scalar.Scattering.LateTime.Angles.LatePoleTrack
import QG.Scalar.Scattering.LateTime.Angles.LatePoleLabel
import QG.Scalar.Scattering.LateTime.Angles.LatePoleRow

/-! Split the actual kernel by the nearer ordering in its rest frame.
The two contributions use the same chart and the same integral price. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel QG.Scalar.Binding Canonical LogMass ActiveBands

set_option synthInstance.maxHeartbeats 140000

set_option maxHeartbeats 950000 in
theorem late_pole_chart (c : Constants) (n : ℕ) :
    ∃ T ≥ (1:ℝ), ∀ {ε κ α δ e J B ρ : ℝ} {K : KernelRS 2 2},
      ε ∈ Ioc (0:ℝ) 1 → 0 < κ → 0 < δ → e ≤ 1 → 1 ≤ J → J ≤ B → 0 ≤ ρ →
      T/ε*J*ρ ≤ α → LateLabFloor κ K →
      (∀ i j, Measurable (fun z : Shell 2 × Shell 2 => K z.1 z.2 i j)) →
      (∀ r > (0:ℝ), ∃ η ∈ Ioc (0:ℝ) r, ∃ B, LateAngularBound K η e B) →
      (∀ (p q : Shell 2) (i j : Spins 2), K p q i j ≠ 0 → pairDistance p q i j ≤ ρ^2) →
      LatePairPatch K δ e J → LateAngularPoles (m:=0) (l:=0) c n K κ ε α δ e B := by
  obtain ⟨T,hT,hlab⟩ := late_pole_label c n
  refine ⟨T,hT,?_⟩
  intro ε κ α δ e J B ρ K hε hκ hδ he hJ hJB hρ hcost hf hm hb hgap patch π hπ
  have keep (b : Bool) :
      LateAngularKeep (m:=0) (l:=0) (n:=n) c (latePoleKernel b K) π κ ε α δ e B := by
    obtain ⟨τ,hτ,hphase⟩ := hlab (latePoleOrder b) hε hJ hρ hπ
    refine ⟨late_pole_floor b hf,fun i j => late_pole_measurable b (hm i j),τ,hτ,
      T/ε*J*ρ,⟨by positivity [hε.1],hcost⟩,J,hJB,?_⟩
    intro q hq
    obtain ⟨V,hV,R,hR,g,hg,hgJ,ht⟩ := patch q hq
    refine ⟨V,hV,latePairShell R,?_,?_,g,hg,hgJ,?_⟩
    · intro z
      exact (measurable_shellAt_fixed _ _).comp (AnnularFrame.occupationRestMeasure_rotation
        (R z) 0).measurable
    · intro z _ hr
      exact late_lab_measure (hr.future hδ) (AnnularFrame.occupationRestMeasure_rotation (R z) 0)
    filter_upwards [ht] with u hu
    refine ⟨hu.2.1,?_⟩
    intro z hz hr
    obtain ⟨haxis,hmove⟩ := hR z hz hr
    refine ⟨late_pole_track b hu.1 hu.2.1 haxis (hu.2.2 z hz hr),?_⟩
    intro x hx _ hreg i j hn
    have hc := late_pole_chord hu.1 (total_restShape q (hq.future hδ)) haxis
      (hr.energy.trans he) hJ hmove hρ hgap hn
    have hl := hphase (latePairShell R u) x
    dsimp only at hl
    have h := hl (by rw [hx]; exact hc.1) (by rw [hx]; exact hc.2) hreg
    exact h.mono fun _ hh _ => hh
  exact ⟨_,_,keep false,keep true,fun {_ _} hU hD hs =>
    late_pole_row hδ hκ he hf hm hb hU hD hs⟩

end QG.Scalar.Scattering
