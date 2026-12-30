import QG.Cutoffs.PaddedData
import QG.Cutoffs.MovingProjection
import QG.Oscillator.Family
import QG.Approximation.Symbols.Common

/-! The raw polynomial on the common axes (`sp:I:eq:finite-symbol` and `sp:I:ct:perturb`).
The finite symbols have continuous coefficients at each degree including the old prefix. -/

noncomputable section
open Filter
namespace QG.Cutoffs
open ScalarModel Construction Oscillator QG.Geometry QG.Approximation

theorem continuousAction {H : Hilbert} {hbar : ℝ} {n : ℕ}
    {Ω : Type} [TopologicalSpace Ω] {P : Ω → PhasePoly n} (h : SymbolFamily P)
    (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n) (v : CorePoly n) :
    Continuous fun θ => core hh U (weyl hbar (P θ) v) := by
  induction h with
  | term x hc =>
    simp only [map_smul, LinearMap.smul_apply]
    exact hc.smul continuous_const
  | add _ _ ha hb =>
    simp only [map_add, LinearMap.add_apply]
    exact ha.add hb

theorem sameWallLaw {H : Hilbert} {hbar : ℝ} {n d : ℕ} {hh : 0 < hbar}
    {U : H.E ≃ₗᵢ[ℂ] Osc n} {b : Series} {w : Wall} {T : PartialOp H} {P Q : SymbolPoly n}
    (h : WallLaw hh U b d w P T) (hd : ∀ a ∈ Q, a.2.length ≤ d)
    (he : polyQuant hbar Q = polyQuant hbar P) : WallLaw hh U b d w Q T := by
  have hw : polyQuant hbar (addWall b d w Q) = polyQuant hbar (addWall b d w P) := by
    rw [wall_quant hh U,he,← wall_quant hh U]
  refine ⟨h.even,hd,h.selfAdjoint,?_,h.domain,h.shift,?_⟩
  · rw [onCore_iff hh U,hw]
    exact (onCore_iff hh U _ _).mp h.onCore
  · rw [hw]
    exact h.coercive

variable {c : Constants}

def jetSymbols (p : Plan c) (A : Counts) (j d : ℕ) (θ : Shape j × Shape j) :
    PhasePoly (A.g+A.s) :=
  Geometry.symbol (jetList p.chart p.series (p.basis (boxSite A.hg A.hs θ)) d)

namespace PaddedData

variable {F : WeightedAxes} {C : Chart c} {b : Series}
    {hp : ∀ a, PlaneBounds C (liftLinear (F.basis a))}
    {q : Degrees} {r : References (F.plan C b hp)}
    (D : PaddedData (F.plan C b hp) q r)
    (A : Counts) (j : ℕ)

abbrev law (θ : Shape j × Shape j) :
    Level → ScalarModel.Oscillator (oscillatorSpace (A.g+A.s)) c.hbar A.g A.s :=
  D.direct.regulator.law (boxSite A.hg A.hs θ)

theorem rawFamily (hc : ∀ d, SymbolFamily (jetSymbols (F.plan C b hp) A j d)) :
    RawFamily (boxSite A.hg A.hs (clip j 0,clip j 0)) b q c.quantum
      (LinearIsometryEquiv.refl ℂ (Osc (A.g+A.s))) (D.family A)
      (fun m θ => D.law A j θ (some m)) (fun θ => D.law A j θ none) := by
  let I := D.direct
  let U := LinearIsometryEquiv.refl ℂ (Osc (A.g+A.s))
  have he (θ : Shape j × Shape j) (d) : polyQuant c.hbar ((D.family A θ).jet d) =
      polyQuant c.hbar (jetList C b (F.basis (boxSite A.hg A.hs θ)) d) :=
    jet_action _ (D.layers (boxSite A.hg A.hs θ)).jets d
  refine ⟨D.uniformPrices A j,?_,?_,?_,fun θ => (I.model (boxSite A.hg A.hs θ)).graph,
    fun θ => (I.model (boxSite A.hg A.hs θ)).compact⟩
  · intro d v
    have ht := continuousAction (H := oscillatorSpace (A.g+A.s)) (hc d) c.quantum U v
    convert ht using 1
    funext θ
    rw [he,polyQuant_eq_weyl]
    rfl
  · obtain ⟨σ,hσ,N,hN⟩ := Padding.commonFloor D.stages A j 1
    refine ⟨σ,hσ,degreeEventually.mpr ⟨N,fun d hd he' _ _ θ => ?_⟩⟩
    unfold NumberFloor
    rw [he]
    exact hN (boxSite A.hg A.hs θ) rfl (boxSite_mem A.hg A.hs θ) d hd he'
  · refine degreeEventually.mpr ⟨0,fun d _ he' _ w θ => ?_⟩
    have hh : D.law A j θ (some (d,w)) = I.visits.walled (boxSite A.hg A.hs θ) (d,w) := by
      rw [Visits.walled,dite_eq_left he']
      exact siteLaw_even _ _ _ _ _ he' w
    rw [hh]
    exact sameWallLaw (I.visits.model (boxSite A.hg A.hs θ) d he' w).wall
      ((D.family A θ).jetDegree d) (he θ d)

theorem trialOnBox (hj : 1 ≤ j) :
    ∀ᶠ m in degreeTail (boxSite A.hg A.hs (clip j 0,clip j 0)) b, ∀ θ,
      Trial (D.law A j θ (some m)) (refVector r (boxSite A.hg A.hs θ))
        (r (boxSite A.hg A.hs θ)).κ (r (boxSite A.hg A.hs θ)).Δ ∧
      Oriented (D.law A j θ (some m)).dyn (refVector r (boxSite A.hg A.hs θ)) := by
  let S := D.direct.visits.schedule
  exact degreeEventually.mpr ⟨S.cut (max (S.index A.g A.s) j),fun d hd he _ w θ =>
    D.direct.trials.finite (boxSite A.hg A.hs θ) j hj (boxSite_mem A.hg A.hs θ) d he hd w⟩

theorem rawOnBox (hc : ∀ d, SymbolFamily (jetSymbols (F.plan C b hp) A j d)) (hj : 1 ≤ j)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ d ≥ N, Even d → ∀ w θ,
      let M := D.law A j θ (some (d,w))
      let L := D.law A j θ none
      ‖resolvent M - resolvent L‖ + |M.bottom - L.bottom| +
        ‖groundProjection M.dyn - groundProjection L.dyn‖ < ε := by
  have he : 0 < ε/3 := by positivity
  let a := boxSite A.hg A.hs (clip j 0,clip j 0)
  let _ := degreeNonempty a b
  have H := D.rawFamily A j hc
  obtain ⟨hr,hb⟩ := H.uniform
  have hp := (H.projection ((D.trialOnBox A j hj).mono fun _ h θ => (h θ).1.simple)
    (fun θ => (D.ground (boxSite A.hg A.hs θ)).2.1)).uniform
  obtain ⟨N,hN⟩ := degreeEventually.mp
    ((Metric.tendstoUniformly_iff.mp hr _ he).and ((Metric.tendstoUniformly_iff.mp hb _ he).and
      (Metric.tendstoUniformly_iff.mp hp _ he)))
  refine ⟨max N (b.threshold A.g A.s),fun d hd hd' w θ => ?_⟩
  obtain ⟨hr,hb,hv⟩ := hN d (le_of_max_le_left hd) hd' (le_of_max_le_right hd) w
  specialize hr θ
  specialize hb θ
  specialize hv θ
  rw [dist_comm,dist_eq_norm] at hr
  rw [dist_comm,Real.dist_eq] at hb
  rw [dist_comm,dist_eq_norm] at hv
  exact lt_of_lt_of_le (add_lt_add (add_lt_add hr hb) hv) (by linarith)

end PaddedData
end QG.Cutoffs
