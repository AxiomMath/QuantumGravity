import QG.Scalar.Fields.Returns.Closing.RareReturnColourInstalledFlows
import QG.Scalar.Fields.Returns.Gap.RareReturnReachedRadialCarry
import QG.Scalar.Fields.Returns.Closing.RareReturnInstalledFactors
import QG.Canonical.FactorBounds

/-! Uniform comoving energy graph through the literal assigned map, before
using it on the displaced closing remainder or the restored bare pair. -/

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical QG.Spectral

variable {c : Constants} {x : Realized c} {f : Factors x}

/-- The five entered factors fix the whole low interval. Their ordinary
graph control pays the high tail. The two time-one colour flows carry the
remaining graph to the outer-then-radial factor on the same column. -/
theorem rareReturn_registered_scaled_carry (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hAssigned : Assigned x f) (hFactors : FactorBounds f)
    (V : Fin 2 → ℝ → Unitary x.H x.H) (Q : Unitary x.H x.H)
    (hRegular : f.regular = ((V 0 1).trans (V 1 1)).trans Q)
    {d₁ d₂ p K : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hp : 0 ≤ p) (hK : 0 ≤ K)
    (hPrefix : ∀ v, boundedEnergy x d₁ v →
      f.placement (f.binding (f.clockRotation.symm (f.occupied (f.emission v)))) = v)
    (hOuter : ∀ v, boundedEnergy x d₂ v → Q v = v)
    (hLow : ∀ {v z : x.H.E}, boundedEnergy x d₂ v →
      Graph (x.F.energy.mult (radialFockEnergySymbol 0 p)) v z →
      ∃ y, Graph (x.F.energy.mult (radialFockEnergySymbol 0 p)) (f.radial v) y ∧ ‖y‖ ≤ K*‖z‖)
    (hControl : GraphControl x.F.energy (Q.trans f.radial))
    (hColour : ∀ q : ℝ, 0 ≤ q → ∃ C > (0 : ℝ),
      ∀ {L : ℝ}, 1 ≤ L → ∀ i, RareReturnOrderedPowerFlow (S.fock (L*c.hbar)).energy (V i) q C) :
    ∃ m M : ℝ, p ≤ m ∧ 0 ≤ M ∧ ∀ {L : ℝ}, 1 ≤ L → ∀ {v w : x.H.E},
      Graph (x.F.energy.power m) ((x.F.scaling L).symm v) w →
      x.F.energy.graphBound p ((x.F.scaling L).symm (x.energyMap (x.J v))) (M*‖w‖) := by
  let P := (((f.emission.trans f.occupied).trans f.clockRotation.symm).trans f.binding).trans f.placement
  have hGraphP : GraphControl x.F.energy P :=
    graphControl_trans (graphControl_trans (graphControl_trans (graphControl_trans
      (hFactors f.emission (by simp)).1 (hFactors f.occupied (by simp)).1)
      (hFactors f.clockRotation (by simp)).2) (hFactors f.binding (by simp)).1)
      (hFactors f.placement (by simp)).1
  obtain ⟨q, M, hpq, hM, hQR⟩ :=
    rareReturn_reached_outer_radial_carry S hF Q hd₂ hp hK hOuter hLow hControl
  obtain ⟨m, D, hqm, hD, hP⟩ :=
    rareReturn_scaled_carry_of_low_homogeneous S hF P hd₁ (hp.trans hpq) zero_le_one
      (fun {v z} hv hz => ⟨z, by simpa only [P, LinearIsometryEquiv.trans_apply, hPrefix v hv] using hz,
        by rw [one_mul]⟩) hGraphP
  obtain ⟨C, hC, hV⟩ := hColour q (hp.trans hpq)
  refine ⟨m, M*C*C*D, hpq.trans hqm, by positivity, ?_⟩
  intro L hL v w hw
  have hLp := zero_lt_one.trans_le hL
  have hw₀ : Graph ((S.fock c.hbar).energy.power m) ((S.scaling L).symm v) w := by
    rw [hF] at hw
    exact hw
  have hw₁ := (rareReturn_ordered_scaledGraph S c hLp m _ _).mpr
    (by simpa only [LinearIsometryEquiv.symm_apply_apply] using hw₀ :
      Graph ((S.fock c.hbar).energy.power m) ((S.scaling L).symm v)
        ((S.scaling L).symm (S.scaling L w)))
  obtain ⟨w₀, h₀, hn₀⟩ := hP hL hw₁
  have hTime : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  obtain ⟨w₁, h₁, hn₁⟩ := hV hL 0 1 hTime h₀
  obtain ⟨w₂, h₂, hn₂⟩ := hV hL 1 1 hTime h₁
  have hOut := rareReturn_ordered_scaledPrice S c hLp (hQR hL h₂)
  have hMap : x.energyMap (x.J v) = f.radial (Q (V 1 1 (V 0 1 (P v)))) := by
    rw [rareReturn_assigned_energy_order hAssigned, hRegular]
    rfl
  rw [hMap, hF]
  obtain ⟨y, hy, hn⟩ := hOut
  refine ⟨y, hy, hn.trans ?_⟩
  rw [LinearIsometryEquiv.norm_map] at hn₀
  calc
    _ ≤ M*(C*(C*(D*‖w‖))) :=
      mul_le_mul_of_nonneg_left (hn₂.trans (mul_le_mul_of_nonneg_left
        (hn₁.trans (mul_le_mul_of_nonneg_left hn₀ hC.le)) hC.le)) hM
    _ = _ := by ring

end QG.Scalar.Fields
