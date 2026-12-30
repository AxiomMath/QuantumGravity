import QG.Cutoffs.ImageLimit
import QG.Cutoffs.RadialGrowth
import QG.Cutoffs.RightFactor

/-! Square-root exponential inputs. The parameter can index a different vector for each
sample, with just a common norm bound. -/

noncomputable section
open Filter
namespace QG.Cutoffs
open ScalarModel Construction Oscillator Spectral

variable {c : Constants} {p : Plan c} {a : Site} {n : ℕ} {Ω : Type} {B : ℝ}

theorem Layers.rootPowers (L : Layers p a) (β : Decay) {x : Ω → (p.H a).E}
    (hB : 0 ≤ B) (hx : ∀ t, ‖x t‖ ≤ B) :
    BoundedPowers (degreeTail a p.series) L.scaleAt
      (fun _ t => rootInput c.quantum (p.coordinates a) β.val (x t)) := by
  intro k
  obtain ⟨C,hC,hc⟩ := L.radial.rootGrowth (Nat.add_pos_left a.hg _) p.series β.property k
  obtain ⟨_,_,hs⟩ := L.steps
  refine ⟨C*B,by positivity,?_⟩
  filter_upwards [L.indexLimit.eventually hc,hs] with m hm hd t
  let b := occupationBasis c.quantum (p.coordinates a)
  apply (weightBoundIff b (L.diagonal m) k _ (by positivity)).mpr
  intro s
  have hb : ∑ j ∈ s, ‖b.repr (x t) j‖ ^ 2 ≤ ‖x t‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] using
      lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) (b.repr (x t)) s
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb.trans
    (pow_le_pow_left₀ (norm_nonneg _) (hx t) 2)) (sq_nonneg C))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hdj := zero_le_one.trans ((shiftLevel_one _).trans (hd.1 j))
  have he : L.diagonal m j ^ k * Real.exp (-β.val * Real.sqrt (level j)) ≤ C := hm m.2 j
  rw [Real.rpow_natCast,rootInputCoeff _ _ β.property.le,← mul_assoc,← Complex.ofReal_mul,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he 2) (sq_nonneg _)

namespace Visits

variable (V : Visits p) (L : Layers p a) (β : Decay)
    {K : Set (Sample n)}

include L in
theorem dampedPowers {x : Ω → (p.H a).E} {z : Ω → Sample n}
    (hB : 0 ≤ B) (hx : ∀ t, ‖x t‖ ≤ B) (hK : IsCompact K) (hz : ∀ t, z t ∈ K)
    (u : Mixed n) :
    BoundedPowers (degreeTail a p.series) (fun _ => Oscillator.number c.quantum (p.coordinates a))
      (fun m t => V.damped a m β 0 n u (z t) (x t)) :=
  L.numbers (V.mixedPowers L (X := fun m t => atInput (V.damped a m β 0) (x t)) hK hz
    ((evenTail a p.series).mono fun m he t => V.dampedRuns a he m.2 β (x t))
    (L.rootPowers β hB hx) u)

include L in
theorem dampedNorm (k : ℕ) (u : Mixed n) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in degreeTail a p.series, ∀ z ∈ K,
      ‖V.damped a m β k n u z‖ ≤ C := by
  let Ω := K × {x : (p.H a).E // ‖x‖ = 1}
  obtain ⟨C,hC,hc⟩ := V.dampedPowers L β (x := fun t : Ω => t.2.val)
    (z := fun t => t.1.val) zero_le_one (fun t => t.2.property.le) hK (fun t => t.1.property) u k
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,evenTail a p.series] with m hm he z hz
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hC
  intro x hx
  obtain ⟨y,hy,hb⟩ := hm (⟨z,hz⟩,⟨x,hx⟩)
  rwa [graphUnique hy (V.dampedGraph a he m.2 β k n u z x)] at hb

end Visits
end QG.Cutoffs
