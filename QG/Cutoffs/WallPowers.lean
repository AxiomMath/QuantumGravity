import QG.Cutoffs.RadialBands
import QG.Cutoffs.BandBound
import QG.Cutoffs.FiniteTests
import QG.Approximation.Regulators.SiteBounds
import QG.Spectral.BandPowers

/-! The two power inequalities for the growing band on the actual finite oscillators. The
level, strength and polynomial may all vary. The trial bounds are only needed to control
the additive energy shift. -/

noncomputable section
open Filter
namespace QG.Cutoffs
open ScalarModel Construction Oscillator Spectral QG.Geometry

variable {c : Constants} {p : Plan c} {a : Site}

namespace Layers

variable (L : Layers p a)

def index (m : ℕ × Wall) := m.1 / 2 - L.radial.K

theorem indexLimit : Tendsto L.index (degreeTail a p.series) atTop := by
  apply tendsto_atTop.2
  intro i
  exact degreeEventually.mpr ⟨2*(L.radial.K+i),fun d hd _ _ w => by
    change i ≤ d/2-L.radial.K; omega⟩

theorem indexDegree :
    ∀ᶠ m in degreeTail a p.series, 2 * (L.radial.K + L.index m) = m.1 := by
  refine degreeEventually.mpr ⟨2*L.radial.K,fun d hd he _ w => ?_⟩
  have := Nat.two_mul_div_two_of_even he
  change 2 * (L.radial.K + (d/2 - L.radial.K)) = d
  omega

def diagonal (m : ℕ × Wall) := L.radial.axis p.series (L.index m) m.2

def scaleAt (m : ℕ × Wall) :=
  weightSpectrum (occupationBasis c.quantum (p.coordinates a)) (L.diagonal m)

theorem steps :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m in degreeTail a p.series,
      (∀ i, shiftLevel i ≤ L.diagonal m i) ∧ LogSteps (L.diagonal m) C := by
  have hn := Nat.add_pos_left a.hg a.s
  obtain ⟨C,hC,h⟩ := L.radial.logarithms hn p.series
  refine ⟨C,hC,?_⟩
  filter_upwards [L.indexLimit.eventually h,L.indexLimit.eventually (eventually_gt_atTop 0)]
    with m hm hk
  exact ⟨fun i => L.radial.scaledLower hn p.series hk _ (level i), L.radial.logSteps (hm _)⟩

end Layers

namespace Visits

variable (V : Visits p) (a : Site) (L : Layers p a)

theorem matchesCore :
    ∀ᶠ m in degreeTail a p.series, L.radial.Matches p.series (L.index m) m.2 (V.walled a m) := by
  filter_upwards [L.indexDegree,
    show ∀ᶠ m in degreeTail a p.series, Even m.1 from
      degreeEventually.mpr ⟨0,fun _ _ he _ _ => he⟩] with m hm he
  have hc := (onCore_iff c.quantum (p.coordinates a) _ _).mp (V.model a m.1 he m.2).wall.onCore
  have hq := jet_unique (jetList_spec (p.analytic a) m.1) (L.jets m.1)
  unfold RadialTests.Matches
  rw [hm, wall_quant c.quantum (p.coordinates a), polyQuant_eq_weyl,
    ← symbol_eq_of_real (fun x => congrFun hq (realPoint x)), ← polyQuant_eq_weyl,
    ← wall_quant c.quantum (p.coordinates a)]
  exact hc

theorem additiveShift :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ m in degreeTail a p.series, |1-(V.walled a m).bottom| ≤ M := by
  refine ⟨1 + |V.κ a| + |V.Δ a|,by positivity,?_⟩
  filter_upwards [V.tail a] with m hm
  rw [abs_le]
  have h₀ := QG.Approximation.bottom_floor hm.1
  have h₁ := hm.1.cap
  constructor <;> linarith [le_abs_self (V.κ a),neg_le_abs (V.κ a),
    le_abs_self (V.Δ a),abs_nonneg (V.Δ a)]

/-- One constant for both directions at all real powers in [0,k].
The threshold is independent of the wall strength and all the inputs. -/
theorem powers (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ m in degreeTail a p.series, ∀ t : ℝ, 0 ≤ t → t ≤ k →
      let E := (V.walled a m).dyn.energy
      PowerEstimate E (L.scaleAt m) t t C ∧ PowerEstimate (L.scaleAt m) E t t C ∧
      (E.power t).domain = ((L.scaleAt m).power t).domain ∧
      IsGraphCore (E.power t) (Set.range (core c.quantum (p.coordinates a))) := by
  have hn := Nat.add_pos_left a.hg a.s
  obtain ⟨M,hM,he⟩ := V.additiveShift a
  obtain ⟨B,hB,h₁⟩ := L.radial.orderOne (g := a.g) (s := a.s) hn M hM
  obtain ⟨D,hD,hd⟩ := L.radial.logarithms hn p.series
  obtain ⟨F,hF⟩ := L.radial.envelope hn hD.le
  obtain ⟨C,hC,h⟩ := F.powers hB k
  refine ⟨C,hC,?_⟩
  filter_upwards [V.matchesCore a L,he,L.indexLimit.eventually hd,
    L.indexLimit.eventually (eventually_gt_atTop 0)] with m hm hval hlog hi t ht hk
  have hg := h (V.walled a m).dyn.positive (h₁ _ _ hi _ _ hm hval) hm.columns
    (hF _ _ hi _ _ (hlog _)) t ht hk
  rw [span_occupationBasis] at hg
  exact hg

end Visits
end QG.Cutoffs
