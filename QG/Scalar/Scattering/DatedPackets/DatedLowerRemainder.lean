import QG.Scalar.Scattering.Trees.Expansion.DatedPathFloor
import QG.Scalar.Scattering.DatedPackets.DatedShiftMiss
import QG.Scalar.Scattering.DatedPackets.DatedShiftTwoFour
import QG.Scalar.Scattering.DatedPackets.DatedInsertionTwoFour
import QG.Scalar.Scattering.DatedPackets.DatedLowerEntry
import QG.Scalar.Scattering.DatedPackets.DatedDegreeExclusion
import QG.Scalar.Scattering.DatedPackets.DatedBudgetPair
import QG.Scalar.Scattering.Clustering.DatedConversionSharp

/-! The hard-leg projection annihilates the soft adjoint at every free
date. Thus a two-versus-four pairing gains twelve budget powers, and
a difference from a bare pairing gains eight, uniformly in both dates. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical Fields Recognition RadialRegistration

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {f : Factors x} {W : RadialDelay.Windows} {start : ℝ}
    {S : Sectors x.H} {a : ℕ → ℝ} {n k : ℕ} {K H : ℝ}

/-- The shift and the subsequent insertion on the two and four sectors. -/
theorem datedLower_two_four {ϑ : LogMass.Cutoff} {d : ActiveBands.Data} {B : ℝ}
    (L : LowerClock.Data p A ϑ d B) (hp : LowerClockPrescription L)
    (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (gain : LowerGainOrdinaryRows p A) :
    ∃ η > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ {b : ℝ}, 0 < b → b ≤ 1 → b^5 ≤ η →
      ∀ {u v : x.H.E}, boundedEnergy x (b^5) u → boundedEnergy x (b^5) v →
      x.F.number.P {2} u = u → x.F.number.P {4} v = v →
      let R := hardShiftGatedRaising (x := x) L.shifts.small.1 hp.half
      (∀ t : ℝ, R.adjoint (x.F.free t u) = 0) →
      (∀ t : ℝ, R.adjoint (x.F.free t v) = 0) →
      ∀ t s : ℝ, ‖⟪datedLower L s v,datedLower L t u⟫_ℂ‖ ≤ C*b^12*‖u‖*‖v‖ := by
  obtain ⟨η,hη,C,hC,hins⟩ := datedInsertion_two_four L hp h g gain
  obtain ⟨D,hD,hshift⟩ := datedShift_two_four x L.shifts.small.1 hp.half
  have hm : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  refine ⟨min η (c.mass/8),by positivity,C+D,add_nonneg hC hD,?_⟩
  intro b hb hb' hsmall u v he he' hu hv R hru hrv t s
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hsmall
  have hX := hins hb hb' h₁ he he' hu hv t s
  have hW := hshift hb hb' (by linarith) he he' hu hv hru hrv t s
  let W := delayFreeConjugate x (unitaryOp (L.shift.run 1))
  have hY : ‖⟪W s v,W t u⟫_ℂ‖ ≤ D*b^12*‖u‖*‖v‖ := by
    dsimp only [W]
    rw [Fields.rareReturn_hardShift_flow_eq_of_data L L.shifts.small.1 hp.half hp.shifts]
    exact hW
  rw [add_mul,add_mul,add_mul]
  exact (norm_le_norm_sub_add _ ⟪W s v,W t u⟫_ℂ).trans (add_le_add hX hY)

/-- Common estimates on a single coefficient before the two lower factors. -/
structure DatedHardLayer (x : Realized c) (S : Sectors x.H) (n k : ℕ) (a K : ℝ)
    (v : x.H.E) : Prop where
  degree : DatedDegree S n k v
  energy : boundedEnergy x (datedBudget a ^ 5) v
  price : ‖v‖ ≤ (datedBudget a ^ 5)^k * K
  floor : datedLegFloor S (a^4) v = v

namespace DatedHardLayer

variable {r : ℝ} {v : x.H.E}

theorem sharp (h : DatedHardLayer x S n 0 r K v) (hF : x.F = S.fock c.hbar) :
    x.F.number.P {(n : ℝ)} v = v := by
  rw [hF]
  change orderedCount S n v = v
  have hsum := orderedLow_sum S h.degree.low
  rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (by omega))] at hsum
  · exact hsum
  · intro m _ hmn
    by_contra hn
    have hdeg := h.degree m hn
    omega

theorem count (h : DatedHardLayer x S n k r K v) (hF : x.F = S.fock c.hbar) (m : ℕ) :
    DatedHardLayer x S n k r K (orderedCount S m v) := by
  obtain ⟨_,he,hp⟩ := datedCount_bound hF m h.energy
  refine ⟨?_,he,hp.trans h.price,by rw [datedLegFloor_count,h.floor]⟩
  intro j hj
  rw [orderedCount_count] at hj
  split at hj
  · subst j
    exact h.degree m hj
  · contradiction


theorem miss (h : DatedHardLayer x S n k r K v) (hF : x.F = S.fock c.hbar)
    {B : ℝ} (hB : 0 < B) (hb : B ≤ c.mass/2)
    (hr : 0 < datedBudget r) (hg : (datedBudget r)^5 * ((datedBudget r)^5/c.mass)^4 ≤ c.hbar * r^4) (t : ℝ) :
    (hardShiftGatedRaising hB hb).adjoint (x.F.free t v) = 0 := by
  refine datedShift_adjoint_miss hB hb (pow_pos hr 5) h.energy ?_ t
  rw [hF]
  intro m
  filter_upwards [datedLegFloor_iff.mp h.floor m] with q hq hv i
  rw [norm_smul,Real.norm_of_nonneg c.quantum.le]
  exact hg.trans_lt (mul_lt_mul_of_pos_left (hq hv i) c.quantum)

end DatedHardLayer

theorem datedBudget_energy (ha : Tendsto a atTop (𝓝[>] 0)) :
    Tendsto (fun l => datedBudget (a l)^5) atTop (𝓝 0) := by
  simpa only [zero_pow (by decide : 5 ≠ 0)] using
    (tendsto_nhdsWithin_iff.mp (datedBudget_small ha).1).1.pow 5

theorem datedBudget_window (ha : Tendsto a atTop (𝓝[>] 0)) (c : Constants)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ l in atTop, let b := datedBudget (a l)
      0 < b ∧ b ≤ 1 ∧ b^5 ≤ η ∧ b^5 * (b^5/c.mass)^4 ≤ c.hbar * (a l)^4 := by
  have hb := (datedBudget_small ha).1
  exact (hb.eventually self_mem_nhdsWithin).and
    (((tendsto_nhdsWithin_iff.mp hb).1.eventually_le_const zero_lt_one).and
      (((datedBudget_energy ha).eventually_le_const hη).and (ha.eventually (datedBudget_floor c))))

end QG.Scalar.Scattering
