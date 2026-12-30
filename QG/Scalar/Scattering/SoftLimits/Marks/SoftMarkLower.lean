import QG.Scalar.Scattering.Trees.Expansion.DatedBareThree
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkResidue
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkLinear

/-! The lower-flow remainder for the hard-to-soft three-particle pairing. -/

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Canonical Fields Recognition RadialRegistration

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {f : Factors x} {W : RadialDelay.Windows} {start : ℝ}
    {S : Sectors x.H} {a : ℕ → ℝ} {K H : ℝ}

/-- A coefficient with the dated degree, energy, and norm bounds that is
annihilated by the hard leg floor. -/
structure DatedSoftLayer (x : Realized c) (S : Sectors x.H) (n k : ℕ) (a K : ℝ)
    (v : x.H.E) : Prop where
  degree : DatedDegree S n k v
  energy : boundedEnergy x (datedBudget a ^ 5) v
  price : ‖v‖ ≤ (datedBudget a ^ 5)^k * K
  floor : datedLegFloor S (a^4) v = 0

/-- Through total weight three, only the weight-one pairings and the signed
weight-two raising terms survive at the cubic normalization. -/
theorem RadialRegistration.Calibrated.lower_mixed (h : Calibrated p A f W start)
    (R : RadialProduct.Data p A f) (hp : LowerClockPrescription R.low)
    (gain : LowerGainOrdinaryRows p A) (hF : x.F = S.fock c.hbar)
    (ha : Tendsto a atTop (𝓝[>] 0)) (t s : ℕ → ℝ) (hK : 0 ≤ K) (hH : 0 ≤ H)
    (U V : ℕ → ℕ → x.H.E)
    (hu : ∀ᶠ l in atTop, ∀ i ≤ 3, DatedHardLayer x S 2 i (a l) K (U l i))
    (hv : ∀ᶠ l in atTop, ∀ j ≤ 3, DatedSoftLayer x S 3 j (a l) H (V l j)) :
    let X := fun l i => datedLower R.low (t l) (U l i)
    let Y := fun l j => datedLower R.low (s l) (V l j)
    let J := delayFreeConjugate x (hardShiftGatedRaising (x := x) R.low.shifts.small.1 hp.half)
    Tendsto (fun l => (DatedExpansion.correction 3 (X l) (Y l) -
      (⟪Y l 0,X l 1⟫_ℂ + ⟪Y l 1,X l 0⟫_ℂ) -
      (datedSecond (fun i => J (t l) (U l i)) (V l) -
        datedSecond (fun i => J (s l) (U l i)) (V l))) / (a l : ℂ)^3) atTop (𝓝 0) := by
  intro X Y J
  have hcounts {l i j : ℕ} (hi : i ≤ 3) (hj : j ≤ 3)
      (hul : DatedHardLayer x S 2 i (a l) K (U l i))
      (hvl : DatedSoftLayer x S 3 j (a l) H (V l j)) :
      finiteCount x 6 (U l i) ∧ finiteCount x 6 (V l j) :=
    ⟨(field_count_iff S hF).mp (orderedLow_mono S (by omega) hul.degree.low),
      (field_count_iff S hF).mp (orderedLow_mono S (by omega) hvl.degree.low)⟩
  obtain ⟨η₂, hη₂, C₂, hC₂, hlinear⟩ := softMark_linear R.low hp h.core h.generator gain 6
  have htwo (i j : ℕ) (hij : i+j = 2) :
      Tendsto (fun l => (⟪Y l j,X l i⟫_ℂ -
        (⟪V l j,J (t l) (U l i)⟫_ℂ - ⟪V l j,J (s l) (U l i)⟫_ℂ)) / (a l : ℂ)^3)
        atTop (𝓝 0) := by
    refine datedBudget_pair ha (i := i) (j := j) (q := 8) (by omega) hK hH hC₂ ?_
    filter_upwards [hu, hv, datedBudget_window ha c hη₂] with l hul hvl hw
    obtain ⟨hb, hb', hsmall, hg⟩ := hw
    have hU := hul i (by omega)
    have hV := hvl j (by omega)
    obtain ⟨hnu, hnv⟩ := hcounts (by omega) (by omega) hU hV
    have he := hlinear hb hb' hsmall hU.energy hV.energy hnu hnv (t l) (s l)
      (hU.miss hF _ _ hb hg)
    rw [hU.degree.opposite hV.degree hij, sub_zero] at he
    exact he.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hU.price (by positivity)) hV.price
      (norm_nonneg _) (by positivity))
  obtain ⟨η₃, hη₃, C₃, hC₃, hentry⟩ := datedLower_entry R.low hp h.core h.generator gain 6
  have hthree (i j : ℕ) (hij : i+j = 3) :
      Tendsto (fun l => ⟪Y l j,X l i⟫_ℂ / (a l : ℂ)^3) atTop (𝓝 0) := by
    refine datedBudget_pair ha (i := i) (j := j) (q := 4) (by omega) hK hH hC₃ ?_
    filter_upwards [hu, hv, datedBudget_window ha c hη₃] with l hul hvl hw
    obtain ⟨hb, hb', hsmall, _⟩ := hw
    have hU := hul i (by omega)
    have hV := hvl j (by omega)
    obtain ⟨hnu, hnv⟩ := hcounts (by omega) (by omega) hU hV
    have hbare : ⟪V l j,U l i⟫_ℂ = 0 := by
      rw [← hU.floor, ← ContinuousLinearMap.adjoint_inner_left,
        (datedLegFloor_projection p S hF (a l ^ 4)).1, hV.floor, inner_zero_left]
    have he := (hentry hb hb' hsmall hU.energy hV.energy hnu hnv (t l) (s l)).1
    rw [hbare, sub_zero] at he
    exact he.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hU.price (by positivity)) hV.price
      (norm_nonneg _) (by positivity))
  have hsum₂ := ((htwo 2 0 rfl).add (htwo 1 1 rfl)).add (htwo 0 2 rfl)
  have hsum₃ := (((hthree 3 0 rfl).add (hthree 2 1 rfl)).add
    (hthree 1 2 rfl)).add (hthree 0 3 rfl)
  have hsum := hsum₂.add hsum₃
  simp only [add_zero] at hsum
  refine hsum.congr fun l => ?_
  simp only [← add_div, DatedExpansion.correction_three, datedSecond]
  congr 1
  abel

end QG.Scalar.Scattering
