import QG.Scalar.Scattering.DatedPackets.DatedLowerRemainder

/-! Remainders on the positive-weight hard entries. For degree one the
only non-negligible estimates needed are the two conversion limits. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical Fields Recognition RadialRegistration

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {f : Factors x} {W : RadialDelay.Windows} {start : ℝ}
    {S : Sectors x.H} {a : ℕ → ℝ} {n k : ℕ} {K H : ℝ}

namespace RadialRegistration.Calibrated

/-- The two lower factors may be removed on all pairs of hard layers
of total weight at least two. The number of particles is fixed. -/
theorem lower_difference (h : Calibrated p A f W start)
    (R : RadialProduct.Data p A f) (hp : LowerClockPrescription R.low)
    (gain : LowerGainOrdinaryRows p A) (hF : x.F = S.fock c.hbar)
    (ha : Tendsto a atTop (𝓝[>] 0)) (t s : ℕ → ℝ) (hK : 0 ≤ K) (hH : 0 ≤ H)
    {i j m : ℕ} (hij : 2 ≤ i+j) {u v : ℕ → x.H.E}
    (hu : ∀ᶠ l in atTop, DatedHardLayer x S n i (a l) K (u l))
    (hv : ∀ᶠ l in atTop, DatedHardLayer x S m j (a l) H (v l)) :
    Tendsto (fun l =>
      (⟪datedLower R.low (s l) (v l),datedLower R.low (t l) (u l)⟫_ℂ - ⟪v l,u l⟫_ℂ) /
        (a l : ℂ)^3) atTop (𝓝 0) := by
  let N := max (n+i) (m+j)
  obtain ⟨η,hη,C,hC,hbound⟩ := datedLower_entry R.low hp h.core h.generator gain N
  refine datedBudget_pair ha (i := i) (j := j) (q := 8) (by omega) hK hH hC ?_
  filter_upwards [hu,hv,datedBudget_window ha c hη] with l hul hvl hw
  obtain ⟨hb,hb',hη',hg⟩ := hw
  have hnu : finiteCount x N (u l) :=
    (field_count_iff S hF).mp (orderedLow_mono S (le_max_left _ _) hul.degree.low)
  have hnv : finiteCount x N (v l) :=
    (field_count_iff S hF).mp (orderedLow_mono S (le_max_right _ _) hvl.degree.low)
  have he := (hbound hb hb' hη' hul.energy hvl.energy hnu hnv (t l) (s l)).2
    (hul.miss hF _ _ hb hg) (hvl.miss hF _ _ hb hg)
  exact he.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hul.price (by positivity)) hvl.price
    (norm_nonneg _) (by positivity))

private theorem lower_four_limit (h : Calibrated p A f W start)
    (R : RadialProduct.Data p A f) (hp : LowerClockPrescription R.low)
    (gain : LowerGainOrdinaryRows p A) (hF : x.F = S.fock c.hbar)
    (ha : Tendsto a atTop (𝓝[>] 0)) (t s : ℕ → ℝ) (hK : 0 ≤ K) (hH : 0 ≤ H)
    {u v : ℕ → x.H.E}
    (hu : ∀ᶠ l in atTop, DatedHardLayer x S 2 0 (a l) K (u l))
    (hv : ∀ᶠ l in atTop, DatedHardLayer x S 3 1 (a l) H (v l)) :
    Tendsto (fun l => ⟪datedLower R.low (s l) (orderedCount S 4 (v l)),
      datedLower R.low (t l) (u l)⟫_ℂ / (a l : ℂ)^3) atTop (𝓝 0) := by
  obtain ⟨η,hη,C,hC,hbound⟩ := datedLower_two_four R.low hp h.core h.generator gain
  refine datedBudget_pair ha (i := 0) (j := 1) (q := 12) (by decide) hK hH hC ?_
  filter_upwards [hu,hv,datedBudget_window ha c hη] with l hul hvl hw
  obtain ⟨hb,hb',hη',hg⟩ := hw
  have hnu : x.F.number.P {2} (u l) = u l := by simpa using hul.sharp hF
  have hnv : x.F.number.P {4} (orderedCount S 4 (v l)) = orderedCount S 4 (v l) := by
    simpa using (datedCount_bound hF 4 hvl.energy).1
  have h₄ := hvl.count hF 4
  have he := hbound hb hb' hη' hul.energy h₄.energy hnu hnv
    (hul.miss hF _ _ hb hg) (h₄.miss hF _ _ hb hg) (t l) (s l)
  exact he.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hul.price (by positivity)) h₄.price
    (norm_nonneg _) (by positivity))

theorem lower_first (h : Calibrated p A f W start)
    (R : RadialProduct.Data p A f) (hp : LowerClockPrescription R.low)
    (gain : LowerGainOrdinaryRows p A) (hF : x.F = S.fock c.hbar)
    (ha : Tendsto a atTop (𝓝[>] 0)) (t s : ℕ → ℝ) (hK : 0 ≤ K) (hH : 0 ≤ H)
    (U V : ℕ → ℕ → x.H.E)
    (hu : ∀ᶠ l in atTop, ∀ i ≤ 3, DatedHardLayer x S 2 i (a l) K (U l i))
    (hv : ∀ᶠ l in atTop, ∀ j ≤ 3, DatedHardLayer x S 3 j (a l) H (V l j))
    (h₃ : Tendsto (fun l => ⟪datedLower R.low (s l) (V l 0),
      datedLower R.low (t l) (orderedCount S 3 (U l 1))⟫_ℂ / (a l : ℂ)^3) atTop (𝓝 0))
    (h₂ : Tendsto (fun l => ⟪datedLower R.low (s l) (orderedCount S 2 (V l 1)),
      datedLower R.low (t l) (U l 0)⟫_ℂ / (a l : ℂ)^3) atTop (𝓝 0)) :
    let X := fun l i => datedLower R.low (t l) (U l i)
    let Y := fun l j => datedLower R.low (s l) (V l j)
    Tendsto (fun l => (⟪Y l 0,X l 1⟫_ℂ + ⟪Y l 1,X l 0⟫_ℂ) / (a l : ℂ)^3) atTop (𝓝 0) := by
  intro X Y
  have h₄ := h.lower_four_limit R hp gain hF ha t s hK hH
    (u := fun l => U l 0) (v := fun l => V l 1)
    (hu.mono fun _ hl => hl 0 (by decide)) (hv.mono fun _ hl => hl 1 (by decide))
  have hadd := h₃.add (h₂.add h₄)
  rw [add_zero,add_zero] at hadd
  refine hadd.congr' ?_
  filter_upwards [hu,hv,(datedBudget_energy ha).eventually (gt_mem_nhds R.low.shifts.small.1)]
    with l hul hvl hsmall
  have h₀ := hvl 0 (by decide)
  have h₁ := hul 1 (by decide)
  have h₁' := h₁.count hF 1
  have hzero := h.lower_one_three R hsmall h₁'.energy h₀.energy
    (by simpa using (datedCount_bound hF 1 h₁.energy).1)
    (by simpa using h₀.sharp hF) (t l) (s l)
  have hU : U l 1 = orderedCount S 1 (U l 1) + orderedCount S 3 (U l 1) :=
    h₁.degree.first (by decide)
  have hV : V l 1 = orderedCount S 2 (V l 1) + orderedCount S 4 (V l 1) :=
    (hvl 1 (by decide)).degree.first (by decide)
  have eU : X l 1 = datedLower R.low (t l) (orderedCount S 1 (U l 1)) +
      datedLower R.low (t l) (orderedCount S 3 (U l 1)) :=
    (congrArg (datedLower R.low (t l)) hU).trans (map_add _ _ _)
  have eV : Y l 1 = datedLower R.low (s l) (orderedCount S 2 (V l 1)) +
      datedLower R.low (s l) (orderedCount S 4 (V l 1)) :=
    (congrArg (datedLower R.low (s l)) hV).trans (map_add _ _ _)
  rw [eU,eV,inner_add_right,inner_add_left]
  simp only [X,Y,hzero,zero_add,add_div]

end RadialRegistration.Calibrated

end QG.Scalar.Scattering
