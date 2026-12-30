import QG.Scalar.Scattering.PairComparison.PairLiftIntegrability
import QG.Scalar.Scattering.PairComparison.PairWeight

/-! Absolute integrability of the running-charge term in the actual
all-scalar two-body prescription. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

private abbrev PairState := Shell 2 × Shell 2

def scalarPairArgs (c : Constants) (p q : Shell 2) (i j : Spins 2) : ℝ × ℝ :=
  let ξ := c.G * invariantMass (total p) ^ 2 / c.hbar
  let b := pairCos p q i j
  let r := (1-b)/2
  let d := r*(1-r)
  let w := ξ * Real.sqrt (1-d)
  let v := d / (1-d) ^ (3/2 : ℝ)
  (w, 4*w/v)

/-- The unadjusted running-charge term in the scalar pair entry. -/
def scalarChargePairEntry (A : CollisionData) (c : Constants) : KernelRS 2 2 :=
  fun p q i j =>
    if allScalar i ∧ allScalar j then
      let wz := scalarPairArgs c p q i j
      ((1 - A.zeta (wz.1 / A.edge)) * Real.pi * A.u wz.2 : ℝ)
    else 0

/-- The scalar pair prescription is the sum of its edge and running-charge terms. -/
theorem pairKernel_split_scalarCharge (A : CollisionData) (c : Constants) (full : Bool)
    (p q : Shell 2) (i j : Spins 2) (hi : allScalar i) (hj : allScalar j) :
    pairKernel A c full p q i j =
      (let ξ := c.G * invariantMass (total p) ^ 2 / c.hbar
       let b := pairCos p q i j
       let r := (1-b)/2
       let d := r*(1-r)
       let w := ξ * Real.sqrt (1-d)
       let v := d / (1-d) ^ (3/2 : ℝ)
       let z := 4*w/v
       let Q := if w ≤ A.edge then edgeQ A.χ w v else 0
       ((A.zeta (w / A.edge)) * (Real.pi*z*Q + Q^2*(loopInput ξ r A.μ A.contact).re) : ℝ)) +
      scalarChargePairEntry A c p q i j := by
  simp only [pairKernel, scalarChargePairEntry, scalarPairArgs, hi, hj, and_self, ite_true, Complex.ofReal_add]

private theorem scalarPairArgs_nonneg (c : Constants) (p q : Shell 2) (i j : Spins 2) :
    0 ≤ (scalarPairArgs c p q i j).2 := by
  let b := pairCos p q i j
  have hb : |b| ≤ 1 := by
    dsimp only [b, pairCos]
    refine (abs_real_inner_le_norm _ _).trans ?_
    simpa only [one_mul] using
      mul_le_mul (norm_unitDirection_le_one _) (norm_unitDirection_le_one _) (norm_nonneg _) zero_le_one
  let r := (1 - b) / 2
  have hr : 0 ≤ r := by dsimp [r]; linarith [(abs_le.mp hb).2]
  have hR : 0 ≤ 1 - r := by dsimp [r]; linarith [(abs_le.mp hb).1]
  have hd : 0 ≤ 1 - r * (1 - r) := by nlinarith [sq_nonneg (r - 1 / 2)]
  have hξ : 0 ≤ c.G * invariantMass (total p) ^ 2 / c.hbar :=
    div_nonneg (mul_nonneg c.gravity.le (sq_nonneg _)) c.quantum.le
  change 0 ≤ 4 * (c.G * invariantMass (total p) ^ 2 / c.hbar *
    Real.sqrt (1 - r * (1 - r))) / (r * (1 - r) / (1 - r * (1 - r)) ^ (3 / 2 : ℝ))
  exact div_nonneg (mul_nonneg (by norm_num) (mul_nonneg hξ (Real.sqrt_nonneg _)))
    (div_nonneg (mul_nonneg hr hR) (Real.rpow_nonneg hd _))

private theorem scalarPairArgs_measurable (c : Constants) (i j : Spins 2) :
    Measurable (fun z : PairState => scalarPairArgs c z.1 z.2 i j) := by
  let ξ (z : PairState) := c.G * invariantMass (total z.1) ^ 2 / c.hbar
  let b (z : PairState) := pairCos z.1 z.2 i j
  have hξ : Measurable ξ := by unfold ξ invariantMass total nullVec minkowski; fun_prop
  have hb : Measurable b := by
    unfold b pairCos unitDirection rest boostTo invariantMass total nullVec minkowski
    dsimp only
    fun_prop
  let r (z : PairState) := (1 - b z) / 2
  let d (z : PairState) := r z * (1 - r z)
  have hr : Measurable r := (measurable_const.sub hb).div_const _
  have hd : Measurable d := hr.mul (measurable_const.sub hr)
  have hw : Measurable (fun z => ξ z * Real.sqrt (1 - d z)) := by fun_prop
  have hv : Measurable (fun z => d z / (1 - d z) ^ (3 / 2 : ℝ)) :=
    hd.div ((Real.continuous_rpow_const (by norm_num : 0 ≤ (3 / 2 : ℝ))).measurable.comp
      (measurable_const.sub hd))
  exact hw.prodMk ((measurable_const.mul hw).div hv)

theorem measurable_scalarChargePairEntry (A : CollisionData) (c : Constants) (i j : Spins 2) :
    Measurable (fun z : PairState => scalarChargePairEntry A c z.1 z.2 i j) := by
  classical
  by_cases h : allScalar i ∧ allScalar j
  · simp only [scalarChargePairEntry, ite_eq_left h]
    let w (z : PairState) := (scalarPairArgs c z.1 z.2 i j).1
    let t (z : PairState) := (scalarPairArgs c z.1 z.2 i j).2
    let U := (Ioi (0 : ℝ)).piecewise A.u (fun _ => A.u 0)
    have hU : Measurable U :=
      A.positive.2.2.2.1.measurable_piecewise continuous_const.continuousOn measurableSet_Ioi
    have ht (z : PairState) : A.u (t z) = U (t z) := by
      have hn := scalarPairArgs_nonneg c z.1 z.2 i j
      by_cases hz : 0 < t z
      · simp [U, hz]
      · have hh : t z = 0 := le_antisymm (le_of_not_gt hz) hn
        simp [U, hh]
    have hw : Measurable w := (scalarPairArgs_measurable c i j).fst
    have ht' : Measurable t := (scalarPairArgs_measurable c i j).snd
    have hα : Measurable (fun z => A.zeta (w z / A.edge)) := by
      unfold CollisionData.zeta
      exact measurable_const.sub ((A.smooth 0).continuous.measurable.comp
        (measurable_const.mul (hw.div_const A.edge)))
    change Measurable (fun z => (((1 - A.zeta (w z / A.edge)) * Real.pi * A.u (t z) : ℝ) : ℂ))
    simp_rw [ht]
    exact Complex.continuous_ofReal.measurable.comp
      (((measurable_const.sub hα).mul measurable_const).mul (hU.comp ht'))
  · simp only [scalarChargePairEntry, ite_eq_right h]
    exact measurable_const

/-- The scalar running-charge term is uniformly bounded on all shell inputs. -/
theorem norm_scalarChargePairEntry_le (A : CollisionData) (c : Constants) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p q i j, ‖scalarChargePairEntry A c p q i j‖ ≤ B := by
  obtain ⟨B, hB, hBu⟩ := positive_u_bound A
  let L := max B |A.u 0|
  have hL : 0 ≤ L := hB.trans (le_max_left _ _)
  have hU (z : ℝ) (hz : 0 ≤ z) : |A.u z| ≤ L := by
    rcases hz.eq_or_lt with h | h
    · rw [← h]
      exact le_max_right _ _
    · exact (hBu _ h).trans (le_max_left _ _)
  refine ⟨Real.pi * L, by positivity, fun p q i j => ?_⟩
  classical
  by_cases h : allScalar i ∧ allScalar j
  · let wz := scalarPairArgs c p q i j
    let e := 2 * (wz.1 / A.edge)
    have hstep := step_bounds A e
    rw [scalarChargePairEntry, ite_eq_left h, Complex.norm_real, Real.norm_eq_abs,
      CollisionData.zeta]
    change |(1 - (1 - A.χ e)) * Real.pi * A.u wz.2| ≤ Real.pi * L
    rw [sub_sub_cancel, abs_mul, abs_mul, abs_of_nonneg hstep.1, abs_of_nonneg Real.pi_pos.le]
    calc
      _ ≤ 1 * Real.pi * L :=
        mul_le_mul (mul_le_mul_of_nonneg_right hstep.2 Real.pi_pos.le)
          (hU wz.2 (scalarPairArgs_nonneg c p q i j)) (abs_nonneg _) (by positivity)
      _ = _ := by rw [one_mul]
  · simp [scalarChargePairEntry, h, show 0 ≤ Real.pi * L by positivity]

/-- The actual scalar running-charge term obeys both weighted shell marginal
bounds at every energy cutoff. -/
theorem scalarChargePair_weightedMarginals {c : Constants} {x : Realized c}
    (p : Packets x) (A : CollisionData) (D : ℝ) :
    ShellWeightedMarginals p (scalarChargePairEntry A c) D := by
  apply pairWeightedMarginals_of_fibreSchur p _ (measurable_scalarChargePairEntry A c)
  apply pairFibreSchurBound_of_entry_le
  obtain ⟨B, hB, h⟩ := norm_scalarChargePairEntry_le A c
  exact fun i j => ⟨B, hB, fun P _ _ a b => h (boostedRestPair P a) (boostedRestPair P b) i j⟩

/-- Every spectator-count contribution of the actual scalar running-charge
term is jointly absolutely integrable for finite-energy Fock inputs. -/
theorem integrable_spectator_scalarChargePair {c : Constants} {x : Realized c}
    (p : Packets x) (A : CollisionData) {D : ℝ} {n : ℕ} (u v : x.H.E)
    (hu : boundedEnergy x D u) (hv : boundedEnergy x D v) (a : Spins n) :
    Integrable (fun z : Shell n × PairState =>
      contraction (scalarChargePairEntry A c) (spectator x u z.1 a) (spectator x v z.1 a) z.2)
      ((volume : Measure (Shell n)).prod (p.measure 2 2)) :=
  integrable_spectator_contraction_of_weightedMarginals p (by decide) (by decide) _
    (measurable_scalarChargePairEntry A c) (scalarChargePair_weightedMarginals p A D) u v hu hv a

end QG.Scalar.Scattering
