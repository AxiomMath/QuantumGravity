import QG.Scalar.Fields.Probes.Moments.ResponseRaisedMomentInitialCut
import QG.Scalar.Fields.Probes.Moments.ResponseRaisedMomentRow
import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockFactor
import QG.Scalar.BlackHoles.Microscopic.Clocks.OpeningOccupiedRestrictions
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph

/-! Joint extraction price on the original late-clock branch before the first wait. -/

noncomputable section
open MeasureTheory Set ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH QG.Recognition QG.Spectral
open scoped InnerProductSpace

namespace QG.Scalar.Fields
open QG.Boson QG.Scalar.Microscopic
open RadialEmissionBank (PhysicalSources FactorInputs factorUnitary)
open QG.Scalar.Binding.MovingShiftGraph (HeadBand kineticBand)
open private mass_pos from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph
open private response_projection_supported from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand

variable {c : Constants} {x : Realized c} {f : Factors x}
  {S : PhysicalSources x} {E : FactorInputs S} (A : PhysicalClockFactor.Inputs E f)

private abbrev clockSource := PhysicalClockFactor.Q A
private abbrev oldColumn (j : ℕ) (v : x.H.E) :=
  f.occupied.symm (PhysicalClockFactor.cosine A j v)
private abbrev emittedColumn (j : ℕ) (v : x.H.E) :=
  (A.defect j).second (PhysicalClockFactor.sine A j v)

/-- An original late input is extracted after the actual inverse placement
and binding. In cut coordinates it returns the two literal coefficients;
inverse emission cancels on the completed sine column and fixes the old
occupied preimage of the cosine column. -/
theorem response_initial_original_clock_column (hf : Assigned x f)
    (hClock : f.clockRotation = PhysicalClockFactor.unitary A)
    (hEmission : f.emission = factorUnitary E) (j : ℕ) (v w : x.H.E)
    (hReached : f.binding.symm (f.placement.symm (f.regular.symm (f.particle.symm w))) =
      clockSource A j v) :
    x.J.symm w = oldColumn A j v + emittedColumn A j v := by
  rw [response_assigned_initial_cut_eq hf w, hReached, hClock, hEmission]
  simpa only [map_zero, add_zero, sub_zero] using
    (PhysicalClockFactor.relative_columns A j v 0).1

/-- Both coefficients are charged to one original late projection.
This identity includes the whole admitted and reserve sine column. -/
theorem response_initial_original_clock_norm_sq (j : ℕ) (v : x.H.E) :
    ‖oldColumn A j v‖^2 + ‖emittedColumn A j v‖^2 = ‖clockSource A j v‖^2 := by
  let B := PhysicalClockFactor.block A j
  have hS : clockSource A j (B.sine v) = B.sine v :=
    DFunLike.congr_fun B.source_sine v
  change ‖f.occupied.symm (B.cosine v)‖^2 + ‖(A.defect j).second (B.sine v)‖^2 =
    ‖B.source v‖^2
  rw [f.occupied.symm.norm_map, (A.defect j).second_norm, hS]
  simp only [norm_sq_eq_re_inner (𝕜 := ℂ)]
  rw [← B.cosine.adjoint_inner_right, B.cosineSelfAdjoint.adjoint_eq,
    ← B.sine.adjoint_inner_right, B.sineSelfAdjoint.adjoint_eq]
  simp only [RCLike.re_to_complex]
  rw [← Complex.add_re, ← inner_add_right,
    show B.cosine (B.cosine v) + B.sine (B.sine v) = B.source v from
      DFunLike.congr_fun B.circle v,
    ← B.source.adjoint_inner_right, B.sourceProjection.isSelfAdjoint.adjoint_eq,
    show B.source (B.source v) = B.source v from
      DFunLike.congr_fun B.sourceProjection.isIdempotentElem.eq v]

/-- The full original projection on each clock row pays the joined
ordinary/raised price on the original Fock spectral graph. The finite
sums are uniform, hence give a square-summable retained family. -/
theorem response_initial_original_clock_square (support : HeadBand x (fun j v => clockSource A j v) r)
    {q : ℝ} (hq : 0 ≤ q) :
    ∃ C ≥ (0 : ℝ), ∀ (v w : x.H.E), Graph (x.F.energy.power q) v w →
      ∀ I : Finset ℕ, ∑ j ∈ I, (r j ^ q)^2 *
        (‖oldColumn A j v‖^2 + ‖emittedColumn A j v‖^2) ≤ (C * ‖w‖)^2 := by
  let B (j : ℕ) := kineticBand c support.lower support.upper (r j)
  let P (j : ℕ) := x.F.energy.P (B j)
  let a := c.mass * support.lower
  let b := c.mass * support.upper
  let K := (a^q)⁻¹
  have ha : 0 < a := mul_pos mass_pos support.lower_pos
  have hK : 0 ≤ K := inv_nonneg.mpr (Real.rpow_nonneg ha.le _)
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (b / a) (show (1 : ℝ) < 2 by norm_num)
  have hBound : BandMultiplicity B (L : ℝ) :=
    ClockBlocks.dyadicBandMultiplicity (fun j => a * r j) (fun j => b * r j) ha
      (by simpa only [mul_comm a] using (div_lt_iff₀ ha).mp hL)
      (fun _ => le_rfl) (fun _ => le_rfl)
  refine ⟨K * Real.sqrt L, by positivity, fun v w hw I => ?_⟩
  have hMeas (j : ℕ) : MeasurableSet (B j) := measurableSet_Icc
  have hLocal (j : ℕ) : r j ^ q * ‖clockSource A j v‖ ≤ K * ‖P j w‖ := by
    have hProj : P j * clockSource A j = clockSource A j := ContinuousLinearMap.ext (support.fixes j)
    have hProj' : clockSource A j * P j = clockSource A j := by
      have hQ := (A.defect j).sourceProjection.isSelfAdjoint
      have hP : IsSelfAdjoint (P j) := x.F.energy.symm _ (hMeas j)
      simpa only [star_mul, show star (clockSource A j) = clockSource A j from hQ.star_eq,
        hP.star_eq] using congrArg star hProj
    have hNorm : ‖clockSource A j v‖ ≤ ‖P j v‖ := by
      rw [← DFunLike.congr_fun hProj' v]
      have h : ‖clockSource A j‖ ≤ (1 : ℝ) := (A.defect j).sourceProjection.norm_le
      calc
        _ ≤ ‖clockSource A j‖ * ‖P j v‖ := (clockSource A j).le_opNorm (P j v)
        _ ≤ 1 * ‖P j v‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
        _ = _ := one_mul _
    have hGraph := projectionGraph (hMeas j) (powerMeas q) hw
    have hMem : ∀ᵐ e ∂x.F.energy.law (P j v), e ∈ B j :=
      response_projection_supported x.F.energy (hMeas j) v
    have hr : 0 ≤ r j := by unfold r; positivity
    have hDom : ∀ᵐ e ∂x.F.energy.law (P j v),
        ‖((r j ^ q : ℝ) : ℂ)‖ ≤ K * ‖powerSymbol q e‖ := by
      filter_upwards [hMem] with e he
      have hlo : a * r j ≤ e := he.1
      have he₀ : 0 ≤ e := (mul_nonneg ha.le hr).trans hlo
      have hp := Real.rpow_le_rpow (mul_nonneg ha.le hr)
        (hlo.trans (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1))) hq
      rw [Real.mul_rpow ha.le hr] at hp
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hr _),
        powerSymbol, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      calc
        _ = K * (a^q * r j^q) := by
          rw [← mul_assoc, show K * a^q = 1 from inv_mul_cancel₀ (Real.rpow_pos_of_pos ha _).ne',
            one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left hp hK
    obtain ⟨z, hz, hzn⟩ := graphOfDomination measurable_const (powerMeas q) hGraph hK hDom
    rw [graphUnique hz (graphConst _ (P j v) ((r j^q : ℝ) : ℂ)),
      norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hr _)] at hzn
    exact (mul_le_mul_of_nonneg_left hNorm (Real.rpow_nonneg hr _)).trans hzn
  calc
    _ = ∑ j ∈ I, (r j ^ q * ‖clockSource A j v‖)^2 := by
      simp only [response_initial_original_clock_norm_sq, mul_pow]
    _ ≤ ∑ j ∈ I, (K * ‖P j w‖)^2 := Finset.sum_le_sum fun j _ =>
      pow_le_pow_left₀ (by unfold r; positivity) (hLocal j) 2
    _ = K^2 * ∑ j ∈ I, ‖P j w‖^2 := by simp only [mul_pow, Finset.mul_sum]
    _ ≤ K^2 * ((L : ℝ) * ‖w‖^2) := mul_le_mul_of_nonneg_left
      (bandAnalysis x.F.energy B hMeas hBound I w) (sq_nonneg _)
    _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg L), mul_assoc]

/-- The inverse-placed two-sided waves and checked fixed-binding test
supply the original clock square sum directly on the graph immediately
after inverse placement. Inverse binding imposes no graph premise on
this clock branch. -/
theorem response_initial_clock_square_after_placement
    {J : ℝ} (D : QG.Canonical.BH.HighClock x f J)
    {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
    (binding : QG.Canonical.BindingRanges.Binding M)
    (hFull : ∀ j v, clockSource A j v = lateProjection D j v)
    (hBinding : OpeningOccupiedRestrictions.BindingSupport D M)
    {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi)
    (hWaves : OpeningSourceBands.InversePlacedEnergy D lo hi)
    {q : ℝ} (hq : 0 ≤ q) :
    ∃ C ≥ (0 : ℝ), ∀ (v w : x.H.E),
      let pre := f.placement.symm (f.regular.symm (f.particle.symm v))
      let atClock := f.binding.symm pre
      Graph (x.F.energy.power q) pre w →
      ∀ I : Finset ℕ, ∑ j ∈ I, (r j ^ q)^2 *
        (‖oldColumn A j atClock‖^2 + ‖emittedColumn A j atClock‖^2) ≤ (C * ‖w‖)^2 := by
  have hLate := OpeningOccupiedRestrictions.binding_fixes_lateProjection binding hBinding
  have hSupport : HeadBand x (fun j v => clockSource A j v) r := by
    refine ⟨lo, hi, hlo, hhi, fun j v => ?_⟩
    rw [hFull]
    exact OpeningSourceBands.energy_of_inversePlaced D hWaves hLate j v
  obtain ⟨C, hC, hSquare⟩ := response_initial_original_clock_square A hSupport hq
  refine ⟨C, hC, ?_⟩
  intro v w pre atClock hw I
  have hSame (j : ℕ) : clockSource A j atClock = clockSource A j pre := by
    let P := clockSource A j
    have hP : P.adjoint = P := (A.defect j).sourceProjection.isSelfAdjoint.adjoint_eq
    have hFix (a : x.H.E) : f.binding (P a) = P a := by
      change f.binding (clockSource A j a) = clockSource A j a
      rw [hFull]
      exact hLate j a
    apply ext_inner_left ℂ
    intro a
    change ⟪a, P (f.binding.symm pre)⟫_ℂ = ⟪a, P pre⟫_ℂ
    rw [← P.adjoint_inner_left, hP, ← f.binding.inner_map_map (P a) (f.binding.symm pre),
      hFix, f.binding.apply_symm_apply]
    simpa only [hP] using P.adjoint_inner_left pre a
  calc
    _ = ∑ j ∈ I, (r j ^ q)^2 *
        (‖oldColumn A j pre‖^2 + ‖emittedColumn A j pre‖^2) := by
      simp only [response_initial_original_clock_norm_sq, hSame]
    _ ≤ _ := hSquare pre w hw I

/-- The original signed clock input has an occupied output and a complete
emission output at each retained price. -/
def response_initialClockColumn (u : x.H.E) (j : ℕ × Bool) : x.H.E :=
  if j.2 then emittedColumn A j.1 u else oldColumn A j.1 u

/-- Synthesize the two original clock outputs at each retained bin from
the weighted square sum, the actual carrier overlap, and the row
enclosures. On a fully retained clock input this is the literal initial
inverse word, including both late factors. -/
theorem response_initial_original_clock_retained
    (FockRows : Sectors x.H) (hf : Assigned x f)
    (hClock : f.clockRotation = PhysicalClockFactor.unitary A)
    (hEmission : f.emission = factorUnitary E)
    (v : x.H.E) (I : Finset ℕ)
    (hReached : f.binding.symm (f.placement.symm (f.regular.symm (f.particle.symm v))) =
      ∑ j ∈ I, clockSource A j
        (f.binding.symm (f.placement.symm (f.regular.symm (f.particle.symm v)))))
    {X : Type} [MeasurableSpace X] (obs : ℕ × Bool → ShellObservable X)
    (D : ℕ × Bool → Set X) (hD : ∀ j, MeasurableSet (D j))
    {N R K B₁ B₂ B₃ B₄ : ℝ} (hN : 0 ≤ N) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (h₁ : 0 ≤ B₁) (h₂ : 0 ≤ B₂) (h₃ : 0 ≤ B₃) (h₄ : 0 ≤ B₄)
    (scale : ℕ × Bool → ℝ)
    (hOverlap : ∀ n (k : Shell n), ∑ j ∈ I ×ˢ (Finset.univ : Finset Bool),
      ‖ind (D j) ((obs j).value n k)‖^2 ≤ N)
    (hRows :
      let u := f.binding.symm (f.placement.symm (f.regular.symm (f.particle.symm v)))
      ∀ j ∈ I ×ˢ (Finset.univ : Finset Bool),
        let w := response_initialClockColumn A u j
        ((obs j).spectral FockRows).P (D j) w = w ∧
        1 ≤ scale j ∧ scale j ^ (3/5 : ℝ) ≤ K * r j.1 ∧
        ResponsePlacementSupport FockRows (scale j) B₁ B₂ B₃ w ∧
        (∀ᵐ e ∂(FockRows.fock c.hbar).energy.law w, e ≤ B₄ * scale j))
    (hSquare :
      let u := f.binding.symm (f.placement.symm (f.regular.symm (f.particle.symm v)))
      ∑ j ∈ I, (r j ^ (23/15 : ℝ))^2 *
        (‖oldColumn A j u‖^2 + ‖emittedColumn A j u‖^2) ≤ R^2) :
    let C := 1 + ((1 + B₄) ^ (1/2 : ℝ) +
        (B₁ ^ (7/15 : ℝ) * B₂ ^ (8/15 : ℝ) + (2 : ℝ) ^ (8/15 : ℝ) * B₃)) *
          K ^ (23/15 : ℝ)
    ∃ z m, Graph ((FockRows.fock c.hbar).energy.power (1/2)) (x.J.symm v) z ∧
      ResponseMomentGraph FockRows 2 (x.J.symm v) m ∧
      ‖z‖ + ‖m‖ ≤ 2 * Real.sqrt N * (C * R) := by
  intro C
  let u := f.binding.symm (f.placement.symm (f.regular.symm (f.particle.symm v)))
  let α : ℝ := 23/15
  let price (j : ℕ × Bool) := C * r j.1 ^ α
  let columns := response_initialClockColumn A u
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hPrice (j : ℕ) : 1 ≤ r j := by unfold r; exact one_le_pow₀ (by norm_num)
  have hFinite : ∑ j ∈ I ×ˢ (Finset.univ : Finset Bool), (price j * ‖columns j‖)^2 ≤ (C * R)^2 := by
    classical
    have hBool : (Finset.univ : Finset Bool) = {false, true} := by decide
    rw [Finset.sum_product]
    calc
      _ = C^2 * (∑ j ∈ I, (r j ^ α)^2 *
          (‖oldColumn A j u‖^2 + ‖emittedColumn A j u‖^2)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [hBool]
        simp only [Finset.sum_insert, Finset.mem_singleton,
          not_false_eq_true, Finset.sum_singleton, price, columns, response_initialClockColumn,
          Bool.false_eq_true, ite_false, ite_true]
        ring
      _ ≤ C^2 * R^2 := mul_le_mul_of_nonneg_left hSquare (sq_nonneg _)
      _ = _ := (mul_pow _ _ _).symm
  obtain ⟨z, m, hz, hm, hNorm⟩ := response_retained_moment_synthesis FockRows
    (I ×ˢ (Finset.univ : Finset Bool)) obs D hD hN hOverlap columns
    (fun j hj => (hRows j hj).1) price (fun j hj => by
      obtain ⟨_, hs, hp, hPlacement, hCap⟩ := hRows j hj
      exact response_raised_moment_row FockRows c.quantum hs (hPrice j.1) hK
        h₁ h₂ h₃ h₄ hp hPlacement hCap)
  have hEq : (∑ j ∈ I ×ˢ (Finset.univ : Finset Bool), columns j) = x.J.symm v := by
    classical
    have hBool : (Finset.univ : Finset Bool) = {false, true} := by decide
    rw [Finset.sum_product, response_assigned_initial_cut_eq hf v]
    change _ = f.emission.symm (f.occupied.symm (f.clockRotation u))
    have hu : u = ∑ j ∈ I, clockSource A j u := hReached
    conv_rhs => rw [hu, map_sum, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hBool, hEmission, hClock]
    simpa only [Finset.sum_insert, Bool.false_ne_true, Finset.mem_singleton,
      not_false_eq_true, Finset.sum_singleton, columns, response_initialClockColumn,
      Bool.false_eq_true, ite_false, ite_true, map_zero, add_zero, sub_zero] using
      (PhysicalClockFactor.relative_columns A j u 0).1.symm
  rw [hEq] at hz hm
  refine ⟨z, m, hz, hm, hNorm.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (Real.sqrt_le_sqrt hFinite).trans_eq (Real.sqrt_sq (mul_nonneg hC hR))

end QG.Scalar.Fields
