import QG.Scalar.Integration.Experiments.RegisteredSquareCap
import QG.Scalar.Integration.Placement.RegisteredBindingProtection
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedReserve

/-! The two rows and two vacancy ladders of the selected binding
lie outside a fixed cap on the squared ordinary frequencies. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Classical InnerProductSpace Topology
namespace QG.Scalar.Integration.SquareCap

open ScalarModel ScalarModel.BH Witness Boson Fields
open Canonical.BindingRanges (scale stripWindow)
open QG.Scalar.Binding (radiusCalibration)
open QG.Scalar.Binding.GlobalTableSpectrum (floor)
open QG.Scalar.Binding.RowProjections (aggregate aggregateProjection aggregateRange)
open private apply_eq_zero_of_inner from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompatibility
open private closure_span_pairing_left from QG.Scalar.BlackHoles.Microscopic.Clocks.ProtectedLoanAdmitted
open private section_energy_additive from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowEnergy
open private first_read assigned_read from QG.Scalar.BlackHoles.Binding.Vacancies.BindingReserveGraph
open private le_half_scale from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph
open private block_lower_ge from QG.Scalar.BlackHoles.Binding.Vacancies.BindingHeadSupport
open private below from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompletion

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

private def energyCoefficient : ℝ := radiusCalibration.κ ^ (-8/3 : ℝ) / 4

private theorem energyCoefficient_pos : 0 < energyCoefficient :=
  div_pos (Real.rpow_pos_of_pos radiusCalibration.price.1 _) (by norm_num)

private theorem eventual_scale (R : ℝ) :
    ∀ᶠ m : ℕ in atTop,
      1 ≤ m ∧ 1 < scale m ∧ R ≤ scale m / 25 ∧
      (scale m) ^ (17/16 : ℝ) + 17 * scale m ≤ (energyCoefficient/2) * (scale m) ^ (5/3 : ℝ) ∧
      R ^ 2 ≤ (energyCoefficient/2) * (scale m) ^ (19/15 : ℝ) := by
  have hscale : Tendsto scale atTop atTop :=
    (tendsto_pow_atTop (by decide : (4 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hratio : Tendsto (fun a : ℝ => a ^ (-29/48 : ℝ) + 17 * a ^ (-2/3 : ℝ)) atTop (𝓝 0) := by
    simpa only [neg_div, mul_zero, add_zero] using
      (tendsto_rpow_neg_atTop (y := 29/48) (by norm_num)).add
        ((tendsto_rpow_neg_atTop (y := 2/3) (by norm_num)).const_mul 17)
  have hsquares : Tendsto (fun a : ℝ => a ^ (19/15 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℕ),
      hscale.eventually (eventually_gt_atTop (1 : ℝ)),
      hscale.eventually (eventually_ge_atTop (25*R)),
      hscale.eventually (hratio.eventually_lt_const (half_pos energyCoefficient_pos)),
      (hsquares.comp hscale).eventually (eventually_ge_atTop (R^2 / (energyCoefficient/2)))]
    with m hm h₁ h₂ h₃ h₄
  have ha : 0 < scale m := zero_lt_one.trans h₁
  refine ⟨hm, h₁, (le_div_iff₀ (by norm_num)).mpr (by linarith), ?_,
    ((div_le_iff₀ (half_pos energyCoefficient_pos)).mp h₄).trans_eq (mul_comm _ _)⟩
  have h := mul_le_mul_of_nonneg_right h₃.le (Real.rpow_nonneg ha.le (5/3 : ℝ))
  rw [add_mul, mul_assoc, ← Real.rpow_add ha, ← Real.rpow_add ha,
    show (-29/48 + 5/3 : ℝ) = 17/16 by norm_num,
    show (-2/3 + 5/3 : ℝ) = 1 by norm_num, Real.rpow_one] at h
  exact h

variable {c : Constants} {x : Realized c} {R : ℝ} {v : x.H.E}

/-- A nonzero marker section lies outside the fixed squared-frequency cap.
The hard case uses one leg, and the static case uses the entire filling band. -/
private theorem section_square {N m n : ℕ} {C τ : ℝ}
    (D : QG.Scalar.Binding.OccupiedReserve x radiusCalibration N C τ) (hmN : N ≤ m)
    (hm : 1 ≤ m) (ha : 1 < scale m) (hR : 0 ≤ R) (hHard : R ≤ scale m / 25)
    (hSoft : (scale m) ^ (17/16 : ℝ) + 17 * scale m ≤
      (energyCoefficient/2) * (scale m) ^ (5/3 : ℝ))
    (hFill : R ^ 2 ≤ (energyCoefficient/2) * (scale m) ^ (19/15 : ℝ))
    {copy hard : Bool} {U : Set ℝ} {g : Space3 → Sector n} {k : Shell (n+3)} {σ : Spins (n+3)}
    (h : Body.sectionWave radiusCalibration x (scale m) copy hard U g k σ ≠ 0) :
    R ^ 2 ≤ ∑ i, frequency c (k i) ^ 2 := by
  cases hard with
  | true =>
    obtain ⟨π, _, hrow, _⟩ := QG.Scalar.Binding.MarkerRows.sectionWave_witness radiusCalibration h
    obtain ⟨_, _, _, _, _, _, hcounts⟩ := hrow
    let z : Fin n → Fin (n+3) := π ∘ Fin.castAdd 3
    have hnum : 0 < Body.num c (k ∘ z) (Body.hardBand (scale m)) := by
      rcases hcounts.1 with h₈ | h₉
      · change Body.num c (k ∘ z) (Body.hardBand (scale m)) = 8 at h₈
        rw [h₈]
        decide
      · change Body.num c (k ∘ z) (Body.hardBand (scale m)) = 9 at h₉
        rw [h₉]
        decide
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hnum
    have hleg : scale m / 25 < frequency c (k (z i)) := (Finset.mem_filter.mp hi).2.1
    exact (pow_le_pow_left₀ hR (hHard.trans hleg.le) 2).trans
      (Finset.single_le_sum (f := fun l => frequency c (k l) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ (z i)))
  | false =>
    obtain ⟨π, hrow, _, _, hUpper⟩ := section_energy_additive radiusCalibration hm ha h
    let z : Fin n → Fin (n+3) := π ∘ Fin.castAdd 3
    have hLow : Body.bandSum c (k ∘ z) (Body.low (scale m)) ≤ (scale m) ^ (17/16 : ℝ) :=
      hrow.2.2.2.2.2.2.2.2
    have hEnergy : energyCoefficient * (scale m) ^ (5/3 : ℝ) ≤ Body.energy c k := by
      simpa only [energyCoefficient, div_mul_eq_mul_div] using (D.enclosure m hmN copy false n U g k σ h).1
    change Body.energy c k ≤ QG.Scalar.Binding.rowBudget c (scale m) false (k ∘ z) + 17 * scale m at hUpper
    simp only [QG.Scalar.Binding.rowBudget, Bool.false_eq_true, ite_false] at hUpper
    have hf : (energyCoefficient / 2) * (scale m) ^ (5/3 : ℝ) ≤
        Body.bandSum c (k ∘ z) (Body.filling (scale m)) := by
      linarith only [hLow, hEnergy, hUpper, hSoft]
    have ha₀ : 0 < scale m := zero_lt_one.trans ha
    have hcost : (energyCoefficient/2) * (scale m) ^ (19/15 : ℝ) ≤
        (scale m) ^ (-2/5 : ℝ) * Body.bandSum c (k ∘ z) (Body.filling (scale m)) := by
      have hmul := mul_le_mul_of_nonneg_left hf (Real.rpow_nonneg ha₀.le (-2/5 : ℝ))
      rw [mul_left_comm, ← Real.rpow_add ha₀,
        show (-2/5 + 5/3 : ℝ) = 19/15 by norm_num] at hmul
      exact hmul
    have hs : (scale m) ^ (-2/5 : ℝ) * Body.bandSum c (k ∘ z) (Body.filling (scale m)) ≤
        ∑ i : Fin n, frequency c (k (z i)) ^ 2 := by
      rw [Body.bandSum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : frequency c (k (z i)) ∈ Body.filling (scale m)
      · rw [show frequency c ((k ∘ z) i) = frequency c (k (z i)) from rfl, ite_eq_left hi, pow_two]
        have hi₀ : 0 ≤ frequency c (k (z i)) := le_trans (Real.rpow_nonneg ha₀.le _) hi.1
        exact mul_le_mul_of_nonneg_right hi.1 hi₀
      · rw [show frequency c ((k ∘ z) i) = frequency c (k (z i)) from rfl, ite_eq_right hi, mul_zero]
        exact sq_nonneg _
    calc
      R ^ 2 ≤ _ := hFill
      _ ≤ _ := hcost
      _ ≤ _ := hs
      _ ≤ ∑ i, frequency c (k i) ^ 2 := by
        rw [← Equiv.sum_comp π (fun i => frequency c (k i) ^ 2), Fin.sum_univ_add]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem zero_level {H : Hilbert} {ι : Type} (A : QG.Scalar.Binding.ShiftLevels H ι)
    {i : ι} (hz : A.level 0 i = 0) (d : ℕ) : A.level d i = 0 := by
  induction d with
  | zero => exact hz
  | succ d ih => rw [← A.conjugates_level d i, ih, mul_zero, zero_mul]

/-- The first and assigned ladders only contribute on strips supported
by this fixed input. Inactive low strips have zero level at every depth. -/
private theorem binding_of_fixed_zero {N : ℕ}
    {G : QG.Scalar.Binding.FixedCompression.Inputs radiusCalibration x N} (A : QG.Scalar.Binding.BindingChainAssembly.Inputs G)
    (hN : 10 * R + 1 ≤ (N : ℝ)) (hR : 0 ≤ R) (hv : SquareCap x R v)
    (hFixed : G.fixed v = 0) : QG.Scalar.Binding.BindingChainAssembly.unitary A v = v := by
  have hmin {m : ℕ} (hm : floor N ≤ m) : 10 * R + 1 ≤ (m : ℝ) :=
    hN.trans (by exact_mod_cast (le_max_right 1024 N).trans hm)
  have hLarge {m : ℕ} (hm : floor N ≤ m) : 1024 ≤ m := (le_max_left 1024 N).trans hm
  have hFirst (d m : ℕ) : A.first.level d m v = 0 := by
    by_cases hm : floor N ≤ m
    · cases d with
      | zero =>
        have hp := DFunLike.congr_fun
          (below A.first G.fixed (QG.Scalar.Binding.BindingChainAssembly.first_head_sum A) m) v
        change A.first.level 0 m (G.fixed v) = A.first.level 0 m v at hp
        simpa only [hFixed, map_zero] using hp.symm
      | succ d =>
        apply apply_eq_zero_of_inner (A.first.projection (d+1) m).1
        intro w
        have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast ((by decide : 1 ≤ 1024).trans (hLarge hm))
        have hs : 1 ≤ scale m := one_le_pow₀ hm₁
        have hstrip : (m : ℝ) ≤ QG.Scalar.Binding.BindingHeadSupport.firstStrip m := calc
          _ ≤ scale m / 2 := le_half_scale (hLarge hm)
          _ ≤ scale m := by linarith
          _ = (scale m) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (scale m) ^ (5/3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs (by norm_num)
          _ ≤ _ := Nat.le_ceil _
        exact hv.vacancy hR
          (fun e he => ((by linarith [hmin hm] : 10 * R ≤ (m : ℝ)).trans hstrip).trans he.1)
          (first_read A m d w)
    · have hhead : A.first.level 0 m = 0 := by
        rw [QG.Scalar.Binding.BindingChainAssembly.first_head, QG.Scalar.Binding.BindingCopySupport.fixedRow_beforeFloor G (lt_of_not_ge hm)]
      rw [zero_level A.first hhead d, zero_apply]
  have hAssigned (d : ℕ) (a : ℕ × ℕ) : A.assigned.level d a v = 0 := by
    obtain ⟨m, i⟩ := a
    by_cases hi : 10 * R ≤ (i : ℝ)
    · apply apply_eq_zero_of_inner (A.assigned.projection d (m,i)).1
      exact fun w => hv.vacancy hR (fun e he => hi.trans he.1) (assigned_read A m i d w)
    · have hz : QG.Scalar.Binding.BindingChainAssembly.stripProjection G m i = 0 := by
        by_cases hm : floor N ≤ m
        · apply QG.Scalar.Binding.BindingCopySupport.strip_eq_zero_of_disjoint G
          rw [Set.disjoint_left]
          intro e he hw
          have he' : (m : ℝ) ≤ e := ((le_half_scale (hLarge hm)).trans (block_lower_ge (hLarge hm))).trans hw.1
          exact he.2.not_ge (by linarith [hmin hm])
        · exact QG.Scalar.Binding.BindingCopySupport.strip_beforeFloor G (lt_of_not_ge hm) i
      have hhead : A.assigned.level 0 (m,i) = 0 := by
        rw [QG.Scalar.Binding.BindingChainAssembly.assigned_head A, hz, mul_zero, zero_mul]
      rw [zero_level A.assigned hhead d, zero_apply]
  have hHead : A.head v = 0 := norm_eq_zero.mp (by rw [A.headNorm, hFixed, norm_zero])
  change A.head v + A.assigned.shift (A.first.shift.toContinuousLinearMap.adjoint v) = v
  rw [hHead, A.first.adjoint_identityOutside v hFirst, A.assigned.shift_identityOutside v hAssigned, zero_add]

/-- For fixed c and R, the eventual floor works on every marked table
selected at or above it, on both marker copies and all ladder depths. -/
theorem eventually_markedRows (c : Constants) (R : ℝ) (hR : 0 ≤ R) :
    ∀ᶠ N : ℕ in atTop, ∀ {τ : ℝ}
      {S : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness radiusCalibration τ}
      (T : QG.Scalar.Binding.PrivateBinding.Table S N) {v : completedHilbert.E},
      SquareCap (elementaryInputs c).witness R v →
      (∀ copy : Bool, aggregate (elementaryInputs c).witness radiusCalibration (floor N) copy v = 0) ∧
        T.fixed.moving v = 0 ∧ T.fixed.fixed v = 0 ∧ (QG.Scalar.Binding.PrivateBinding.bind T).map v = v := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (eventual_scale R)
  filter_upwards [eventually_ge_atTop M,
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (10*R+1))] with N hN hRfloor
  intro τ S T v hv
  let X := (elementaryInputs c).witness
  let D : QG.Scalar.Binding.OccupiedReserve X radiusCalibration N S.C τ := .marked T
  have hAggregate (copy : Bool) : aggregate X radiusCalibration (floor N) copy v = 0 := by
    apply apply_eq_zero_of_inner (aggregateProjection X radiusCalibration (floor N) copy).1
    intro w
    have hspan : aggregate X radiusCalibration (floor N) copy w ∈
        Body.spanAt radiusCalibration X (floor N) copy univ := by
      rw [← aggregateRange]
      exact ⟨w, rfl⟩
    apply closure_span_pairing_left hspan
    rintro u ⟨m, hm, l, g, hard, hz, hw⟩
    have hmN : N ≤ m := (le_max_right 1024 N).trans hm
    obtain ⟨hm₁, ha, hHard, hSoft, hFill⟩ := hM m (hN.trans hmN)
    apply hv.inner
    intro n
    by_cases hn : n = l + 3
    · subst n
      filter_upwards [hw] with k hk σ hσ
      change X.F.wave (l+3) u k =
        Body.sectionWave radiusCalibration X (scale m) copy hard univ g k at hk
      change X.F.wave (l+3) u k σ ≠ 0 at hσ
      have hsec : Body.sectionWave radiusCalibration X (scale m) copy hard univ g k σ ≠ 0 := by
        rw [← hk]
        exact hσ
      exact section_square D hmN hm₁ ha hR hHard hSoft hFill hsec
    · filter_upwards [hz n hn] with k hk σ hσ
      exact (hσ (congrFun hk σ)).elim
  have hMoving : D.fixed.moving v = 0 := by
    have hm : D.fixed.moving * aggregate X radiusCalibration (floor N) true = D.fixed.moving := by
      simpa only [star_mul, (aggregateProjection X radiusCalibration (floor N) true).1.star_eq,
        D.fixed.project.1.star_eq] using congrArg star D.fixed.below
    have h := DFunLike.congr_fun hm v
    change D.fixed.moving (aggregate X radiusCalibration (floor N) true v) = D.fixed.moving v at h
    rw [hAggregate true, map_zero] at h
    exact h.symm
  have hFixed : D.fixed.fixed v = 0 := by
    change aggregate X radiusCalibration (floor N) false v +
      (aggregate X radiusCalibration (floor N) true v - D.fixed.moving v) = 0
    rw [hAggregate false, hAggregate true, hMoving, sub_zero, add_zero]
  exact ⟨hAggregate, hMoving, hFixed, binding_of_fixed_zero T.chains hRfloor hR hv hFixed⟩

/-- The actual response-square spectral projection supplies the same
bounded wave to all four marked-table conclusions. -/
theorem eventually_markedSquareProjection (c : Constants) {J : ℝ} (hJ : 0 ≤ J) :
    ∀ᶠ N : ℕ in atTop, ∀ {τ : ℝ}
      {S : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness radiusCalibration τ}
      (T : QG.Scalar.Binding.PrivateBinding.Table S N) (v : completedHilbert.E),
      let w := (responseSquareObservable.spectral completedSectors).P (Iio ((J/2)/c.length^2)) v
      (∀ copy : Bool, aggregate (elementaryInputs c).witness radiusCalibration (floor N) copy w = 0) ∧
        T.fixed.moving w = 0 ∧ T.fixed.fixed w = 0 ∧ (QG.Scalar.Binding.PrivateBinding.bind T).map w = w := by
  filter_upwards [eventually_markedRows c (Real.sqrt (J/2)) (Real.sqrt_nonneg _)] with N hN
  intro τ S T v
  exact hN T (spectral (x := (elementaryInputs c).witness) completedSectors rfl hJ v)

end QG.Scalar.Integration.SquareCap
