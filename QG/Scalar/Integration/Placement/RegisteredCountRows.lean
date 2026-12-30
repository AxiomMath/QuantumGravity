import QG.Scalar.Integration.Placement.RegisteredJointCut
import QG.Scalar.Integration.Placement.RegisteredBindingProtection
import QG.Scalar.Integration.Emission.RegisteredReserveProtection
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedHard
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedReserve

/-! Every shifted row is cut off by its actual count test, including
both marker copies and all moving price subspaces. The same count
exclusion handles every five- and six-particle vacancy. -/

noncomputable section
open MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace
namespace QG.Scalar.Integration.ExcessCount

open ScalarModel ScalarModel.BH Boson Witness
open Canonical.BindingRanges (scale)
open QG.Scalar.Binding (radiusCalibration)
open QG.Scalar.Binding.RowProjections (aggregate aggregateRange aggregateProjection)
open QG.Scalar.Binding.GlobalTableSpectrum (floor)
open private apply_eq_zero_of_inner from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompatibility
open private closure_span_pairing_left from QG.Scalar.BlackHoles.Microscopic.Clocks.ProtectedLoanAdmitted
open private mass_pos freeTotal_eq_mass_mul from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph

set_option autoImplicit false
set_option maxHeartbeats 700000

variable {c : Constants} {x : Realized c} {K : ℝ} {m : ℕ} {v : x.H.E}

/-- A common count budget at every unit of the dyadic or block scale. -/
theorem price {a B r e n : ℝ} {l : ℕ} (ha : 0 < a) (hB : 0 ≤ B)
    (hK : B / a ^ m ≤ K) (hr : 1 ≤ r) (he : a * r ≤ e)
    (hl : l ≤ m) (hn : n ≤ B * r ^ l) : n ≤ K * (1 + e) ^ m := by
  have hr₀ := zero_le_one.trans hr
  have hp := (div_le_iff₀ (pow_pos ha m)).mp hK
  have hK₀ := (div_nonneg hB (pow_nonneg ha.le m)).trans hK
  calc
    _ ≤ B * r ^ m := hn.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hl) hB)
    _ ≤ K * a ^ m * r ^ m := mul_le_mul_of_nonneg_right hp (pow_nonneg hr₀ m)
    _ = K * (a * r) ^ m := by rw [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg ha.le hr₀)
      (he.trans (le_add_of_nonneg_left zero_le_one)) m) hK₀

theorem noVacancy (hv : ExcessCount x m K v) (hK : 6 ≤ K) :
    QG.Scalar.Binding.MovingCompatibility.NoScalarVacancyWaves x v := by
  intro n hn
  have hn' : (n : ℝ) ≤ 6 := by rcases hn with rfl | rfl <;> norm_num
  filter_upwards [hv n] with k hk
  apply not_ne_iff.mp
  intro h
  have hD : 0 ≤ (freeTotal c.hbar k).1 :=
    (norm_nonneg _).trans (freeTotal_mem_cone c.quantum.le k)
  exact (hk _ h).not_ge ((hn'.trans hK).trans
    (le_mul_of_one_le_right (by linarith) (one_le_pow₀ (le_add_of_nonneg_right hD))))

def rowSlope (c : Constants) := c.mass * (radiusCalibration.κ ^ (-8/3:ℝ) / 4)

theorem rowSlope_pos (c : Constants) : 0 < rowSlope c :=
  mul_pos mass_pos (div_pos (Real.rpow_pos_of_pos radiusCalibration.price.1 _) (by norm_num))

variable {N : ℕ} {C τ : ℝ}
    (D : QG.Scalar.Binding.OccupiedReserve x radiusCalibration N C τ)

local notation "R" => aggregate x radiusCalibration (floor N)

include D in
theorem reserveRows (hv : ExcessCount x m K v) (hm : 5 ≤ m)
    (hK : 1 / rowSlope c ^ m ≤ K) (copy : Bool) : R copy v = 0 := by
  apply apply_eq_zero_of_inner (aggregateProjection _ _ _ _).1
  intro w
  have hrow : R copy w ∈ Body.spanAt radiusCalibration x (floor N) copy univ := by
    rw [← aggregateRange]
    exact ⟨w, rfl⟩
  apply closure_span_pairing_left hrow
  rintro z ⟨i, hi, l, g, hard, hz, hw⟩
  have hi' : 1 ≤ i := (by decide : 1 ≤ 1024).trans ((le_max_left 1024 N).trans hi)
  have hs : 1 ≤ scale i := one_le_pow₀ (by exact_mod_cast hi')
  have hW : scale i ≤ scale i ^ (5/3:ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hs (by norm_num : (1 : ℝ) ≤ 5/3)
  apply Fields.inner_eq_zero_of_wave_disjoint
  intro n
  by_cases hn : n = l + 3
  · subst n
    filter_upwards [hw, hv (l + 3)] with k hk hv' σ hσ
    by_contra hn
    have hsec : Body.sectionWave radiusCalibration x (scale i) copy hard univ g k σ ≠ 0 := by
      simpa only [hk, scale] using hσ
    obtain ⟨_, _, h, _⟩ := QG.Scalar.Binding.MarkerRows.sectionWave_witness radiusCalibration hsec
    have hn' : ((l + 3 : ℕ) : ℝ) ≤ 1 * scale i ^ 5 := by
      simpa only [Nat.cast_add, Nat.cast_ofNat, one_mul] using h.2.1
    have he := (D.enclosure i ((le_max_right 1024 N).trans hi) copy hard l univ g k σ hsec).1
    have hlo : rowSlope c * scale i ≤ (freeTotal c.hbar k).1 := by
      refine (mul_le_mul_of_nonneg_left hW (rowSlope_pos c).le).trans ?_
      rw [freeTotal_eq_mass_mul, rowSlope, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ mass_pos.le
      exact le_trans (le_of_eq (by ring)) he
    exact (hv' σ hn).not_ge (price (rowSlope_pos c) zero_le_one hK hs hlo hm hn')
  · filter_upwards [hz n hn] with k hk σ hσ
    exact (hσ (congrFun hk σ)).elim

theorem reserveMoving (hv : ExcessCount x m K v) (hm : 5 ≤ m)
    (hK : 1 / rowSlope c ^ m ≤ K) : D.fixed.moving v = 0 := by
  have h : D.fixed.moving * R true = D.fixed.moving := by
    simpa only [star_mul, (aggregateProjection x radiusCalibration (floor N) true).1.star_eq,
      D.fixed.project.1.star_eq] using congrArg star D.fixed.below
  have he : D.fixed.moving (R true v) = D.fixed.moving v := DFunLike.congr_fun h v
  rw [reserveRows D hv hm hK, map_zero] at he
  exact he.symm

theorem rows (D : QG.Scalar.Binding.BindingReserveInputs.Data x radiusCalibration N C τ)
    (hv : ExcessCount x m K v) (hm : 5 ≤ m)
    (hK : 1 / rowSlope c ^ m ≤ K) (copy : Bool) : R copy v = 0 :=
  reserveRows (.original D) hv hm hK copy

theorem moving (D : QG.Scalar.Binding.BindingReserveInputs.Data x radiusCalibration N C τ)
    (hv : ExcessCount x m K v) (hm : 5 ≤ m)
    (hK : 1 / rowSlope c ^ m ≤ K) : D.fixed.moving v = 0 :=
  reserveMoving (.original D) hv hm hK

theorem binding (D : QG.Scalar.Binding.BindingReserveInputs.Data x radiusCalibration N C τ) (hv : ExcessCount x m K v) (hm : 5 ≤ m)
    (hK : 1 / rowSlope c ^ m ≤ K) (h6 : 6 ≤ K) : D.binding D.physicalSymmetries v = v := by
  refine RegisteredEmission.binding_supported D ?_ (hv.noVacancy h6)
  change R false v + (R true v - D.fixed.moving v) = 0
  rw [rows D hv hm hK, rows D hv hm hK, moving D hv hm hK, sub_zero, add_zero]

/-- The physical binding of the selected table fixes the actual excess-count wave. -/
theorem markedBinding
    {S : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness radiusCalibration τ}
    (T : QG.Scalar.Binding.PrivateBinding.Table S N) {w : (elementaryInputs c).witness.H.E}
    (hw : ExcessCount (elementaryInputs c).witness m K w) (hm : 5 ≤ m)
    (hK : 1 / rowSlope c ^ m ≤ K) (h6 : 6 ≤ K) :
    (QG.Scalar.Binding.PrivateBinding.bind T).map w = w := by
  let D₀ := QG.Scalar.Binding.OccupiedReserve.marked T
  refine RegisteredEmission.Reserve.binding_supported T ?_ (hw.noVacancy h6)
  change aggregate _ radiusCalibration (floor N) false w +
    (aggregate _ radiusCalibration (floor N) true w - D₀.fixed.moving w) = 0
  rw [reserveRows D₀ hw hm hK false, reserveRows D₀ hw hm hK true,
    reserveMoving D₀ hw hm hK, sub_zero, add_zero]

end QG.Scalar.Integration.ExcessCount
