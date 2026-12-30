import QG.Scalar.Fields.Transfers.MovingOrderedGraph
import QG.Scalar.Fields.Newton.Spin.NewtonSpinWindow
import QG.Scalar.Fields.Newton.Spin.NewtonAnnularTotal

/-! A Cartesian coefficient with all unchanged occupations summed.
The physical annulus and the joint-energy scale are independent. -/

noncomputable section

open Filter Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering
open private countShift_hasSum from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCountSum
open private newton_spin_block_adjoint from QG.Scalar.Fields.Newton.Spin.NewtonSpinWindow

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

variable {H : Hilbert} (S : Sectors H) (h : ℝ) {t : ℝ} (ht : 0 < t)
  {V : Set Space3} (hV : MeasurableSet V) {l k : ℕ} (B : NewtonSpin k →L[ℂ] NewtonSpin l)

local notation "J" => S.jointEnergy t 1
local notation "F" => S.fock h
local notation "slice" => newtonSpinBlock F hV B

private theorem spin_series_bound {x y : H.E} {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ s d, ‖slice s d x‖ ≤ C*‖trialAnnularProjection F hV (s+k) d y‖) :
    let u := fun z : ℕ × ℕ => slice z.1 z.2 x
    HasSum u (∑' z, u z) ∧ ‖∑' z, u z‖ ≤ C*‖y‖ := by
  intro u
  have bound (z : ℕ × ℕ) :
      ‖u z‖^2 ≤ C^2 * ‖trialAnnularProjection F hV (z.1+k) z.2 y‖^2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (hBound z.1 z.2) 2).trans_eq (mul_pow _ _ _)
  have major := (trialAnnularProjection_sq_summable F hV k y).mul_left (C^2)
  have small := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) bound major
  obtain ⟨sum,eq⟩ := countShift_hasSum F hV l (A := u)
    (fun z => newtonSpinBlock_output F hV B z.1 z.2 x) small
  refine ⟨sum,(sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp ?_⟩
  rw [eq,mul_pow]
  refine (small.tsum_le_tsum bound major).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (trialAnnularProjection_sq_tsum_le F hV k y) (sq_nonneg C)

include ht in
private theorem spin_series_sum (v : movingEnergyCore J) :
    let u := fun z : ℕ × ℕ => slice z.1 z.2 v.val
    HasSum u (∑' z, u z) ∧
      ‖∑' z, u z‖ ≤ ‖B‖*(1+(l:ℝ))^l * ‖movingCorePower J (l+k) v‖ := by
  refine spin_series_bound S h hV B (by positivity) fun s d => ?_
  rw [mul_assoc ‖B‖]
  exact (newtonSpinBlock_norm_le F hV B s d v.val).trans
    (mul_le_mul_of_nonneg_left (newton_spin_weight S ht hV s d l k
      (movingCorePower_graph J (l+k) v)) (norm_nonneg _))

/-- The uncut coefficient on the smooth joint core. -/
def newtonSpinSeries : movingEnergyCore J →ₗ[ℂ] H.E where
  toFun v := ∑' z : ℕ × ℕ, slice z.1 z.2 v.val
  map_add' v w := by
    simp only [Submodule.coe_add,map_add]
    exact (spin_series_sum S h ht hV B v).1.summable.tsum_add
      (spin_series_sum S h ht hV B w).1.summable
  map_smul' a v := by
    simp only [Submodule.coe_smul,map_smul,RingHom.id_apply]
    exact (spin_series_sum S h ht hV B v).1.summable.tsum_const_smul a

local notation "U" => newtonSpinSeries S h ht hV B

theorem newtonSpinSeries_hasSum (v : movingEnergyCore J) :
    HasSum (fun z : ℕ × ℕ => slice z.1 z.2 v.val) (U v) :=
  (spin_series_sum S h ht hV B v).1

theorem newtonSpinSeries_adjoint (v w : movingEnergyCore J) :
    ⟪U v,w.val⟫_ℂ = ⟪v.val,newtonSpinSeries S h ht hV B.adjoint w⟫_ℂ := by
  have left := (newtonSpinSeries_hasSum S h ht hV B v).inner (𝕜 := ℂ)
    (tendsto_const_nhds (x := w.val))
  have right := (tendsto_const_nhds (x := v.val)).inner (𝕜 := ℂ)
    (newtonSpinSeries_hasSum S h ht hV B.adjoint w)
  apply tendsto_nhds_unique_of_forall left right
  intro D
  rw [sum_inner,inner_sum]
  exact Finset.sum_congr rfl fun z _ => by
    rw [← newton_spin_block_adjoint,ContinuousLinearMap.adjoint_inner_right]

/-- On an exponential input all unchanged legs reassemble to the
original coherent pairing. -/
theorem newtonSpinSeries_coherent {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (v : movingEnergyCore J) (hv : v.val = S.expVec g) :
    ⟪S.expVec f,U v⟫_ℂ =
      ⟪newtonSpinProduct l (newton_indicator_amp hV hf),
        B (newtonSpinProduct k (newton_indicator_amp hV hg))⟫_ℂ *
      ⟪S.expVec f,S.expVec g⟫_ℂ := by
  have col := (innerSL ℂ (S.expVec f)).hasSum (newtonSpinSeries_hasSum S h ht hV B v)
  refine col.unique (((newton_annular_pair F hV (S.expVec f) (S.expVec g)).mul_left
    ⟪newtonSpinProduct l (newton_indicator_amp hV hf),
      B (newtonSpinProduct k (newton_indicator_amp hV hg))⟫_ℂ).congr_fun ?_)
  intro z
  rw [hv]
  exact newtonSpinBlock_coherent F hV B z.1 z.2 hf hg

/-- A joint cap bounds every contributing count. The unchanged
spectator energy stays on the input. -/
theorem newtonSpinSeries_cap {R : ℝ} (hR : ∀ x ∈ V, ‖x‖ ≤ R)
    {b : ℝ} (hb : 0 ≤ b) (v : movingEnergyCore J) (hv : (J).P (Iic b) v.val = v.val) :
    (J).P (Iic (b+l*(1+t*R))) (U v) = U v ∧
    ‖U v‖ ≤ ‖B‖*(1+(l:ℝ))^l * Real.sqrt ((1+b)^(l+k)) * ‖v.val‖ := by
  constructor
  · have col := newtonSpinSeries_hasSum S h ht hV B v
    exact (col.mapL ((J).P (Iic (b+l*(1+t*R))))).unique
      (col.congr_fun fun z => newtonSpinBlock_cap hV B S ht hR z.1 z.2 hv)
  · refine (spin_series_bound S h hV B (x := v.val) (y := v.val)
      (C := ‖B‖*(1+(l:ℝ))^l * Real.sqrt ((1+b)^(l+k))) (by positivity) ?_).2
    intro s d
    rw [mul_assoc ‖B‖,mul_assoc ‖B‖]
    exact (newtonSpinBlock_norm_le F hV B s d v.val).trans
      (mul_le_mul_of_nonneg_left (newton_spin_cap_weight S ht hV s d l k hb hv) (norm_nonneg _))

end QG.Scalar.Fields
