import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateBudget
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMesh
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.Calibration
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPriceChart

/-! The physical inner collar, exact stage radix and entropy room for
both scalar parity selection and the joint moving code. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.BH
open scoped Classical Topology

namespace QG.Scalar.Binding.PrivateStage

open QG.Canonical.BindingRanges (scale)
open MovingFillingFamilies (RowCell)
open PressureFillingPriceChart (price_kappa_pos)

variable {radius : Radius} {k m : ℕ}

/-- Keep the physical filling losses below the fourth inverse power of the stage. -/
def loss (k : ℕ) : ℝ := ((k : ℝ)⁻¹)^4 / 8

theorem loss_pos (hk : 0 < k) : 0 < loss k := by
  unfold loss
  positivity

private theorem inv_bounds (hk : 0 < k) : (k : ℝ)⁻¹ ≤ 1 ∧ 8 * loss k ≤ (k : ℝ)⁻¹ := by
  have h : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hk)
  have hp := pow_le_pow_of_le_one (by positivity : 0 ≤ (k : ℝ)⁻¹) h (by decide : 1 ≤ 4)
  rw [pow_one] at hp
  unfold loss
  exact ⟨h, by linarith only [hp]⟩

theorem rate_pos (hk : 0 < k) : 0 < 4*Real.pi - 2*loss k := by
  obtain ⟨h₁, h₂⟩ := inv_bounds hk
  linarith [Real.pi_gt_three]

/-- The hard radius and the hard price in this estimate come from the
same calibrated trajectory. Both nested balls lie strictly in its interior. -/
theorem inner_collar (p : Body.Calibration radius) (hk : 0 < k) :
    ∃ b e : ℝ, 0 < b ∧ b < e ∧ e < dagger radius.b ∧
      4*Real.pi - loss k < 4 * Body.boseScale b / (3 * (Body.kappa p true)^2) := by
  let f (b : ℝ) := 4 * Body.boseScale b / (3 * (Body.kappa p true)^2)
  have hc : Continuous f := by
    unfold f Body.boseScale
    fun_prop (disch := norm_num)
  have he : f (dagger radius.b) = 4 * Real.pi := by
    have h := (calibrationTest p).1
    unfold f
    rw [h]
    field_simp [(price_kappa_pos p true).ne']
  have hd : 0 < dagger radius.b := by linarith [p.volume.1.1,p.volume.2]
  have ht : Tendsto f (𝓝[<] dagger radius.b) (𝓝 (4 * Real.pi)) :=
    he ▸ hc.continuousWithinAt
  have hlt : ∀ᶠ b in 𝓝[<] dagger radius.b, b < dagger radius.b := self_mem_nhdsWithin
  have hpos : ∀ᶠ b in 𝓝[<] dagger radius.b, 0 < b :=
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hd)
  obtain ⟨b, hb, hlt, hr⟩ :=
    (hpos.and (hlt.and (ht.eventually_const_lt (sub_lt_self _ (loss_pos hk))))).exists
  obtain ⟨e, he₁, he₂⟩ := exists_between (show b < dagger radius.b from hlt)
  exact ⟨b,e,hb,he₁,he₂,hr⟩

/-- Stage is chosen independently of the fourth-root index. -/
def radix (k m : ℕ) : ℕ :=
  ⌊Real.exp ((4*Real.pi - (k : ℝ)⁻¹) * (scale m)^2)⌋₊

theorem radix_pos (hk : 0 < k) (m : ℕ) : 0 < radix k m :=
  Nat.floor_pos.mpr (Real.one_le_exp_iff.mpr
    (mul_nonneg (by linarith [(inv_bounds hk).1, Real.pi_gt_three]) (sq_nonneg _)))

theorem log_radix_le (hk : 0 < k) (m : ℕ) :
    Real.log (radix k m : ℝ) ≤ (4*Real.pi - (k : ℝ)⁻¹) * (scale m)^2 :=
  (Real.log_le_iff_le_exp (Nat.cast_pos.mpr (radix_pos hk m))).mpr (Nat.floor_le (Real.exp_nonneg _))

/-- The selection cost uses the actual finite spectral partition, with
the exterior cell. -/
def cost (k m : ℕ) : ℕ :=
  PrivateCodes.cost (Nat.card (RowCell m)) (Fintype.card (PrivateTaylor.Moment k))
    (Fintype.card (PrivateMesh.MeshIndex (scale m))) (radix k m)

private theorem mesh_le (k m : ℕ) :
    cost k m ≤ PrivateCodes.cost (Nat.card (RowCell m)) (Fintype.card (PrivateTaylor.Moment k))
      (⌈4*scale m*Real.exp (scale m)⌉₊+2) (radix k m) := by
  unfold cost PrivateCodes.cost
  have h := PrivateMesh.card_meshIndex (scale m)
  gcongr

/-- The same large scale pays the possible factor two of scalar parity
and every mixed compression against earlier cells at this stage. -/
theorem eventually_fits (hk : 0 < k) :
    ∀ᶠ m : ℕ in atTop, ∀ D D' : ℕ,
      (4*Real.pi - 2*loss k) * (scale m)^2 ≤ Real.log D →
      D ≤ 2*D' → cost k m < D' := by
  have hl := loss_pos hk
  have ht : Tendsto (fun m : ℕ => (scale m)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop k, PrivateBudget.eventually_cost_lt hl,
    ht.eventually_ge_atTop (Real.log 2 / loss k)] with m hm hf hsize D D' hD hD'
  have hs : 0 < scale m := pow_pos (Nat.cast_pos.mpr (hk.trans_le hm)) _
  have hd : 0 < D := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, Real.log_zero] at hD
    exact (mul_pos (rate_pos hk) (sq_pos_of_pos hs)).not_ge hD
  have hd' : 0 < D' := by omega
  have hcomp : Real.log D ≤ Real.log 2 + Real.log D' := by
    rw [← Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity)]
    exact Real.log_le_log (Nat.cast_pos.mpr hd) (by exact_mod_cast hD')
  have hp : Real.log 2 ≤ loss k * (scale m)^2 := by
    rw [mul_comm]
    exact (div_le_iff₀ hl).mp hsize
  refine (mesh_le k m).trans_lt (hf k (by omega) _ D' (radix_pos hk m) hd' ?_)
  have hcost := mul_le_mul_of_nonneg_right (inv_bounds hk).2 (sq_nonneg (scale m))
  linarith only [log_radix_le hk m, hD, hcomp, hp, hcost, mul_nonneg hl.le (sq_nonneg (scale m))]

end QG.Scalar.Binding.PrivateStage
