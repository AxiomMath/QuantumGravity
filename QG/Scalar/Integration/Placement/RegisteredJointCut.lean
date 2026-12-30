import QG.Scalar.Integration.Placement.RegisteredCutAlgebra
import QG.Scalar.Integration.Emission.RegisteredResidualProjection
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowTableSpectrum
import QG.Boson.Scale

/-! Transfer a sublevel estimate to the joint observable N+D.
The unitary acts as the identity on all waves with excess count.
On an input of bounded N+D, the high output tail is itself such
a wave, so its norm vanishes by unitarity. -/

noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Boson Canonical.BodyPlacement
open QG.Scalar.Binding.RowTableSpectrum (sectors)
open private moment_compl from QG.Scalar.BlackHoles.Binding.Receipts.ReservedMoment

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {c : Constants} {x : Realized c} {m : ℕ} {K : ℝ}

def ExcessCount (x : Realized c) (m : ℕ) (K : ℝ) (v : x.H.E) : Prop :=
  Supported x v fun n k _ => K * (1 + (freeTotal c.hbar k).1) ^ m < n

abbrev joint (x : Realized c) := (sectors x).jointEnergy c.hbar 1

private theorem ordinary_of_joint {t : ℝ} {v : x.H.E}
    (hv : (joint x).P (Iic t) v = v) : x.F.energy.P (Iic t) v = v := by
  have hw (n : ℕ) := (shellEnergy c.hbar 1).spectral_event (sectors x) (Iic t) measurableSet_Iic n v
  rw [x.F.totalEnergy _ measurableSet_Iic]
  apply (sectors x).ext
  intro n
  filter_upwards [hw n, x.F.particles (Prod.fst ⁻¹' Iic t) (measurable_fst measurableSet_Iic) n v]
    with k hk hp
  change x.F.wave n ((joint x).P (Iic t) v) k = _ at hk
  rw [hv, shellEnergy_value, mul_one] at hk
  change x.F.wave n (x.F.charge.P (Prod.fst ⁻¹' Iic t) v) k = x.F.wave n v k
  rw [hp]
  split_ifs with he
  · rfl
  have h : (freeTotal c.hbar k).1 + (n : ℝ) ∉ Iic t := fun h =>
    he (show (freeTotal c.hbar k).1 ≤ t from
      (le_add_of_nonneg_right (Nat.cast_nonneg n)).trans (show _ ≤ t from h))
  rw [ite_eq_right h] at hk
  exact hk.symm

private theorem high_excess {s t : ℝ} (hK : 0 ≤ K) (ht : s + K * (1 + s) ^ m ≤ t)
    {v : x.H.E} (hv : x.F.energy.P (Iic s) v = v) :
    ExcessCount x m K ((joint x).P (Ioi t) v) := by
  rw [x.F.totalEnergy _ measurableSet_Iic] at hv
  intro n
  filter_upwards [(shellEnergy c.hbar 1).spectral_event (sectors x) (Ioi t) measurableSet_Ioi n v,
    x.F.particles (Prod.fst ⁻¹' Iic s) (measurable_fst measurableSet_Iic) n v]
    with k hk hp σ hn
  change x.F.wave n ((joint x).P (Ioi t) v) k = _ at hk
  rw [shellEnergy_value, mul_one] at hk
  rw [hv] at hp
  have h : (freeTotal c.hbar k).1 + (n : ℝ) ∈ Ioi t := by
    by_contra h
    rw [hk, ite_eq_right h] at hn
    exact hn rfl
  have hD : freeTotal c.hbar k ∈ Prod.fst ⁻¹' Iic s := by
    by_contra hD
    rw [ite_eq_right hD] at hp
    rw [hk, ite_eq_left h, show (sectors x).wave n v k = 0 from hp] at hn
    exact hn rfl
  have h₀ : 0 ≤ (freeTotal c.hbar k).1 := by
    rw [freeTotal_time]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg c.quantum.le (norm_nonneg _))
  have hb := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity : 0 ≤ 1 + (freeTotal c.hbar k).1)
      (add_le_add_right (show (freeTotal c.hbar k).1 ≤ s from hD) 1) m) hK
  linarith only [show t < _ from h, show (freeTotal c.hbar k).1 ≤ s from hD, ht, hb]

theorem fixed_tail {H : Hilbert} {A : Spectrum H} (U : Unitary H H) {v : H.E}
    {s t : ℝ} (hv : A.P (Iic s) v = v) (hst : s ≤ t)
    (hfix : U (A.P (Ioi t) (U v)) = A.P (Ioi t) (U v)) :
    A.P (Iic t) (U v) = U v := by
  let w := A.P (Ioi t) (U v)
  change U w = w at hfix
  have htop : A.P (Ioi t) w = w := by
    have he := A.inter (Ioi t) (Ioi t) measurableSet_Ioi measurableSet_Ioi
    rw [inter_self] at he
    exact DFunLike.congr_fun he.symm _
  have hz : w = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    calc
      _ = ⟪w, U v⟫_ℂ := by
        conv_rhs => lhs; rw [← htop, ← (A.symm _ measurableSet_Ioi).adjoint_eq]
        rw [ContinuousLinearMap.adjoint_inner_left]
      _ = ⟪U w, U v⟫_ℂ := by rw [hfix]
      _ = 0 := by
        rw [U.inner_map_map]
        exact RegisteredEmission.high_orthogonal htop hv hst
  have hc := moment_compl A t (U v)
  change A.P (Iic t) (U v) + w = _ at hc
  rw [hz, add_zero] at hc
  exact hc

/-- The exponent is independent of the order of the requested joint graph.
The excess-count identity is needed only in the forward direction. -/
theorem CutGrowth.joint {U : Unitary x.H x.H} {α : ℝ}
    (hU : CutGrowth x.F.energy (unitaryOp U) α) (hα : 1 ≤ α)
    (hm : 1 ≤ m) (hK : 0 ≤ K) (fixed : ∀ v, ExcessCount x m K v → U v = v) :
    CutGrowth (QG.Scalar.Integration.joint x) (unitaryOp U) (α * m) := by
  obtain ⟨C, hC, hg⟩ := hU
  have hM := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hK) (show 1 ≤ C ^ m from one_le_pow₀ hC)
  refine ⟨(1 + K) * C ^ m, hM, ?_⟩
  intro b hb v hv
  let s := C * b ^ α - 1
  let t := (1 + K) * C ^ m * b ^ (α * m) - 1
  let w := (QG.Scalar.Integration.joint x).P (Ioi t) (U v)
  have hs' : 1 + s = C * b ^ α := by unfold s; ring
  have hs : b ≤ 1 + s := by
    rw [hs']
    exact (show b ≤ b ^ α by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hb hα).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg (zero_le_one.trans hb) _) hC)
  have hst : s + K * (1 + s) ^ m ≤ t := by
    have hpow : (1 + s) ^ m = C ^ m * b ^ (α * m) := by
      rw [hs', mul_pow, Real.rpow_mul_natCast (zero_le_one.trans hb)]
    have hle : 1 + s ≤ (1 + s) ^ m := le_self_pow₀ (hb.trans hs) (by omega)
    have ht : t = (1 + K) * (1 + s) ^ m - 1 := by unfold t; rw [hpow, ← mul_assoc]
    rw [ht]
    linarith
  have hlow : x.F.energy.P (Iic s) (U v) = U v := hg b hb v (ordinary_of_joint hv)
  have hfix : U w = w := fixed w (high_excess hK hst hlow)
  exact fixed_tail U hv (by
    linarith only [hs, hst, mul_nonneg hK (pow_nonneg (zero_le_one.trans (hb.trans hs)) m)]) hfix

end QG.Scalar.Integration
