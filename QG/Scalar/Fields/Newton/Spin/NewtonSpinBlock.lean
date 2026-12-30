import QG.Scalar.Fields.Newton.Spin.NewtonSpinInput
import QG.Scalar.Fields.Newton.Spin.NewtonSpinCapPair
import QG.Scalar.Fields.Newton.Spin.NewtonSpinCapWeight
import QG.Scalar.Fields.Newton.Spin.NewtonSpinWeight

/-! A changed-leg coefficient at fixed unchanged occupations. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering FittedCartesianSymmetry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {H : Hilbert} {h : ℝ} (F : Fock H h) {V : Set Space3} (hV : MeasurableSet V)
  {l k : ℕ} (B : NewtonSpin k →L[ℂ] NewtonSpin l)

/-- The two normalized inputs have identical spectator coordinates.
Act only on the spin fibre with the coefficient B. -/
def newtonSpinBlock (s d : ℕ) : Op H :=
  (newtonSpinInput F hV s d l).adjoint.comp
    ((B.compLpL 2 (spectatorMeasure V s d)).comp (newtonSpinInput F hV s d k))

theorem newtonSpinBlock_pair (s d : ℕ) (v w : H.E) :
    ⟪v, newtonSpinBlock F hV B s d w⟫_ℂ =
      ⟪newtonSpinInput F hV s d l v,
        B.compLpL 2 (spectatorMeasure V s d) (newtonSpinInput F hV s d k w)⟫_ℂ :=
  (newtonSpinInput F hV s d l).adjoint_inner_right _ _

private theorem spinInput_projection (s d n : ℕ) (v : H.E) :
    newtonSpinInput F hV s d n (trialAnnularProjection F hV (s+n) d v) =
      newtonSpinInput F hV s d n v := by
  let P := trialAnnularProjection F hV (s+n) d
  have hZero : P (P v - v) = 0 := by rw [map_sub, trialAnnularProjection_idempotent, sub_self]
  have hq := newtonSpinInput_norm_le F hV s d n (P v - v)
  rw [hZero, norm_zero, mul_zero] at hq
  have hz := norm_eq_zero.mp (le_antisymm hq (norm_nonneg _))
  rw [map_sub, sub_eq_zero] at hz
  exact hz

/-- The output may change the active count from s+k to s+l but
retains all d spectator legs outside the annulus. -/
theorem newtonSpinBlock_output (s d : ℕ) (v : H.E) :
    trialAnnularProjection F hV (s+l) d (newtonSpinBlock F hV B s d v) =
      newtonSpinBlock F hV B s d v := by
  apply ext_inner_left ℂ
  intro w
  rw [← ContinuousLinearMap.adjoint_inner_left,
    (trialAnnularProjection_selfAdjoint F hV _ _).adjoint_eq, newtonSpinBlock_pair,
    newtonSpinBlock_pair, spinInput_projection]

/-- The operator at a fixed input occupation costs exactly the two
ladder factors in addition to the spin operator norm. -/
theorem newtonSpinBlock_norm_le (s d : ℕ) (v : H.E) :
    ‖newtonSpinBlock F hV B s d v‖ ≤ ‖B‖ *
      (Real.sqrt (((s+l).factorial : ℝ) / s.factorial) *
       Real.sqrt (((s+k).factorial : ℝ) / s.factorial) *
       ‖trialAnnularProjection F hV (s+k) d v‖) := by
  let u := newtonSpinBlock F hV B s d v
  let a (n : ℕ) := Real.sqrt (((s+n).factorial : ℝ) / s.factorial)
  have hLeft : ‖newtonSpinInput F hV s d l u‖ ≤ a l * ‖u‖ := by
    have bound := newtonSpinInput_norm_le F hV s d l u
    rwa [show trialAnnularProjection F hV (s+l) d u = u from newtonSpinBlock_output F hV B s d v] at bound
  let W := B.compLpL 2 (spectatorMeasure V s d)
  have hRight : ‖W (newtonSpinInput F hV s d k v)‖ ≤
      ‖B‖ * (a k * ‖trialAnnularProjection F hV (s+k) d v‖) :=
    (W.le_of_opNorm_le B.norm_compLpL_le _).trans
      (mul_le_mul_of_nonneg_left (newtonSpinInput_norm_le F hV s d k v) (norm_nonneg _))
  by_cases hu : ‖u‖ = 0
  · change ‖u‖ ≤ _
    rw [hu]
    positivity
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu))
  calc
    ‖u‖ * ‖u‖ = ‖⟪u, newtonSpinBlock F hV B s d v⟫_ℂ‖ := by
      change ‖u‖ * ‖u‖ = ‖⟪u,u⟫_ℂ‖
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, pow_two]
    _ ≤ (a l * ‖u‖) * (‖B‖ * (a k * ‖trialAnnularProjection F hV (s+k) d v‖)) := by
      rw [newtonSpinBlock_pair]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul hLeft hRight (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
    _ = _ := by unfold a; ring

/-- Evaluation against coherent vectors retains the full physical
spectator pairing and the two indicated spin products. -/
theorem newtonSpinBlock_coherent (s d : ℕ) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    ⟪F.expVec f, newtonSpinBlock F hV B s d (F.expVec g)⟫_ℂ =
      ⟪newtonSpinProduct l (newton_indicator_amp hV hf),
        B (newtonSpinProduct k (newton_indicator_amp hV hg))⟫_ℂ *
      ⟪trialAnnularProjection F hV s d (F.expVec f),
        trialAnnularProjection F hV s d (F.expVec g)⟫_ℂ := by
  rw [newtonSpinBlock_pair, L2.inner_def, ← newton_spectator_pair F hV s d hf hg,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [newtonSpinInput_expVec_ae F hV s d l hf,
    newtonSpinInput_expVec_ae F hV s d k hg,
    B.coeFn_compLpL (newtonSpinInput F hV s d k (F.expVec g))] with z hfz hgz hB
  change (B.compLpL 2 (spectatorMeasure V s d) (newtonSpinInput F hV s d k (F.expVec g))) z =
    B (newtonSpinInput F hV s d k (F.expVec g) z) at hB
  rw [hB, hfz, hgz, map_smul, inner_smul_left, inner_smul_right]
  ring

/-- Capping the incident joint energy also caps the unchanged
spectator. Only the l new legs enlarge the available interval. -/
theorem newtonSpinBlock_cap (S : Sectors H) {t R : ℝ} (ht : 0 < t) (hR : ∀ x ∈ V, ‖x‖ ≤ R)
    (s d : ℕ) {b : ℝ} {v : H.E} (hv : (S.jointEnergy t 1).P (Iic b) v = v) :
    (S.jointEnergy t 1).P (Iic (b+l*(1+t*R))) (newtonSpinBlock (S.fock h) hV B s d v) =
      newtonSpinBlock (S.fock h) hV B s d v := by
  apply ext_inner_left ℂ
  intro w
  have hp := newton_spin_cap_pair S h hV ht hR s d l k b B w v
  dsimp only at hp
  rw [hv] at hp
  rw [← ContinuousLinearMap.adjoint_inner_left,
    ((S.jointEnergy t 1).symm _ measurableSet_Iic).adjoint_eq, newtonSpinBlock_pair,
    newtonSpinBlock_pair]
  simp only [newtonSpinInput, smul_apply, map_smul,
    inner_smul_left, inner_smul_right, hp]

end QG.Scalar.Fields
