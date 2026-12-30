import QG.Scalar.Scattering.PairComparison.PairLossSupport
import QG.Scalar.Scattering.PairComparison.PairRemainder
import QG.Scalar.Scattering.Collision.Generators.CountAnalytic
import QG.Scalar.Scattering.Radial.FockSectorStrong
import QG.Scalar.Scattering.Collision.Occupation.Triple

/-! The uniform measured pair loss from two small-energy graph estimates. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical Recognition

variable {c : Constants} {x : Realized c} {q : Packets x} {A : CollisionData}

private theorem small_graph_scale_log {a D : ℝ} (ha : 0 < a) (hD : 0 < D) :
    (a * D) ^ 2 * (1 + |Real.log (a * D)|) ^ 6 ≤
      (D ^ 2 * (1 + |Real.log D|) ^ 6) * (a ^ 2 * (1 + |Real.log a|) ^ 6) := by
  have hlog : 1 + |Real.log (a * D)| ≤ (1 + |Real.log D|) * (1 + |Real.log a|) := by
    rw [Real.log_mul ha.ne' hD.ne']
    calc
      _ ≤ 1 + (|Real.log a| + |Real.log D|) := add_le_add_right (abs_add_le _ _) _
      _ ≤ _ := by nlinarith only [mul_nonneg (abs_nonneg (Real.log D)) (abs_nonneg (Real.log a))]
  calc
    _ ≤ (a * D) ^ 2 * ((1 + |Real.log D|) * (1 + |Real.log a|)) ^ 6 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlog _) (sq_nonneg _)
    _ = _ := by
      simp only [mul_pow]
      ac_rfl

private theorem pair_graph_preserves_energy (g : GeneratorLaw q A false) {D : ℝ}
    {u v : x.H.E} (hE : boundedEnergy x D u) (hG : Graph x.K.operator u v) :
    boundedEnergy x D v := by
  let P := x.F.energy.P (Iic D)
  let U := collisionUnitary x
  have hu : P u = u := hE
  have hzero : U 0 v = v := by
    change x.K.bounded (wave 0) v = v
    rw [waveZero, boundedOne]
  have he : (fun t : ℝ => P (U t u)) = fun t : ℝ => U t u := by
    funext t
    have hc : P (U t u) = U t (P u) := (collision_energy g t (Iic D) measurableSet_Iic u).symm
    simpa only [hu] using hc
  have hv := collisionUnitary_deriv hG 0
  change HasDerivAt (fun t : ℝ => U t u) (Complex.I • U 0 v) 0 at hv
  rw [hzero] at hv
  have hP := (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hv
  change HasDerivAt (fun t : ℝ => P (U t u)) (P (Complex.I • v)) 0 at hP
  rw [he] at hP
  have h := hP.unique hv
  rw [map_smul] at h
  change P v = v
  simpa only [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] using
    congrArg (fun w : x.H.E => (-Complex.I) • w) h

private theorem trial_remainder_tensor_match (g : GeneratorLaw q A false)
    {D a : ℝ} {u : Sector 2} (ha : 0 < a) (hu : scalarBall c D u)
    {v : x.H.E} (hv : Graph x.K.operator (q.trial a u) v) :
    ∀ᵐ k ∂volume, ∀ i : Spins 3, (∀ j, i j ≠ sc) →
      x.F.wave 3 (collision x 1 (q.trial a u)) k i =
        x.F.wave 3 (collision x 1 (q.trial a u) - q.trial a u - Complex.I • v) k i := by
  let U := q.trial a u
  let Y := collision x 1 U
  let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  have hsmul : x.F.wave 3 (Complex.I • v) =ᵐ[volume] Complex.I • x.F.wave 3 v :=
    S.wave_smul 3 Complex.I v
  have h0 : x.F.wave 3 U =ᵐ[volume] 0 :=
    (scalarBall_trial_support q ha hu).2.2.2.2 3 (by decide)
  have h1 := trial_pairLift_wave_three_tensor_zero g ha hu hv
  filter_upwards [fock_wave_sub x.F 3 (Y - U) (Complex.I • v),
    fock_wave_sub x.F 3 Y U, hsmul, h0, h1] with k hrem hdiff hmul hU hV i hi
  change x.F.wave 3 Y k i = x.F.wave 3 (Y - U - Complex.I • v) k i
  simp only [hrem, Pi.sub_apply, hdiff, hmul, hU, Pi.smul_apply, Pi.zero_apply,
    hV i hi, smul_zero, sub_zero]

/-- The strong second-order remainder controls the uniform stationary
three-tensor mass on the full two-scalar energy ball. -/
theorem uniformPairLoss_of_small_graph_bound (g : GeneratorLaw q A false)
    (hsmall : ∃ d > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ D ∈ Ioc 0 d, ∀ N u v,
      boundedEnergy x D u → finiteCount x N u → Graph x.K.operator u v →
      ‖v‖ ≤ C * ((N : ℝ) + 1) * (D ^ 2 * (1 + |Real.log D|) ^ 6) * ‖u‖) :
    UniformPairLoss q := by
  obtain ⟨d, hd, C, hC, hG⟩ := hsmall
  refine ⟨24, fun D₀ _ => ?_⟩
  let D := max D₀ 1
  have hD : 0 < D := one_pos.trans_le (le_max_right _ _)
  let B := D ^ 2 * (1 + |Real.log D|) ^ 6
  have hB : 0 < B := by unfold B; positivity
  let K := 4 * (C + 1) * B
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K ^ 4, pow_pos hK _, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (div_pos hd hD)] with a ha u hu
  have ha₀ : 0 < a := ha.1
  have haD : a * D ∈ Ioc 0 d := ⟨mul_pos ha₀ hD, (le_div_iff₀ hD).mp ha.2⟩
  have huD : scalarBall c D u :=
    ⟨hu.1, hu.2.mono fun _ hk i hi => ⟨(hk i hi).1, (hk i hi).2.trans (le_max_left _ _)⟩⟩
  let S := a ^ 2 * (1 + |Real.log a|) ^ 6
  have hS : 0 ≤ S := by unfold S; positivity
  have hestimate (N : ℕ) (hN : N ≤ 3) {v w : x.H.E}
      (hvE : boundedEnergy x (a * D) v) (hvN : finiteCount x N v)
      (hw : Graph x.K.operator v w) : ‖w‖ ≤ (K * S) * ‖v‖ := by
    have hn : (N : ℝ) ≤ 3 := by exact_mod_cast hN
    have hC' : C * ((N : ℝ) + 1) ≤ 4 * (C + 1) :=
      (mul_le_mul_of_nonneg_left (show (N : ℝ) + 1 ≤ 4 by linarith) hC).trans
        (by linarith)
    calc
      _ ≤ C * ((N : ℝ) + 1) * ((a * D) ^ 2 * (1 + |Real.log (a * D)|) ^ 6) * ‖v‖ :=
        hG _ haD N v w hvE hvN hw
      _ ≤ (4 * (C + 1)) * (B * S) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul hC' (small_graph_scale_log ha₀ hD)
          (by positivity) (by positivity)) (norm_nonneg _)
      _ = _ := by simp only [K, mul_assoc]
  let U := q.trial a u
  obtain ⟨huE, huN, hnorm, _, _⟩ := scalarBall_trial_support q ha₀ huD
  have huDom : U ∈ x.K.operator.domain := g.1 ⟨2, a * D, huE, huN⟩
  let v := x.K.operator ⟨U, huDom⟩
  have hv : Graph x.K.operator U v := ⟨huDom, rfl⟩
  have hvE := pair_graph_preserves_energy g huE hv
  have hvN : finiteCount x 3 v := signed_graph_finiteCount_succ g huE huN hv
  have hvDom : v ∈ x.K.operator.domain := g.1 ⟨3, a * D, hvE, hvN⟩
  let w := x.K.operator ⟨v, hvDom⟩
  have hw : Graph x.K.operator v w := ⟨hvDom, rfl⟩
  have hvnorm : ‖v‖ ≤ (K * S) * ‖q.inject 2 u‖ := by
    simpa only [U, hnorm] using hestimate 2 (by decide) huE huN hv
  have hwnorm : ‖w‖ ≤ (K * S) ^ 2 * ‖q.inject 2 u‖ := by
    calc
      _ ≤ (K * S) * ‖v‖ := hestimate 3 le_rfl hvE hvN hw
      _ ≤ (K * S) * ((K * S) * ‖q.inject 2 u‖) :=
        mul_le_mul_of_nonneg_left hvnorm (mul_nonneg hK.le hS)
      _ = _ := by simp only [pow_two, mul_assoc]
  let R := collision x 1 U - U - Complex.I • v
  have hR : ‖R‖ ≤ ‖w‖ := collision_strong_remainder_le hv hw
  have hmass : tripleMass q a u ≤ ‖R‖ ^ 2 :=
    tripleMass_le_remainder q a u R (trial_remainder_tensor_match g ha₀ huD hv)
  rw [show (24 : ℝ) = ((24 : ℕ) : ℝ) from rfl, Real.rpow_natCast]
  calc
    _ ≤ ‖R‖ ^ 2 := hmass
    _ ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hR 2
    _ ≤ ((K * S) ^ 2 * ‖q.inject 2 u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hwnorm 2
    _ = _ := by simp only [S, mul_pow, ← pow_mul, Nat.reduceMul, mul_assoc]

end QG.Scalar.Scattering
