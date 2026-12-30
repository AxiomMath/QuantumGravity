import QG.Scalar.Fields.Energy.Contact.RelativeEntrySmallIncident
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountEntrance
import QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
import QG.Scalar.Integration.Propagation.RegisteredJointWeyl
import QG.Scalar.Laboratory.Communication.Controllers.JointInsertion

/-! The ordinary coherent entrance on every shifted joint graph. -/

noncomputable section
open Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition QG.Spectral Removal Fields
open QG.Scalar.Measurements.Laboratory (jointLabelWeight ordinary_linear_joint_insertion)
open private Shear.weighted_norm_continuous from QG.Boson.GraphEstimates
open private weightAmp_budget from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option maxHeartbeats 900000

/-- The vacuum-subtracted coherent entrance retains the factor `|b|` in
all shifted joint free-energy and occupation norms. The polynomial cost
is uniform for compact sets of Schwartz labels and all real strengths. -/
theorem tiny_ordinary_joint_difference {H : Hilbert} (c : Constants)
    (S : Sectors H) (m : ℕ) {K : Set Label} (hK : IsCompact K) :
    ∃ C > (0 : ℝ), ∀ a ∈ K, ∀ b : ℝ,
      (S.jointEnergy c.hbar 1).graphBound m
        (S.displacement (b • amplitude c.hbar a) S.vac - S.vac)
        (C * |b| * (1+|b|)^(2*m)) := by
  let E := S.jointEnergy c.hbar 1
  have hE := S.joint_nonnegative c.quantum zero_le_one
  obtain ⟨A, hA, hLinear⟩ := ordinary_linear_joint_insertion S c.quantum m
  obtain ⟨B, hB, hMove⟩ := QG.Scalar.Integration.RegisteredQuiet.jointWeyl_power S c.quantum m
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn
    (Shear.weighted_norm_continuous c (m+1)).continuousOn
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn
    (Shear.weighted_norm_continuous c (m+2)).continuousOn
  let M := max 1 M₂
  let D := A * max 1 M₁
  have hM : 1 ≤ M := le_max_left _ _
  have hD : 0 < D := mul_pos hA (zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨(B*M^2)^m * D, by positivity, ?_⟩
  intro a ha b
  let f := amplitude c.hbar a
  have hf : Amplitude f := amplitude_valid c.quantum a
  have hw (j : ℕ) : Amplitude (weightAmp (labelWeight j) f) :=
    weighted_amplitude_valid j c.quantum a
  have hJoint : Amplitude (weightAmp (jointLabelWeight (m+1)) f) ∧
      normAmp (weightAmp (jointLabelWeight (m+1)) f) ≤
        normAmp (weightAmp (labelWeight (m+1)) f) := by
    simpa only [one_mul] using weightAmp_budget (w := jointLabelWeight (m+1)) (C := 1)
      hf (by unfold jointLabelWeight; fun_prop)
      (hw (m+1)) zero_le_one (fun k => by
        have hk : 0 ≤ jointLabelWeight (m+1) k := by unfold jointLabelWeight; positivity
        have hLabel : labelWeight (m+1) k = jointLabelWeight (m+1) k *
            (1+‖k‖^(-3/4 : ℝ)) := rfl
        rw [hLabel, one_mul, abs_of_nonneg hk, abs_of_nonneg (by positivity)]
        exact le_mul_of_one_le_right hk (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)))
  have h₁ : normAmp (weightAmp (labelWeight (m+1)) f) ≤ M₁ := by
    have h := hM₁ a ha
    change ‖normAmp (weightAmp (labelWeight (m+1)) f)‖ ≤ M₁ at h
    rwa [Real.norm_of_nonneg (show 0 ≤ normAmp (weightAmp (labelWeight (m+1)) f) from
      Real.sqrt_nonneg _)] at h
  have h₂ : normAmp (weightAmp (labelWeight (m+2)) f) ≤ M := by
    refine le_trans ?_ (le_max_right _ _)
    have h := hM₂ a ha
    change ‖normAmp (weightAmp (labelWeight (m+2)) f)‖ ≤ M₂ at h
    rwa [Real.norm_of_nonneg (show 0 ≤ normAmp (weightAmp (labelWeight (m+2)) f) from
      Real.sqrt_nonneg _)] at h
  obtain ⟨X, hX⟩ := stone_exists _ (ordinary_line S hf) (ordinary_continuous S hf)
  obtain ⟨y, hy, z, hz, hzN⟩ := hLinear hf hJoint.1 hX
    (relativeEntry_vacuum_joint_graph S c.hbar ((m+1 : ℕ) : ℝ))
  have hzD : ‖z‖ ≤ D := by
    rw [S.vac_norm, mul_one] at hzN
    exact hzN.trans (mul_le_mul_of_nonneg_left (hJoint.2.trans (h₁.trans (le_max_right _ _))) hA.le)
  have hOrbit (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      E.graphBound m (S.displacement ((b*s) • f) y)
        (((B*M^2)^m * D) * (1+|b|)^(2*m)) := by
    have hWeight : weightAmp (labelWeight (m+2)) ((b*s) • f) =
        (b*s) • weightAmp (labelWeight (m+2)) f := by
      funext k j
      simp only [weightAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
      ring
    have hMoveWeight : Amplitude (weightAmp (labelWeight (m+2)) ((b*s) • f)) := by
      rw [hWeight]
      exact amplitude_smul ((b*s : ℝ) : ℂ) (hw (m+2))
    obtain ⟨u, hu, huN⟩ := hMove (amplitude_smul ((b*s : ℝ) : ℂ) hf) hMoveWeight hz
    refine ⟨u, hu, huN.trans ?_⟩
    have hDate : |b*s| ≤ |b| := by
      rw [abs_mul, abs_of_nonneg hs.1]
      exact mul_le_of_le_one_right (abs_nonneg _) hs.2
    have hGrowth : 1 + normAmp (weightAmp (labelWeight (m+2)) ((b*s) • f)) ≤ M*(1+|b|) := by
      rw [hWeight, normAmp_real_smul _ (hw (m+2)), mul_add, mul_one, mul_comm M |b|]
      exact add_le_add hM (mul_le_mul hDate h₂ (Real.sqrt_nonneg _) (abs_nonneg _))
    calc
      _ ≤ (B*(M*(1+|b|))^2)^m*D := by
        have hNonneg : 0 ≤ 1 + normAmp (weightAmp (labelWeight (m+2)) ((b*s) • f)) :=
          add_nonneg zero_le_one (Real.sqrt_nonneg _)
        exact mul_le_mul (pow_le_pow_left₀ (mul_nonneg hB.le (sq_nonneg _))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hNonneg hGrowth 2) hB.le) m)
          hzD (norm_nonneg _) (by positivity)
      _ = ((B*M^2)^m * D) * (1+|b|)^(2*m) := by
        rw [mul_pow M, ← mul_assoc B, mul_pow (B*M^2), ← pow_mul]
        ring
  apply graphBound_of_displacementPowerCuts E hE (Nat.cast_nonneg m)
  intro n _
  let Q := displacementPowerCut E m n
  let V (s : ℝ) := Q (S.displacement ((b*s) • f) S.vac)
  let dV (s : ℝ) := Q (b • (Complex.I • S.displacement ((b*s) • f) y))
  have hDerivative (s : ℝ) : HasDerivAt V (dV s) s :=
    Cutoffs.fixedDerivative Q ((stoneAlong hX hy (b*s)).2.scomp s
      (by simpa only [mul_one, id_eq] using (hasDerivAt_id s).const_mul b))
  have hBound (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖dV s‖ ≤ ((B*M^2)^m * D) * |b| * (1+|b|)^(2*m) := by
    obtain ⟨u, hu, huN⟩ := hOrbit s hs
    dsimp only [dV]
    rw [map_real_smul Q Q.continuous, map_smul, norm_smul, norm_smul,
      Complex.norm_I, one_mul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left
      ((displacementPowerCut_norm_le E hE (Nat.cast_nonneg m) n hu).trans huN)
      (abs_nonneg _)).trans_eq (by ring)
  have hDiff := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := V) (f' := dV)
    (fun s _ => (hDerivative s).hasDerivWithinAt) (fun s hs => hBound s ⟨hs.1,hs.2.le⟩)
  simpa only [V, mul_one, mul_zero, zero_smul, S.displacement_zero, ← map_sub] using hDiff

end QG.Scalar.Dynamics.Einstein
