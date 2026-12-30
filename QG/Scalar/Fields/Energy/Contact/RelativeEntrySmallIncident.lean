import QG.Scalar.Fields.Energy.Contact.RelativeEntrySmallStrength
import QG.Scalar.Fields.Operators.OrdinaryEnergyGraph
import QG.Scalar.Fields.Returns.Closing.RareReturnWickLinear
import QG.Scalar.Fields.Probes.Moments.ResponseSquareVacuumTwist

/-! Vacuum-subtracted graph control of the incident ordinary coherent line. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral Removal
open private Shear.weighted_norm_continuous from QG.Boson.GraphEstimates
open private response_vacuum_shifted_graph from QG.Scalar.Fields.Probes.Moments.ResponseSquareVacuumTwist

/-- The vacuum-subtracted ordinary line retains its linear factor on
    every fixed shifted-energy graph, uniformly for bounded strengths and
    compact sets of Schwartz labels. -/
theorem relativeEntry_ordinary_graph_near_vacuum {H : Hilbert} (c : Constants)
    (S : Sectors H) (m : ℕ) {K : Set Label} (hK : IsCompact K)
    (M : ℝ) :
    ∃ D > (0 : ℝ), ∀ a ∈ K, ∀ b : ℝ, |b| ≤ M →
      (S.fock c.hbar).energy.graphBound m
        (S.displacement (b • amplitude c.hbar a) S.vac - S.vac) (D * |b|) := by
  let E := (S.fock c.hbar).energy
  let G := graphInverse E
  have hE := (S.energyScale c.quantum).nonnegative
  obtain ⟨C, hC, hLinear⟩ := ordinary_linear_energy_graph S c.quantum m
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (Shear.weighted_norm_continuous c (m+1)).continuousOn
  let κ := C * max 1 B
  have hκ : 0 < κ := mul_pos hC (zero_lt_one.trans_le (le_max_left ..))
  refine ⟨κ * Real.exp (κ*M), by positivity, ?_⟩
  intro a ha b hb
  let f := amplitude c.hbar a
  have hf : Amplitude f := amplitude_valid c.quantum a
  have hw := weighted_amplitude_valid (m+1) c.quantum a
  have hbound := hB a ha
  change ‖normAmp (weightAmp (labelWeight (m+1)) f)‖ ≤ B at hbound
  have hNormNonneg : 0 ≤ normAmp (weightAmp (labelWeight (m+1)) f) :=
    Real.sqrt_nonneg _
  rw [Real.norm_of_nonneg hNormNonneg] at hbound
  have hCosts : C * normAmp (weightAmp (labelWeight (m+1)) f) ≤ κ :=
    mul_le_mul_of_nonneg_left (hbound.trans (le_max_right 1 B)) hC.le
  obtain ⟨X, hX⟩ := stone_exists _ (ordinary_line S hf) (ordinary_continuous S hf)
  obtain ⟨T, U, Q, hCostT, hU, hQ, hT, hTU, hComm⟩ := hLinear hf hw hX
  have hVac (j : ℕ) : graphInverse (S.fock c.hbar).energy j S.vac = S.vac :=
    ((graphInverse_iff hE j _ _).mp (response_vacuum_shifted_graph (c := c) S j)).symm
  let y := T S.vac
  have hy : Graph X.operator S.vac y := by simpa only [hVac] using hT S.vac
  have hyG : y = G m (U S.vac) := by simpa only [hVac] using hTU S.vac
  have hUG : ‖U S.vac‖ ≤ κ := by
    simpa only [S.vac_norm, mul_one] using U.le_of_opNorm_le (hU.trans hCosts) S.vac
  have hOrbit (t : ℝ) :
      E.graphBound m (S.displacement (t • f) y) (Real.exp (κ * |t|) * κ) := by
    by_cases hm : m = 0
    · subst m
      rw [Nat.cast_zero]
      refine ⟨_, (powerZero E _ _).mpr rfl, ?_⟩
      rw [LinearIsometryEquiv.norm_map]
      have hT' : ‖y‖ ≤ κ := by
        simpa only [S.vac_norm, mul_one] using T.le_of_opNorm_le (hCostT.trans hCosts) S.vac
      exact hT'.trans (le_mul_of_one_le_left hκ.le (Real.one_le_exp (by positivity)))
    · obtain ⟨z, hz, hn⟩ := propagate_inverse hE hX (ordinary_line S hf) m
        (Nat.pos_of_ne_zero hm) T Q hT hComm t (U S.vac)
      rw [← hyG] at hz
      exact ⟨z, (graphInverse_iff hE m _ _).mpr hz, hn.trans
        (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hQ.trans hCosts)
          (abs_nonneg _))) hUG (norm_nonneg _) (Real.exp_nonneg _))⟩
  apply graphBound_of_displacementPowerCuts E hE (Nat.cast_nonneg m)
  intro n _
  let D := displacementPowerCut E m n
  let F (s : ℝ) := D (S.displacement ((b*s) • f) S.vac)
  let dF (s : ℝ) := D (b • (Complex.I • S.displacement ((b*s) • f) y))
  have hDer (s : ℝ) : HasDerivAt F (dF s) s :=
    Cutoffs.fixedDerivative D ((stoneAlong hX hy (b*s)).2.scomp s
      (by simpa only [mul_one, id_eq] using (hasDerivAt_id s).const_mul b))
  have hNorm (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖dF s‖ ≤ (κ*Real.exp (κ*M))*|b| := by
    obtain ⟨z,hz,hzN⟩ := hOrbit (b*s)
    have ht : |b*s| ≤ M := by
      rw [abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_right (abs_nonneg _) hs.2).trans hb
    dsimp only [dF]
    rw [map_real_smul D D.continuous, map_smul, norm_smul, norm_smul,
      Complex.norm_I, one_mul, Real.norm_eq_abs]
    have hCut := displacementPowerCut_norm_le E hE (Nat.cast_nonneg m) n hz
    calc
      _ ≤ |b| * (Real.exp (κ*|b*s|)*κ) := mul_le_mul_of_nonneg_left (hCut.trans hzN) (abs_nonneg _)
      _ ≤ |b| * (Real.exp (κ*M)*κ) := by gcongr
      _ = _ := by ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := F) (f' := dF)
    (fun s _ => (hDer s).hasDerivWithinAt) (fun s hs => hNorm s ⟨hs.1,hs.2.le⟩)
  simpa only [F, mul_one, mul_zero, zero_smul, S.displacement_zero, ← map_sub] using h

end QG.Scalar.Fields
