import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockFirstKickTail
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftKick

/-! The small-strength vacuum excess at the original comoving energy cap. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral Fields

open private outgoing_bounded_energy_support outgoing_energy_le_total
  from QG.Scalar.Dynamics.Radiation.Counting.RareReturnOutgoingLowPrefix
open private reached_wait_tail_power
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitRegistration
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport

variable {c : Constants} {x : Realized c}

/-- The first kicked vacuum admits a soft physical column with the original
vacuum coefficient and an arbitrary inverse dilation error relative to
the unscaled strength. -/
theorem softVacuum_firstKick (A : Shear c) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (B : WhiteBasis) {f : Amp} (hf : Annular f) {η : ℝ} (hη : 0 < η) (m j : ℕ) :
    ∃ G : ℝ → ℝ, subpower atTop id G 0 ∧ (∀ L, 0 ≤ G L) ∧ ∀ᶠ L : ℝ in atTop,
      ∀ b : ℝ, |L*b| ≤ 1 →
        ∃ (α : ℂ) (u : x.H.E), RareReturnLegCap x (1*L^η/L) u ∧
          x.F.energy.graphBound m u (G L*(L*|b|)) ∧
          ‖A.W S B ((L*b) • dilate L f) S.vac - α • S.vac - u‖ ≤ G L/L^j*|b| := by
  obtain ⟨δ, M, hδ, hδM, hBand⟩ := hf.2.2
  have hNorm : 0 ≤ normAmp f := by unfold normAmp; positivity
  obtain ⟨p, hp⟩ := exists_nat_ge (((j : ℝ)+1)/η)
  let n := max m p
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast le_max_left m p
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hpn : (p : ℝ) ≤ n := by exact_mod_cast le_max_right m p
  have hOrder : (j : ℝ)+1 ≤ η*(n : ℝ) := by
    simpa only [mul_comm] using ((div_le_iff₀ hη).mp hp).trans (mul_le_mul_of_nonneg_right hpn hη.le)
  obtain ⟨G, hG, hG₀, hKick⟩ := rareReturn_closing_opening_joint_strength A S hδ
    (hδ.trans hδM).le hNorm n
  refine ⟨G, hG, hG₀, ?_⟩
  filter_upwards [hKick, eventually_ge_atTop (1 : ℝ)] with L hKick hL
  intro b hb
  have hL₀ := zero_lt_one.trans_le hL
  let E := x.F.energy
  let D := x.F.scaling L
  let r := A.W S B ((L*b) • dilate L f) S.vac
  let R := L^η
  have hR : 0 < R := Real.rpow_pos_of_pos hL₀ _
  obtain ⟨α, z, hz, hzN⟩ := hKick B hf.1 hBand le_rfl hb
  let v := r - α • S.vac
  have hD : D = S.scaling L := by
    change x.F.scaling L = _
    rw [hF]
    rfl
  have hVac : D.symm S.vac = S.vac :=
    hD ▸ (S.scaling L).symm_apply_eq.mpr (S.scaling_vac hL₀).symm
  have hJoint : Graph ((S.jointEnergy c.hbar 1).power n) (D.symm v) z := by
    simp only [v, map_sub, map_smul, hVac]
    simpa only [hD, r] using hz
  obtain ⟨y, hy, hyN⟩ := (rareReturn_reached_registration_joint_moments S hF hL₀
    hn le_rfl le_rfl hn (R := R) hJoint).1
  let u := E.P (Iic (R/L)) v
  have hu : boundedEnergy x (R/L) u := by
    change (E.P (Iic (R/L)) * E.P (Iic (R/L))) v = u
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hCap : RareReturnLegCap x (1*L^η/L) u := by
    intro k
    filter_upwards [outgoing_bounded_energy_support hu k] with a ha ⟨i, hi⟩
    by_contra hne
    have hle := (outgoing_energy_le_total a i).trans (ha hne)
    exact (not_lt_of_ge hle) (by simpa only [one_mul, R] using hi)
  have hScale : D (E.P (Iic R) (D.symm v)) = u := rareReturn_reached_comoving_cap S hF hL₀ R v
  have hE := (freeOrbit x.F c.quantum).positive
  obtain ⟨w, hw, hwN⟩ := powerMono hE hmn hy
  have hwS : Graph ((S.fock c.hbar).energy.power m) ((S.scaling L).symm v) w := by
    change Graph (x.F.energy.power m) (D.symm v) w at hw
    rwa [hD, hF] at hw
  obtain ⟨q, hq, hqN⟩ := sharpReturn_scaling_power c S hL₀ (Nat.cast_nonneg m) hwS
  rw [LinearIsometryEquiv.apply_symm_apply, ← hF] at hq
  have hProj : Graph (E.power m) u (E.P (Iic (R/L)) q) :=
    projectionGraph measurableSet_Iic (powerMeas m) hq
  have hqN' : ‖E.P (Iic (R/L)) q‖ ≤ G L*(L*|b|) := by
    rw [max_eq_left (inv_le_one_of_one_le₀ hL), Real.one_rpow, one_mul] at hqN
    exact (response_projection_contract E measurableSet_Iic q).trans
      (hqN.trans (hwN.trans (hyN.trans hzN)))
  have hSplit : E.P (Iic R) (D.symm v) + E.P (Ioi R) (D.symm v) = D.symm v := by
    simpa only [E, compl_Iic] using response_projection_complement (Iic R) measurableSet_Iic (D.symm v)
  have hDiff : v-u = D (E.P (Ioi R) (D.symm v)) := by
    have h := congrArg D hSplit
    rw [map_add, hScale, D.apply_symm_apply] at h
    calc
      _ = u + D (E.P (Ioi R) (D.symm v)) - u := congrArg (fun a => a-u) h.symm
      _ = _ := add_sub_cancel_left _ _
  obtain ⟨t, ht, htN⟩ := reached_wait_tail_power E hE (q := 0) hR.le hn
    (by simpa only [zero_add] using hy)
  rw [← (powerZero E _ _).mp ht] at htN
  have hRate : (1+R)^(-(n : ℝ))*L ≤ (L^j)⁻¹ := by
    calc
      _ ≤ R^(-(n : ℝ))*L := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hR (le_add_of_nonneg_left zero_le_one) (neg_nonpos.mpr hn)) hL₀.le
      _ = L^(η*(-(n : ℝ)))*L^(1 : ℝ) := by rw [Real.rpow_one, Real.rpow_mul hL₀.le]
      _ = L^(1-η*(n : ℝ)) := by rw [← Real.rpow_add hL₀]; congr 1; ring
      _ ≤ _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_neg hL₀.le]
        exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  refine ⟨α, u, hCap, ⟨_, hProj, hqN'⟩, ?_⟩
  change ‖v-u‖ ≤ G L/L^j*|b|
  rw [hDiff, D.norm_map]
  calc
    _ ≤ (1+R)^(-(n : ℝ))*‖y‖ := htN
    _ ≤ (1+R)^(-(n : ℝ))*(G L*(L*|b|)) :=
      mul_le_mul_of_nonneg_left (hyN.trans hzN) (by positivity)
    _ = G L*((1+R)^(-(n : ℝ))*L)*|b| := by ring
    _ ≤ G L*(L^j)⁻¹*|b| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRate (hG₀ L)) (abs_nonneg _)
    _ = _ := by rw [div_eq_mul_inv]

end QG.Scalar.Dynamics.Radiation
