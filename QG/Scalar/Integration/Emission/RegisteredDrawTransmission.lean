import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalSelectedEntrance

/-! The scalar crossing budget with a floor independent of the realized field. -/

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.PartnerPorts
open scoped Topology

namespace QG.Scalar.Integration.RegisteredEmission

open QG.Scalar.Microscopic
open QG.Scalar.Barriers
open private usedWord_transmission_deficit usedWord_scalarDegree usedWord_argument_window
  scalarDegree from QG.Scalar.BlackHoles.Microscopic.Partners.PhysicalPartnerTransmissionRapid

set_option autoImplicit false

private theorem eventually_scalarTransmission {C a : ℝ} (hC : 1 < C) (ha : 0 < a) :
    ∀ᶠ j : ℕ in atTop, ∀ (F : Barrier) (l : ℕ),
      (l ≤ 1 ∨ l ∈ Finset.Icc (2 * ⌈r j ^ (9/8 : ℝ)⌉₊) (4 * ⌈r j ^ (9/8 : ℝ)⌉₊)) →
      ∀ z ∈ Ioc (r j ^ (13/10 : ℝ) / C) ((10/9 : ℝ) * C * r j ^ (13/10 : ℝ)),
        1 - Γ F .scalar l z ≤ r j ^ (-a) := by
  obtain ⟨n, hn⟩ := exists_nat_gt a
  obtain ⟨M, hM, hMbound⟩ := physicalPartnerJost_uniform
  obtain ⟨_, _, R, hR, hTrial⟩ := physicalPartnerTrialWave_spec n
  let K := M * R
  have hK : 0 < K := mul_pos hM hR
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hrpow := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 10)).comp hr).eventually_ge_atTop C
  filter_upwards [hMbound C hC, hTrial C hC, hrpow, hr.eventually_ge_atTop (max 1 K)]
    with j hwave htrial hpow hlarge F l hl z hz
  have hr1 : 1 ≤ r j := (le_max_left _ _).trans hlarge
  have hrpos := zero_lt_one.trans_le hr1
  have hlow : r j ≤ z := by
    apply le_trans _ hz.1.le
    rw [le_div_iff₀ (zero_lt_one.trans hC),
      show (13 / 10 : ℝ) = 1 + 3 / 10 by norm_num, Real.rpow_add hrpos, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left hpow hrpos.le
  have hzpos := hrpos.trans_le hlow
  have hl' : l ≤ 4 * ⌈r j ^ (9/8 : ℝ)⌉₊ := by
    rcases hl with hl | hl
    · have hp : 0 < ⌈r j ^ (9 / 8 : ℝ)⌉₊ :=
        Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hrpos _)
      omega
    · exact (Finset.mem_Icc.mp hl).2
  let i : ModeIndex := ⟨.scalar, l, 0, fun h => False.elim (h rfl)⟩
  have hA : 1 ≤ ‖F.A .scalar l z‖ := one_le_A F i.high hzpos
  have H := (htrial l hl' z hz).2
  have hf : validMode .scalar l := fun h => False.elim (h rfl)
  obtain ⟨f, _, hfB⟩ := F.solutions .scalar l hf z H.frequency_pos
  have hB : ‖F.B .scalar l z‖ ≤ (r j) ^ (-(n : ℝ)) := calc
    _ ≤ M * (∫ u, ‖physicalPartnerTrialResidual l z n u‖) / z := by
      rw [hfB]
      exact scalarJost_reflection_le_of_residual H.frequency_pos f (hwave l hl' z hz f)
        (H.wave_smooth.differentiable (by simp)) H.residual_equation H.residual_integrable
        H.inWave H.outWave H.amplitude_lower
    _ ≤ M * (R / z ^ n) / z :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left H.residual_norm hM.le) H.frequency_pos.le
    _ = K / z ^ (n + 1) := by rw [← mul_div_assoc, div_div, pow_succ]
    _ ≤ K / (r j) ^ (n + 1) :=
      div_le_div_of_nonneg_left hK.le (pow_pos hrpos _) (pow_le_pow_left₀ hrpos.le hlow _)
    _ ≤ r j / (r j) ^ (n + 1) :=
      div_le_div_of_nonneg_right ((le_max_right _ _).trans hlarge) (pow_nonneg hrpos.le _)
    _ = _ := by rw [Real.rpow_neg hrpos.le, Real.rpow_natCast, pow_succ]; field_simp
  have hρ : ‖reflectOut F i z‖ ≤ (r j) ^ (-a) := calc
    _ ≤ ‖F.B .scalar l z‖ := by
      change ‖F.B .scalar l z * (F.A .scalar l z)⁻¹‖ ≤ _
      rw [norm_mul, norm_inv]
      exact mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ hA)
    _ ≤ _ := hB.trans (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith))
  have hρ1 : ‖reflectOut F i z‖ ≤ 1 :=
    hρ.trans (Real.rpow_le_one_of_one_le_of_nonpos hr1 (by linarith))
  have hb := reflect_balance F i hzpos
  change ‖reflectOut F i z‖ ^ 2 + Γ F .scalar l z = 1 at hb
  rw [← hb, add_sub_cancel_right]
  exact (show ‖reflectOut F i z‖ ^ 2 ≤ ‖reflectOut F i z‖ by
    simpa only [pow_two] using mul_le_of_le_one_right (norm_nonneg (reflectOut F i z)) hρ1).trans hρ

private theorem eventually_physicalPartnerTransmission
    {C : ℝ} (hC : 1 < C) (B : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ j : ℕ in atTop, ∀ {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier},
      ∀ (s : ScalarModel.BH.IdleLaw.Setting), s.1 = j →
      ∀ {d : Mesh s} {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
        (P : PartnerPorts.Data x H F d D), P.C ≤ C → P.pairs ≤ B →
          ∀ m, crosses s m → 1 - P.transmission m ≤ r j ^ (-a) := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [eventually_scalarTransmission hC (a := a + 1) (by linarith),
    hr.eventually_ge_atTop (7 + 2 * (B : ℝ))] with j hj hsize
  intro c x H F s hsj d μ D P hPC hPB m hm
  have hrj : 0 < r j := by unfold r; positivity
  have hε : 0 ≤ r j ^ (-(a + 1)) := Real.rpow_nonneg hrj.le _
  have hcount : 7 + 2 * (P.pairs : ℝ) ≤ r j := by
    have hb : (P.pairs : ℝ) ≤ (B : ℝ) := by exact_mod_cast hPB
    linarith
  obtain ⟨ν, hν, hmin⟩ := (P.minimum m).1
  have hword := usedWord_transmission_deficit P hν hε (m := m) (fun i hi => by
    obtain ⟨ht, hl⟩ := usedWord_scalarDegree P hν i hi
    have hz := usedWord_argument_window P hPC hm hν hi
    rw [hsj] at hz
    have hzpos := (div_pos (Real.rpow_pos_of_pos hrj _) (zero_lt_one.trans hC)).trans hz.1
    have hbounds := QG.Scalar.Barriers.transmission_bounds F i.1.high hzpos
    rw [ht] at hbounds ⊢
    unfold Jp at hl
    rw [hsj] at hl
    exact ⟨⟨hbounds.1.le, hbounds.2⟩, hj F i.1.degree hl _ hz⟩)
  rw [← hmin]
  calc
    1 - allTrigger F m ν s ≤ (7 + 2 * (P.pairs : ℝ)) * r j ^ (-(a + 1)) := hword
    _ ≤ r j * r j ^ (-(a + 1)) := mul_le_mul_of_nonneg_right hcount hε
    _ = r j ^ (1 : ℝ) * r j ^ (-(a + 1)) := by rw [Real.rpow_one]
    _ = r j ^ (-a) := by
      rw [← Real.rpow_add hrj]
      congr 1
      ring

/-- The original comparison deficit at crossing is rapid uniformly over the scalar barrier. -/
theorem eventually_crossingContactBudget {C : ℝ} (hC : 1 < C) (B : ℕ)
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ j : ℕ in atTop, ∀ {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier},
      ∀ (s : ScalarModel.BH.IdleLaw.Setting), s.1 = j →
      ∀ {d : Mesh s} {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
        (P : PartnerPorts.Data x H F d D), P.C ≤ C → P.pairs ≤ B →
          ∀ m, PartnerPorts.crosses s m → 5 * Real.sqrt (1 - P.transmission m) ≤ r j ^ (-a) := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [eventually_physicalPartnerTransmission hC B (show 0 < 2 * (a + 1) by linarith),
    hr.eventually_ge_atTop 5] with j hj hlarge c x H F s hsj d μ D P hPC hPB m hm
  have hrpos : 0 < r j := (by norm_num : (0 : ℝ) < 5).trans_le hlarge
  have hsqrt : Real.sqrt (r j ^ (-(2 * (a + 1)))) = r j ^ (-(a + 1)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hrpos.le]
    congr 1
    ring
  calc
    _ ≤ 5 * Real.sqrt (r j ^ (-(2 * (a + 1)))) := mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (hj s hsj P hPC hPB m hm)) (by norm_num)
    _ ≤ r j * r j ^ (-(a + 1)) := by
      rw [hsqrt]
      exact mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hrpos.le _)
    _ = r j ^ (1 : ℝ) * r j ^ (-(a + 1)) := by rw [Real.rpow_one]
    _ = r j ^ (-a) := by
      rw [← Real.rpow_add hrpos]
      congr 1
      ring

end QG.Scalar.Integration.RegisteredEmission
