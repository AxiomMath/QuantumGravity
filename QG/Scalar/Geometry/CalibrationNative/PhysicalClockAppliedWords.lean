import QG.Scalar.Geometry.CalibrationNative.PhysicalLiveWindowWords
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockPlateaux

/-! The corrected applied word test on both the active and the live dyads. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Geometry.PhysicalNumberWindow

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral QG.Canonical QG.Canonical.BH
  PhysicalEnergyWindow PhysicalClockPlateaux NativeCoherentPlane
open private lossSymbol loss_apply norm_loss_le from QG.Scalar.Geometry.CalibrationNative.PhysicalNumberWindow
open private normAmp_smul_real normAmp_dilate from QG.Scalar.Geometry.CalibrationNative.NativeStageLeakage

/-- The physical applied-window predicate uses one number taper at the
quadratic occupation scale. -/
def physicalAppliedWindow {c : Constants} {x : Realized c} {f : Factors x} {J : ℝ}
    (d : Canonical.BH.HighClock x f J) (R : ℝ) (y : Amp) (j p m : ℕ) (ε : ℝ) : Prop :=
  let h := d.data.windows
  let E := h.energy.window (h.activeEnergy j) j 1
  let N := physicalWindow x h.counts j
  ∃ A : Op x.H, (h.fit j).operator = everywhere A ∧
    ∀ a : List (Op x.H), a.length ≤ m → (∀ U ∈ a, U ∈ [A, h.correction j, h.Z j, E, N]) →
      ∀ v, residualBall x R p v →
        let w := a.prod (x.F.D (R • dilate (length c R) (toAmp units y)) v)
        (d.s.χ j (R * e₀ y) ≠ 0 → ‖E w - w‖ ≤ ε) ∧
        (active R j → ‖N w - w‖ ≤ ε)

theorem relevant_dyad_le {s : Schedule} {R yE b L : ℝ} {j : ℕ}
    (hR : 0 < R) (hb : 0 < b) (hLower : b ≤ yE) (hL₁ : 4 ≤ L) (hL₂ : 2 / b ≤ L)
    (hj : active R j ∨ s.χ j (R * yE) ≠ 0) : R / L ≤ r j := by
  have hL : 0 < L := (by norm_num : (0 : ℝ) < 4).trans_le hL₁
  rcases hj with hj | hj
  · exact (div_le_div_of_nonneg_left hR.le (by norm_num) hL₁).trans hj.1
  · have hs := ((s.support j).2.1 (subset_tsupport _ hj)).2
    have h₁ : 2 ≤ L * b := (div_le_iff₀ hb).mp hL₂
    have h₂ := mul_le_mul_of_nonneg_left hLower hR.le
    apply (div_le_iff₀ hL).2
    nlinarith only [mul_le_mul_of_nonneg_right h₁ hR.le,
      mul_le_mul_of_nonneg_left (h₂.trans hs) hL.le]

theorem relevant_stage_eventually {L : ℝ} (hL : 0 < L) {P : ℕ → Prop}
    (hP : ∀ᶠ j in atTop, P j) :
    ∀ᶠ R : ℝ in atTop, ∀ j, R/L ≤ r j → P j := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 hP
  filter_upwards [eventually_gt_atTop (r k * L)] with R hR j hj
  have hr := (lt_div_iff₀ hL).2 hR
  have hMon : Monotone r := pow_right_mono₀ (by norm_num)
  exact hk j (le_of_not_gt fun h => (hr.trans_le hj).not_ge (hMon h.le))

/-- A family with subpower stage bounds admits one wider clock with
unit energy and number margins on every tested dyad. The graph prices
are required on the original fit, correction and fraction operators.
The energy and number taper are both eliminated from those prices. -/
theorem widenClock_physicalAppliedWindow_eventually {c : Constants} {x : Realized c}
    {f : Factors x} {J : ℝ} (d : Canonical.BH.HighClock x f J) (centres : ℝ → Set Amp)
    (A : ℕ → Op x.H) (hA : ∀ j ≥ d.s.floor, (d.data.windows.fit j).operator = everywhere (A j))
    {b : ℝ} (hb : 0 < b) (M K : ℕ → ℝ)
    (hM : ∀ j, 0 ≤ M j)
    (hSM : subpower atTop r (fun j => M j + 1) 0)
    (hSK : subpower atTop r (fun j => K j + 1) 0)
    {m ℓ p n : ℕ} {C γ : ℝ} (hC : 1 ≤ C) (hγ : 0 ≤ γ)
    (hGap : (m : ℝ)*γ + n < (p : ℝ))
    (hCentre : ∀ᶠ R : ℝ in atTop, ∀ y ∈ centres R,
      Amplitude y ∧ Amplitude (toAmp units y) ∧
      b ≤ e₀ y ∧ ∀ j ≥ d.s.floor, (active R j ∨ d.s.χ j (R * e₀ y) ≠ 0) →
        R / r j * e₀ y ≤ M j ∧ (R / r j)^2 * normAmp (toAmp units y)^2 ≤ K j)
    (hLetters : ∀ᶠ R : ℝ in atTop, ∀ y ∈ centres R, ∀ j ≥ d.s.floor,
      (active R j ∨ d.s.χ j (R * e₀ y) ≠ 0) →
      let g := R • dilate (length c R) (toAmp units y)
      let h := d.data.windows
      ∀ U ∈ [A j, h.correction j, h.Z j], ‖U‖ ≤ C * R^γ ∧
        ∀ k ∈ Set.Icc p (p + m*ℓ), ∀ w D, x.F.number.graphBound (k + ℓ : ℕ) w D →
          x.F.number.graphBound k ((x.F.D g).symm (U (x.F.D g w))) ((C * R^γ) * D)) :
    let d' := widenClock d (fun j => M j + 1) (fun j => K j + 1) hSM hSK
    ∀ᶠ R : ℝ in atTop, ∀ y ∈ centres R, ∀ j ≥ d.s.floor,
      physicalAppliedWindow d' R y j (p + m*ℓ) m ((R^n)⁻¹) := by
  classical
  intro d'
  let L := max 4 (2 / b)
  have hL₁ : 4 ≤ L := le_max_left _ _
  have hL₂ : 2 / b ≤ L := le_max_right _ _
  have hL₀ : 0 < L := (by norm_num : (0 : ℝ) < 4).trans_le hL₁
  have hStageCount : ∀ᶠ j in atTop, d'.data.windows.counts.edge j ≤ r j := by
    filter_upwards [d'.data.windows.counts.slow (1/2) (by norm_num)] with j hj
    rw [abs_of_pos (d'.data.windows.counts.smooth j).1, zero_add] at hj
    have hr₁ : 1 ≤ r j := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    exact hj.trans ((Real.rpow_le_rpow_of_exponent_le hr₁
      (show (1/2 : ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _))
  have hTail := relevant_stage_eventually hL₀
    ((activeWeight_tilt_of_subpower d.s M hM hSM).and hStageCount)
  have hRate := dyad_window_price_eventually (C := ((m : ℝ) + 1) * C^m)
    (d := (m : ℝ)*γ) (n := (n : ℝ)) (by positivity) hL₀ p hGap
  filter_upwards [hCentre, hLetters, hTail, hRate, eventually_ge_atTop (1 : ℝ)] with R hCen hL hT hP hR₁
  intro y hy j hj
  refine ⟨A j,hA j hj,?_⟩
  intro a ha hMem v hv
  let g := R • dilate (length c R) (toAmp units y)
  let h := d'.data.windows
  let E := h.energy.window (h.activeEnergy j) j 1
  let N := physicalWindow x h.counts j
  change (d.s.χ j (R * e₀ y) ≠ 0 → ‖E (a.prod (x.F.D g v)) - a.prod (x.F.D g v)‖ ≤ _) ∧
    (active R j → ‖N (a.prod (x.F.D g v)) - a.prod (x.F.D g v)‖ ≤ _)
  suffices hs : (active R j ∨ d.s.χ j (R * e₀ y) ≠ 0) →
      ‖E (a.prod (x.F.D g v)) - a.prod (x.F.D g v)‖ ≤ (R^n)⁻¹ ∧
      ‖N (a.prod (x.F.D g v)) - a.prod (x.F.D g v)‖ ≤ (R^n)⁻¹ from
    ⟨fun hχ => (hs (Or.inr hχ)).1, fun ha => (hs (Or.inl ha)).2⟩
  intro hRelevant
  obtain ⟨hyE,hyA,hLower,hBounds⟩ := hCen y hy
  have hR : 0 < R := zero_lt_one.trans_le hR₁
  have hr : 0 < r j := by unfold r; positivity
  have hCompare := relevant_dyad_le hR hb hLower hL₁ hL₂ hRelevant
  obtain ⟨hTilt,hMargin⟩ := hT j hCompare
  obtain ⟨hUpper,hCount⟩ := hBounds j hj hRelevant
  have he : M j + 1 ≤ h.energy.edge j := (widenClock_edge d _ _ hSM hSK j).1
  have hCountEdge : K j + 1 ≤ h.counts.edge j := (widenClock_edge d _ _ hSM hSK j).2
  have hLen : 0 < length c R := mul_pos hR (Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum))
  have hg : Amplitude g := amplitude_smul (R : ℂ) (dilate_valid hLen hyA)
  have hMean : normAmp g ^ 2 ≤ (r j)^2 * (h.counts.edge j - 1) := by
    rw [normAmp_smul_real (dilate_valid hLen hyA) hR.le, normAmp_dilate hLen]
    calc
      _ = (r j)^2 * ((R / r j)^2 * normAmp (toAmp units y)^2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (hCount.trans (le_sub_iff_add_le.mpr hCountEdge)) (sq_nonneg _)
  let B := C * R^γ
  let ε := (1 + r j/128)^(-(p : ℝ)) + Real.exp (-(r j/128))
  let guard (U : Op x.H) := U = E ∨ U = N
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow hR₁ hγ)
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hOther (U : Op x.H) (hu : U ∈ a) (hOff : ¬guard U) : U ∈ [A j, h.correction j, h.Z j] := by
    have hs : U ∈ [A j, h.correction j, h.Z j] ++ [E,N] := hMem U hu
    exact (List.mem_append.mp hs).resolve_right (by simpa [guard] using hOff)
  have hNorm (U : Op x.H) (hu : U ∈ a) : ‖U‖ ≤ B := by
    by_cases hU : guard U
    · rcases hU with rfl | rfl
      · exact (Fields.plateauWindow_spec h.energy (h.activeEnergy j) j 1).2.2.1.trans hB
      · exact (Fields.plateauWindow_spec h.counts x.F.number j ((r j)^2)).2.2.1.trans hB
    · exact (hL y hy j hj hRelevant U (hOther U hu hU)).1
  have hLoss (Q : Op x.H) (hQ : guard Q) (u : x.H.E) : ‖Q u - u‖ ≤ ‖u‖ := by
    rw [norm_sub_rev]
    rcases hQ with rfl | rfl
    · change ‖u - h.energy.window (h.activeEnergy j) j 1 u‖ ≤ _
      rw [← loss_apply (h.activeEnergy j) h.energy j]
      exact ((h.activeEnergy j).bounded (lossSymbol h.energy j 1)).le_opNorm u |>.trans
        ((mul_le_mul_of_nonneg_right (norm_loss_le (h.activeEnergy j) h.energy j 1)
          (norm_nonneg _)).trans_eq (one_mul _))
    · change ‖u - h.counts.window x.F.number j ((r j)^2) u‖ ≤ _
      rw [← loss_apply x.F.number h.counts j]
      exact ((x.F.number.bounded (lossSymbol h.counts j ((r j)^2))).le_opNorm _).trans
        ((mul_le_mul_of_nonneg_right (norm_loss_le x.F.number h.counts j _) (norm_nonneg _)).trans_eq
          (one_mul _))
  have hWin (Q : Op x.H) (hQ : guard Q) (u : x.H.E) (D : ℝ)
      (hu : x.F.number.graphBound p u D) : ‖Q (x.F.D g u) - x.F.D g u‖ ≤ D * ε := by
    rw [mul_comm]
    rcases hQ with rfl | rfl
    · exact physical_energy_window_scaled_le_of_bound h j hR hyE hyA he hUpper
        (hTilt.trans (one_div_le_one_div_of_le
          (mul_pos (by norm_num) (zero_lt_one.trans_le (le_max_left _ _)))
          (mul_le_mul_of_nonneg_left (max_le (by linarith only [hM j]) (by linarith)) (by norm_num)))) hu
    · exact displaced_window_scaled_le x.F h.counts j hr (by norm_num : (0 : ℝ) < 1) hg hMean (by simpa only [one_pow, mul_one] using hMargin) hu
  have hBoth := displaced_product_guards_le x.F g guard ha hB hε hNorm hLoss hWin
    (fun U hu hU => (hL y hy j hj hRelevant U (hOther U hu hU)).2) hv.1
  have hBound : ((m : ℝ) + 1) * B^m * ε ≤ (R^n)⁻¹ := by
    rw [mul_comm, show B = C * R^γ from rfl, mul_pow, ← Real.rpow_mul_natCast hR.le, mul_comm γ]
    simpa only [mul_assoc, Real.rpow_neg hR.le, Real.rpow_natCast] using hP j hCompare
  exact ⟨(hBoth E (Or.inl rfl)).trans hBound, (hBoth N (Or.inr rfl)).trans hBound⟩

end QG.Scalar.Geometry.PhysicalNumberWindow
