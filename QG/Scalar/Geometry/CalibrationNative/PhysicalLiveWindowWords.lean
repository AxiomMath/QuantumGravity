import QG.Scalar.Geometry.CalibrationNative.PhysicalEnergyWindowScale
import QG.Scalar.Geometry.CalibrationNative.PhysicalNumberWindowWords

/-! Both applied window estimates on the live fitted dyad. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Geometry.PhysicalNumberWindow

open ScalarModel ScalarModel.BH Boson QG.Spectral QG.Canonical QG.Canonical.BH
  PhysicalEnergyWindow NativeCoherentPlane
open QG.Canonical.BH.FractionSymbol (nativeVector)
open private lossSymbol loss_apply norm_loss_le physical_amp_eq
  from QG.Scalar.Geometry.CalibrationNative.PhysicalNumberWindow
open private activeWeight_tilt_small from QG.Scalar.Geometry.CalibrationNative.PhysicalEnergyWindowScale

/-- On each live active dyad both original operator words have rapid
window loss, with the physical quadratic number scale. The displaced
number-graph hypothesis is needed on the fit, correction and fraction
letters. Either plateau letter can occur anywhere in the original word. -/
theorem physical_live_window_words_eventually {c : Constants} {x : Realized c}
    {f : Factors x} {J : ℝ} (d : Canonical.BH.HighClock x f J) (centres : ℝ → Set Amp)
    (A : ℕ → Op x.H) {m ℓ p n : ℕ} {C γ : ℝ} (hC : 1 ≤ C) (hγ : 0 ≤ γ)
    (hGap : (m : ℝ)*γ + n < (p : ℝ))
    (hEdge : ∀ᶠ j in atTop, 3 ≤ d.data.windows.energy.edge j)
    (hCentre : ∀ᶠ R : ℝ in atTop, ∀ j ≥ d.s.floor, active R j → ∀ y ∈ centres R,
      d.s.χ j (R * e₀ y) ≠ 0 → Amplitude y ∧ Amplitude (toAmp units y) ∧
      ∃ η > (0 : ℝ),
        rawMean x.F.number (nativeVector (x := x) j (native R j y)) ≤
          (r j)^2 * (d.data.windows.counts.edge j - η) ∧
        d.data.windows.counts.edge j ≤ r j * η^2)
    (hLetters : ∀ᶠ R : ℝ in atTop, ∀ j ≥ d.s.floor, active R j → ∀ y ∈ centres R,
      d.s.χ j (R * e₀ y) ≠ 0 →
      let g := R • dilate (length c R) (toAmp units y)
      let h := d.data.windows
      ∀ U ∈ [A j, h.correction j, h.Z j], ‖U‖ ≤ C * R^γ ∧
        ∀ k ∈ Set.Icc p (p + m*ℓ), ∀ w D, x.F.number.graphBound (k + ℓ : ℕ) w D →
          x.F.number.graphBound k ((x.F.D g).symm (U (x.F.D g w))) ((C * R^γ) * D)) :
    ∀ᶠ R : ℝ in atTop, ∀ j ≥ d.s.floor, active R j → ∀ y ∈ centres R,
      d.s.χ j (R * e₀ y) ≠ 0 →
      let g := R • dilate (length c R) (toAmp units y)
      let h := d.data.windows
      let E := h.energy.window (h.activeEnergy j) j 1
      let N := physicalWindow x h.counts j
      ∀ a : List (Op x.H), a.length ≤ m → (∀ U ∈ a, U ∈ [A j, h.correction j, h.Z j, E, N]) →
        ∀ v, residualBall x R (p + m*ℓ) v →
          let w := a.prod (x.F.D g v)
          ‖E w - w‖ ≤ (R^n)⁻¹ ∧ ‖N w - w‖ ≤ (R^n)⁻¹ := by
  classical
  have hTail := eventually_active_stage_of_eventually
    ((hEdge.and (activeWeight_tilt_small d.s)).mono (fun _ h _ _ => h))
  have hRate := active_window_price_eventually (C := ((m : ℝ) + 1) * C^m)
    (d := (m : ℝ)*γ) (n := (n : ℝ)) (by positivity) p hGap
  filter_upwards [hCentre, hLetters, hTail, hRate, eventually_ge_atTop (1 : ℝ)] with R hCen hL hT hP hR₁
  intro j hj hActive y hy hχ g h E N a ha hMem v hv w
  obtain ⟨hyE,hyA,η,hη,hMean,hMargin⟩ := hCen j hj hActive y hy hχ
  obtain ⟨he,hTilt⟩ := hT j hActive
  have hR : 0 < R := zero_lt_one.trans_le hR₁
  have hr : 0 < r j := by unfold r; positivity
  have hg : Amplitude g := amplitude_smul (R : ℂ)
    (dilate_valid (mul_pos hR (Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum))) hyA)
  change rawMean x.F.number (x.F.D (r j • dilate (length c (r j)) (native R j y)) x.F.o) ≤ _ at hMean
  rw [physical_amp_eq hR j y, coherent_mean_eq x.F hg] at hMean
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
    · exact (hL j hj hActive y hy hχ U (hOther U hu hU)).1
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
    · exact physical_energy_window_scaled_le h j hR hyE hyA he hTilt hχ hu
    · exact displaced_window_scaled_le x.F h.counts j hr hη hg hMean hMargin hu
  have hBoth := displaced_product_guards_le x.F g guard ha hB hε hNorm hLoss hWin
    (fun U hu hU => (hL j hj hActive y hy hχ U (hOther U hu hU)).2) hv.1
  have hBound : ((m : ℝ) + 1) * B^m * ε ≤ (R^n)⁻¹ := by
    rw [mul_comm, show B = C * R^γ from rfl, mul_pow, ← Real.rpow_mul_natCast hR.le, mul_comm γ]
    simpa only [mul_assoc, Real.rpow_neg hR.le, Real.rpow_natCast] using hP j hActive
  exact ⟨(hBoth E (Or.inl rfl)).trans hBound, (hBoth N (Or.inr rfl)).trans hBound⟩

end QG.Scalar.Geometry.PhysicalNumberWindow
