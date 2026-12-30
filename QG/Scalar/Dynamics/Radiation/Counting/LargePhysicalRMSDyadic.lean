import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalRMS

/-! Assemble the installed raw charge price on the retained low incident dyads. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields

/-- A common weighted label bound and reached first-order graph price
give the small-clock low-dyad premise for the actual signed exit. -/
theorem lowDyad_installed_raw_charge_eventually {c : Constants} {x : Realized c}
    (F : Factors x) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (w : Field x) (d : History) {L b G : ℕ → ℝ} {small : ℕ → Prop} (y : ℕ → Amp)
    (hL : Tendsto L atTop atTop) (hs : Tendsto (countScale L b) atTop atTop)
    (M : ℝ) {D : ℝ} (hD : 1 ≤ D) :
    let s := countScale L b
    let A (n : ℕ) := if s n ≤ (L n)^(1/4 : ℝ) then 1 else |G n|
    let g (n : ℕ) := toAmp c ((b n ^ 2)⁻¹ • y n)
    let p (i : Index) := fun k => at4 (quantum c k) i
    let U (n : ℕ) := (S.displacement (s n • g n)).trans (S.scaling (L n))
    let I := F.radial
    let J (n : ℕ) := ((U n).trans I).trans x.energyMap.symm
    let E := (S.fock c.hbar).energy
    let out (n : ℕ) (v : x.H.E) := exitRun w d (L n) (b n) (x.F.scaling (L n) v)
    (∀ᶠ n in atTop, small n → SmoothEnergy (y n) ∧ Amplitude (g n) ∧
      ∀ i, Amplitude (weightAmp (labelWeight 1) (weightAmp (p i) (g n))) ∧
        normAmp (weightAmp (labelWeight 1) (weightAmp (p i) (g n))) ≤ M) →
    (∀ᶠ n in atTop, small n → ∀ j : ℕ, (2 : ℝ)^j ≤ (L n)^(1/100 : ℝ) →
      ∀ v : x.H.E, (∀ᵐ e ∂x.F.energy.law v, (2 : ℝ)^j ≤ 1+e ∧
        1+e ≤ 2*(2 : ℝ)^j ∧ 1+e ≤ (L n)^(9/10 : ℝ)) →
      let R := (2 : ℝ)^j
      let r := (J n).symm (out n v)
      E.graphBound 1 r (A n * (D * R) * ‖v‖) ∧
        ∀ {e : x.H.E}, Graph x.F.energy.operator (U n r) (U n e) → ∃ err,
          Graph x.F.energy.operator (I (U n r)) (I (U n (e + err))) ∧
            ‖err‖ ≤ A n * (|G n| * (L n)^(-(3 : ℝ)) * R^3) * ‖v‖) →
    ∃ K ≥ (0 : ℝ), ∀ᶠ n in atTop, small n →
      ∀ j : ℕ, (2 : ℝ)^j ≤ (L n)^(1/100 : ℝ) →
        ∀ v : x.H.E, (∀ᵐ e ∂x.F.energy.law v, (2 : ℝ)^j ≤ 1+e ∧
          1+e ≤ 2*(2 : ℝ)^j ∧ 1+e ≤ (L n)^(9/10 : ℝ)) →
        let R := (2 : ℝ)^j
        CenteredChargeBound x (L n • ((normAmp (y n))^2, flux (y n))) (out n v)
          (A n * (K * ((s n * R + R) / L n) + |G n| * (L n)^(-(3 : ℝ)) * R^3) * ‖v‖) := by
  intro s A g p U I J E out hLabels hDyads
  obtain ⟨B,hB,hCharge⟩ := lowDyad_installed_raw_charge F S hF
  let K := max (B*M*D) D
  have hK : 0 ≤ K := zero_le_one.trans (hD.trans (le_max_right _ _))
  refine ⟨K,hK,?_⟩
  filter_upwards [hL.eventually (eventually_gt_atTop (0 : ℝ)),
    hs.eventually (eventually_ge_atTop 1),hLabels,hDyads] with n hLn hSn hLabels hDyads
  intro hSmall j hj v hv
  obtain ⟨hy,hg,hWeighted⟩ := hLabels hSmall
  obtain ⟨hGraph,hCompare⟩ := hDyads hSmall j hj v hv
  let R : ℝ := 2^j
  let raw := A n * (|G n| * (L n)^(-(3 : ℝ)) * R^3) * ‖v‖
  have hb : b n ≠ 0 := by
    intro h
    rw [countScale, h, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at hSn
    exact zero_lt_one.not_ge hSn
  have hA : 0 ≤ A n := by
    dsimp only [A]
    split_ifs <;> positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hRaw : 0 ≤ raw := by dsimp only [raw]; positivity
  apply (hCharge hLn hb (y n) hy (out n v) hRaw hg hWeighted hGraph (fun h => hCompare h)).mono
  have hCoef : (B*M*(b n)^2 + (L n)⁻¹) * (D * R) ≤ K * ((s n * R + R) / L n) := by
    have hOne : D ≤ K := le_max_right _ _
    have hBM : B*M*D ≤ K := le_max_left _ _
    calc
      _ = (B*M*D*(b n)^2 + D*(L n)⁻¹) * R := by ring
      _ ≤ (K*(b n)^2 + K*(L n)⁻¹) * R :=
        mul_le_mul_of_nonneg_right (add_le_add
          (mul_le_mul_of_nonneg_right hBM (sq_nonneg _))
          (mul_le_mul_of_nonneg_right hOne (inv_nonneg.mpr hLn.le))) hR
      _ = _ := by dsimp only [s,countScale]; field_simp
  calc
    _ = A n * (((B*M*(b n)^2 + (L n)⁻¹) * (D * R)) + |G n| * (L n)^(-(3 : ℝ)) * R^3) * ‖v‖ := by
      dsimp only [raw]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hCoef le_rfl) hA)
      (norm_nonneg _)

/-- Recenter a physical charge at the fitted energy of the same endpoint.
The spatial components are unchanged and only the scalar shift is priced. -/
theorem lowDyad_recenter_at_fitted_energy {c : Constants} {x : Realized c}
    (L : ℝ) (y : Amp) (fitted : ℝ) {v : x.H.E} {D : ℝ}
    (h : CenteredChargeBound x (L • ((normAmp y)^2, flux y)) v D) :
    CenteredChargeBound x (L • (fitted, flux y)) v (D + |L * ((normAmp y)^2 - fitted)| * ‖v‖) := by
  have hDiff : (L • ((normAmp y)^2, flux y) : Four) - L • (fitted, flux y) =
      (L * ((normAmp y)^2 - fitted), 0) := by
    apply Prod.ext
    · change L * (normAmp y)^2 - L * fitted = L * ((normAmp y)^2 - fitted)
      rw [mul_sub]
    · exact sub_self (L • flux y)
  have hRec := h.recenter (C' := L • (fitted, flux y))
  rwa [hDiff, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), Real.norm_eq_abs] at hRec

end QG.Scalar.Dynamics.Radiation
