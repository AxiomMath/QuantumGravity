import QG.Scalar.Fields.Newton.Profiles.NewtonCarrierBands
import QG.Scalar.Fields.Newton.Profiles.NewtonColourGlobal
import QG.Scalar.Fields.Newton.Profiles.NewtonProfileJets

/-! Comparison of the global mask with the two physical occupation profiles. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering Canonical.RadialDelay
open Scattering.RadialRegistration (base)
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate

set_option autoImplicit false

/-- On displaced columns near the compact set of nonzero energy-coordinate
centres, the two physical charge factors approximate the global colour mask
up to twice the carrier error and the free-energy cap tail. The approximation
is uniform in both dyad indices. -/
theorem newton_profile_mask {N : ℕ} {c : Constants}
    (w : SplittingWindows N c) (W : Windows) (Ec δ a : ℝ)
    {B : ℕ → ℕ → Op completedHilbert} (hB : NewtonColourProfiles w W Ec δ a B)
    (hMask : ∀ j i, NewtonColourMask c (B j i))
    {P : Set Amp} (hP : ∀ p ∈ P, Amplitude p ∧ 0 < normAmp p)
    (hCompact : IsCompact (ampLp '' P)) :
    ∃ ρ > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ p ∈ P,
      ∀ {f : Amp}, Amplitude (toEnergy c f) → normAmp (toEnergy c f - p) ≤ ρ →
        Amplitude f → (∀ l, Amplitude (weightAmp (labelWeight l) f)) →
        normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4:ℝ) →
        ∀ {v z : completedHilbert.E},
          Graph ((completedSectors.fock c.hbar).energy.power 16) v z →
          ∀ j i : ℕ,
            let u := completedSectors.scaling L (completedSectors.displacement (L • f) v)
            let s := r (w.d+i)
            let t := (w.J i : ℝ)
            let Q : Op completedHilbert := (base c).F.energy.P (Iic (c.mass * s^2))
            let X := ((newtonColourCharge c (r j) (1/s)).spectral completedSectors).bounded
              (fun q => (newtonColourLogFactor δ a t q : ℂ))
            let Y := ((newtonColourCharge c (r j) (t^32/s)).spectral completedSectors).bounded
              (fun q => (newtonColourAffineFactor δ t q : ℂ))
            ‖B j i u - X (Y u)‖ ≤ 2 * (L^10)⁻¹ * ‖z‖ + ‖u - Q u‖ := by
  classical
  obtain ⟨ρ, hρ, hBands⟩ := newton_carrier_bands (c := c) completedSectors W Ec hP hCompact
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hBands] with L hBands
  intro p hp f hfE hClose hf hfW hWeight v z hz j i u s t Q X Y
  obtain ⟨y, hy, hSupport⟩ := hBands p hp hfE hClose hf hfW hWeight hz
  let A := newtonColourCharge c (r j) (1/s)
  let C := newtonColourCharge c (r j) (t^32/s)
  let g (q : ℝ) : ℂ := newtonColourLogFactor δ a t q
  let h (q : ℝ) : ℂ := newtonColourAffineFactor δ t q
  have hgBound (q : ℝ) : ‖g q‖ ≤ 1 := by
    simpa only [g, newtonColourLogFactor, Complex.norm_real, Real.norm_eq_abs] using
      newtonColourCut_bound δ a t q 0
  have hhBound (q : ℝ) : ‖h q‖ ≤ 1 := by
    simpa only [h, newtonColourAffineFactor, Complex.norm_real, Real.norm_eq_abs] using
      newtonColourCut_bound δ 0 t 0 q
  have hg : IsBoundedBorel g :=
    ⟨(newtonColourCut_measurable δ a t measurable_id measurable_const).complex_ofReal,
      1, hgBound⟩
  have hh : IsBoundedBorel h :=
    ⟨(newtonColourCut_measurable δ 0 t measurable_const measurable_id).complex_ofReal,
      1, hhBound⟩
  have hEqual : B j i y = X (Y (Q y)) := by
    apply completedSectors.ext
    intro n
    have hEnergy := energy_wave (x := base c) (measurableSet_Iic (a := c.mass * s^2)) n y
    filter_upwards [hB j i n y, A.spectral_bounded completedSectors hg n (Y (Q y)),
      C.spectral_bounded completedSectors hh n (Q y), hEnergy, hSupport n]
      with k hMaskWave hX hY hQ hk
    change completedSectors.wave n (Q y) k =
      (if (freeTotal c.hbar k).1 ∈ Iic (c.mass * s^2) then
        completedSectors.wave n y k else 0) at hQ
    rw [hMaskWave, hX, hY, hQ]
    have hMass : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
    have hCap : (freeTotal c.hbar k).1 ∈ Iic (c.mass * s^2) ↔ energy c k ≤ s^2 := by
      change (freeTotal c.hbar k).1 ≤ c.mass * s^2 ↔ (freeTotal c.hbar k).1 / c.mass ≤ s^2
      rw [div_le_iff₀ hMass, mul_comm c.mass]
    rw [if_congr hCap rfl rfl]
    change (((newtonColourGlobal c W Ec δ a (r j) s t).value n k : ℝ) : ℂ) •
        completedSectors.wave n y k =
      g (A.value n k) • h (C.value n k) •
        (if energy c k ≤ s^2 then completedSectors.wave n y k else 0)
    by_cases hCap' : energy c k ≤ s^2
    · by_cases hZero : completedSectors.wave n y k = 0
      · simp only [hZero, ite_self, smul_zero]
      · have hOutside := (hk hZero).2.1
        simp only [newtonColourGlobal, hCap', ite_true, newtonColourExclusion, hOutside,
          false_and, ite_false, one_mul, newtonColourCut_factor, Complex.ofReal_mul,
          smul_smul, A, C, g, h]
    · simp only [newtonColourGlobal, hCap', ite_false, Complex.ofReal_zero, zero_smul, smul_zero]
  have hXY (v₀ : completedHilbert.E) : ‖X (Y v₀)‖ ≤ ‖v₀‖ := by
    have hX : ‖X‖ ≤ 1 := boundedNorm (A.spectral completedSectors) hg zero_le_one hgBound
    have hY : ‖Y‖ ≤ 1 := boundedNorm (C.spectral completedSectors) hh zero_le_one hhBound
    calc
      ‖X (Y v₀)‖ ≤ ‖Y v₀‖ := by simpa only [one_mul] using X.le_of_opNorm_le hX (Y v₀)
      _ ≤ ‖v₀‖ := by simpa only [one_mul] using Y.le_of_opNorm_le hY v₀
  have hQ (v₀ : completedHilbert.E) : ‖Q v₀‖ ≤ ‖v₀‖ := by
    let E := (base c).F.energy
    change ‖E.P (Iic (c.mass * s^2)) v₀‖ ≤ ‖v₀‖
    rw [← boundedInd E measurableSet_Iic, ← one_mul ‖v₀‖]
    exact (E.bounded _).le_of_opNorm_le (boundedNorm E (indBB measurableSet_Iic)
      zero_le_one fun x => by by_cases hx : x ∈ Iic (c.mass * s^2) <;> simp [ind, hx]) v₀
  have hDiff : B j i u - X (Y u) =
      B j i (u-y) + X (Y (Q (y-u))) + X (Y (Q u-u)) := by
    simp only [map_sub, hEqual]
    abel
  calc
    ‖B j i u - X (Y u)‖ ≤ ‖u-y‖ + ‖y-u‖ + ‖Q u-u‖ := by
      rw [hDiff]
      exact norm_add_le_of_le
        (norm_add_le_of_le ((hMask j i).contract _) ((hXY _).trans (hQ _))) (hXY _)
    _ = 2 * ‖u-y‖ + ‖u-Q u‖ := by rw [norm_sub_rev y u, norm_sub_rev (Q u) u, two_mul]
    _ ≤ 2 * (L^10)⁻¹ * ‖z‖ + ‖u-Q u‖ := by
      rw [mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left hy (show (0 : ℝ) ≤ 2 by norm_num)) le_rfl

end QG.Scalar.Fields
