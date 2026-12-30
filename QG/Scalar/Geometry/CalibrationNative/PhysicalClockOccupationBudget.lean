import QG.Scalar.Geometry.CalibrationNative.PhysicalClockAnnularSlope

/-! A stage-polynomial low-frequency budget on the fitted activation slab. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Geometry.NativeCoefficientPlacedCover

open ScalarModel ScalarModel.BH Boson QG.Canonical.BH
open QG.Scalar.Integration (ScheduleInputs dyadicGate)
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp)

/-- With the paid energy row, every live dyad lies between a fixed multiple
of `R` and a fixed multiple of `R³`. A stage-polynomial price for the
native residual therefore controls the ordinary amplitude on the entire
activation interval. The row prices the derivative on the original
fitted ray, and the gate derivative uses its literal value at the center. -/
theorem fittedPath_ordinary_of_stage_low_budget {J : ℝ} {a : QG.Canonical.BH.Pair J} {s : Schedule}
    (P : FittedPath s a) (hχ : s.χ = dyadicGate s.floor)
    (hCost : ∀ᶠ j in atTop, ReferenceActivationCost a s 0 j
      (r j ^ ScheduleInputs.exponent (s.m j))) (i : Bool)
    (K : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B) (p : ℕ)
    (hK : ∀ᶠ j in atTop, K j ≤ B * (r j)^p)
    (hRows : ∀ᶠ R : ℝ in atTop,
      ∀ t ∈ Icc 0 (2 * activation s R / R), ∀ v, Annular v →
        (∀ k : Space3, ((R ^ (3*p + 4 + 3))⁻¹)^2 / units.hbar ≤ ‖k‖ → v k = 0) →
        ∀ j, R * e₀ (P.z i R t) ∈ tsupport (s.χ j) →
          ∃ g : ℝ,
            HasDerivAt (fun τ : ℝ => (r j / R) * P.symbols.energy j
              (native R j (P.z i R t + τ • toEnergy units v))) g 0 ∧
            |g - 2 * (pairAmp (P.z i R t) (toEnergy units v)).re| ≤
              K j * normAmp (P.z i R t)^4 * (R ^ (3*p + 4 + 3))⁻¹ * normAmp v ∧
            |(r j / R) * P.symbols.energy j (native R j (P.z i R t)) - e₀ (P.z i R t)| ≤
              e₀ (P.z i R t)) :
    ∀ᶠ R : ℝ in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
      normAmp (toAmp units (P.z i R t)) ≤
        normAmp (toAmp units (QG.Canonical.ClockMargins.referencePath a i t)) + 1 := by
  obtain ⟨C,hC,hSlope⟩ := fittedSchedule_low_slope_le_of_retained
  obtain ⟨b,hb,hFloor⟩ := launchCentres_clock_energy_floor P
  let q : ℕ := 3*p + 4
  let M := B * (162 : ℝ)^p * (9 : ℝ)^4
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hStages := PhysicalNumberWindow.relevant_stage_eventually (L := 2 / b)
    (div_pos (by norm_num) hb) hK
  apply fittedPath_ordinary_le_reference_of_polynomial_low_slope P i
    (C := M + 18 * (1 + C)) (by positivity) q
  filter_upwards [hFloor, hRows, hStages, fittedPath_activation_xNorm_le P 0 hCost i,
    eventually_ge_atTop (1 : ℝ), eventually_gt_atTop (2 * r s.floor / b)]
    with R hFloor hRows hStages hAmp hR hStart t ht v hv hLow
  let y := P.z i R t
  let ρ := ((R ^ (q+3))⁻¹)^2 / units.hbar
  let V := (R ^ (q+3))⁻¹
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hρ : Real.sqrt (units.hbar * ρ) = V := by
    rw [show units.hbar * ρ = V^2 by dsimp [ρ, V]; field_simp [units.quantum.ne'],
      Real.sqrt_sq hV]
  obtain ⟨hy, _, hyb⟩ := hFloor y ⟨i,t,ht,Or.inl rfl⟩
  have hyN : normAmp y ≤ 9 * R := by simpa only [y, xNorm_zero_eq_normAmp] using hAmp t ht
  have hBig : 2 * r s.floor < R * e₀ y :=
    ((div_lt_iff₀ hb).mp hStart).trans_le (mul_le_mul_of_nonneg_left hyb hR₀.le)
  have hEnergy : e₀ y ≤ 81 * R^2 := by
    unfold e₀
    calc
      _ ≤ (9 * R)^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hyN 2
      _ = _ := by ring
  have hNative (j : ℕ) (hj : R * e₀ y ∈ tsupport (s.χ j)) :
      ∃ g : ℝ,
        HasDerivAt (fun τ : ℝ => (r j / R) * P.symbols.energy j
          (native R j (y + τ • toEnergy units v))) g 0 ∧
        |g - 2 * (pairAmp y (toEnergy units v)).re| ≤
          M * R^q * Real.sqrt (units.hbar * ρ) * normAmp v ∧
        |(r j / R) * P.symbols.energy j (native R j y) - e₀ y| ≤ e₀ y := by
    obtain ⟨g,hg,hgBound,hgValue⟩ := hRows t ht v hv hLow j hj
    have hRange := (s.support j).2.1 hj
    have hLo : R / (2 / b) ≤ r j := by
      apply (div_le_iff₀ (div_pos (by norm_num) hb)).2
      rw [← mul_div_assoc]
      apply (le_div_iff₀ hb).2
      linarith only [hRange.2, mul_le_mul_of_nonneg_left hyb hR₀.le]
    have hHi : r j ≤ 162 * R^3 := by
      calc
        _ ≤ 2 * (R * e₀ y) := by linarith only [hRange.1]
        _ ≤ 2 * (R * (81 * R^2)) := by gcongr
        _ = _ := by ring
    have hCoeff : K j * normAmp y^4 ≤ M * R^q := by
      calc
        _ ≤ (B * (r j)^p) * normAmp y^4 :=
          mul_le_mul_of_nonneg_right (hStages j hLo) (by positivity)
        _ ≤ (B * (162 * R^3)^p) * (9 * R)^4 := by
          gcongr
          exact pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j
          exact Real.sqrt_nonneg _
        _ = M * R^q := by dsimp [M, q]; rw [mul_pow, mul_pow, pow_add, pow_mul]; ring
    refine ⟨g,hg,hgBound.trans ?_,hgValue⟩
    rw [hρ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeff hV)
      (Real.sqrt_nonneg _)
  choose g hg using fun j =>
    Classical.em (R * e₀ y ∈ tsupport (s.χ j)) |>.elim
      (fun hj => let ⟨g,hg⟩ := hNative j hj; Exists.intro g (fun _ => hg))
      (fun hj => Exists.intro 0 (fun h => (hj h).elim))
  obtain ⟨d,hd,hdB⟩ := hSlope s hχ P.symbols hR₀ hy hv hBig hLow g hg
  refine ⟨d,hd,hdB.trans ?_⟩
  have hPow : R ≤ R^q := le_self_pow₀ hR (by dsimp [q]; omega)
  rw [hρ]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hV) (Real.sqrt_nonneg _)
  calc
    _ ≤ M * R^q + 2 * (1 + C) * (9 * R) := by gcongr
    _ = M * R^q + (18 * (1 + C)) * R := by ring
    _ ≤ M * R^q + (18 * (1 + C)) * R^q := by gcongr
    _ = _ := by ring

end QG.Scalar.Geometry.NativeCoefficientPlacedCover
