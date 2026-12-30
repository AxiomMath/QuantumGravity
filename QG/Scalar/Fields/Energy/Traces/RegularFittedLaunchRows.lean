import QG.Scalar.Fields.Energy.Traces.RegularFittedLaunchAmplitude
import QG.Scalar.Fields.Energy.Traces.RegularFittedLaunchValue

/-! Stage bounds on the native values and slopes suffice for the fitted launch comparisons. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson QG.Scalar.Geometry QG.Canonical.BH
open QG.Canonical.ClockMargins (referencePath)
open QG.Scalar.Integration (ScheduleInputs dyadicGate)
open NativeCoefficientPlacedCover (clock_ratio_of_support)
open NativeFractionFit (launchCentres)
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp)

/-- The literal retained derivative estimates and a polynomial native value
bound give both ordinary launch comparisons. The exact degree of the
allowed infrared ray is chosen after the fixed stage degree. -/
theorem regularFittedPath_launchAmplitude_of_native_rows
    {J : ℝ} {a : QG.Canonical.BH.Pair J} {s : Schedule}
    (P : FittedPath s a) (hχ : s.χ = dyadicGate s.floor)
    (hCost : ∀ᶠ j in atTop, ReferenceActivationCost a s 0 j
      (r j ^ ScheduleInputs.exponent (s.m j))) (i : Bool)
    (K : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B) (p : ℕ)
    (hK : ∀ᶠ j in atTop, K j ≤ B * (r j)^p)
    (hRows : ∀ᶠ R : ℝ in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
      ∀ v, Annular v →
        (∀ k : Space3, ((R ^ (3*p+4+3))⁻¹)^2 / units.hbar ≤ ‖k‖ → v k = 0) →
        ∀ j, R * e₀ (P.z i R t) ∈ tsupport (s.χ j) →
          ∃ g : ℝ,
            HasDerivAt (fun τ : ℝ => (r j / R) * P.symbols.energy j
              (native R j (P.z i R t + τ • toEnergy units v))) g 0 ∧
            |g - 2 * (pairAmp (P.z i R t) (toEnergy units v)).re| ≤
              K j * normAmp (P.z i R t)^4 * (R ^ (3*p+4+3))⁻¹ * normAmp v ∧
            |(r j / R) * P.symbols.energy j (native R j (P.z i R t)) - e₀ (P.z i R t)| ≤
              K j * e₀ (P.z i R t)) :
    ∀ᶠ R : ℝ in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
      normAmp (toAmp units (P.z i R t - referencePath a i t)) ≤ R⁻¹ ∧
      lpNorm (fun k => toAmp units (P.z i R t - referencePath a i t) k sc) 2 volume ≤ R⁻¹ ∧
      normAmp (toAmp units (P.z i R t)) ≤ normAmp (toAmp units (referencePath a i t)) + 1 := by
  obtain ⟨C, hC, hSlope⟩ := regularFittedSchedule_low_slope_of_value_bound
  obtain ⟨b, hb, hFloor⟩ := launchCentres_clock_energy_floor P
  let q : ℕ := 3*p+4
  let A := B * (162 : ℝ)^p
  let M := A * (9 : ℝ)^4
  let D := M + 18 * (1 + C * A)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hStages := PhysicalNumberWindow.relevant_stage_eventually (L := 2 / b)
    (div_pos (by norm_num) hb) hK
  apply regularFittedPath_launchAmplitude_of_low_slope P hCost i hD q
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
  obtain ⟨hy, _, hyb⟩ := hFloor y ⟨i, t, ht, Or.inl rfl⟩
  have hyN : normAmp y ≤ 9 * R := by simpa only [y, xNorm_zero_eq_normAmp] using hAmp t ht
  have hBig : 2 * r s.floor < R * e₀ y :=
    ((div_lt_iff₀ hb).mp hStart).trans_le (mul_le_mul_of_nonneg_left hyb hR₀.le)
  have hEnergy : e₀ y ≤ 81 * R^2 := by
    unfold e₀
    exact (pow_le_pow_left₀ (show 0 ≤ normAmp y by unfold normAmp; positivity) hyN 2).trans_eq
      (by ring)
  have hNative (j : ℕ) (hj : R * e₀ y ∈ tsupport (s.χ j)) :
      ∃ g : ℝ,
        HasDerivAt (fun τ : ℝ => (r j / R) * P.symbols.energy j
          (native R j (y + τ • toEnergy units v))) g 0 ∧
        |g - 2 * (pairAmp y (toEnergy units v)).re| ≤
          (M * R^q) * Real.sqrt (units.hbar * ρ) * normAmp v ∧
        |(r j / R) * P.symbols.energy j (native R j y) - e₀ y| ≤
          (A * R^(3*p)) * e₀ y := by
    obtain ⟨g, hg, hgBound, hgValue⟩ := hRows t ht v hv hLow j hj
    have hr : 0 < r j := by unfold r; positivity
    have hLo : R / (2 / b) ≤ r j := by
      apply (div_le_iff₀ (div_pos (by norm_num) hb)).2
      linarith only [(div_le_iff₀ hr).mp (clock_ratio_of_support hR₀ hj hb hyb).1]
    have hHi : r j ≤ 162 * R^3 := by
      calc
        _ ≤ 2 * (R * e₀ y) := by linarith only [((s.support j).2.1 hj).1]
        _ ≤ 2 * (R * (81 * R^2)) := by gcongr
        _ = _ := by ring
    have hCoeff : K j ≤ A * R^(3*p) := by
      calc
        _ ≤ B * (r j)^p := hStages j hLo
        _ ≤ B * (162 * R^3)^p :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hHi _) hB
        _ = _ := by dsimp only [A]; rw [mul_pow, pow_mul]; ring
    refine ⟨g, hg, hgBound.trans ?_,
      hgValue.trans (mul_le_mul_of_nonneg_right hCoeff (sq_nonneg _))⟩
    have hScaled : K j * normAmp y^4 ≤ M * R^q := by
      calc
        _ ≤ (A * R^(3*p)) * normAmp y^4 := mul_le_mul_of_nonneg_right hCoeff (by positivity)
        _ ≤ (A * R^(3*p)) * (9 * R)^4 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (show 0 ≤ normAmp y by unfold normAmp; positivity) hyN 4)
          (by positivity)
        _ = _ := by dsimp only [M, q]; rw [mul_pow, pow_add]; ring
    rw [hρ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hScaled hV)
      (Real.sqrt_nonneg _)
  choose g hg using fun j =>
    Classical.em (R * e₀ y ∈ tsupport (s.χ j)) |>.elim
      (fun hj => let ⟨g, hg⟩ := hNative j hj; Exists.intro g (fun _ => hg))
      (fun hj => Exists.intro 0 (fun h => (hj h).elim))
  obtain ⟨d, hd, hdBound⟩ := hSlope s hχ P.symbols hR₀ hy hv hBig hLow
    (mul_nonneg hA (pow_nonneg hR₀.le _)) g hg
  refine ⟨d, hd, hdBound.trans ?_⟩
  have hPow : 1 ≤ R^(3*p) := one_le_pow₀ hR
  have hLast : R * R^(3*p) ≤ R^q := by
    rw [← pow_succ', show q = 3*p+4 from rfl]
    exact pow_right_mono₀ hR (by omega)
  rw [hρ]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hV) (Real.sqrt_nonneg _)
  calc
    _ ≤ M * R^q + 2 * (1 + C * (A * R^(3*p))) * (9 * R) := by gcongr
    _ ≤ M * R^q + (18 * (1 + C * A)) * (R * R^(3*p)) := by
      have hOne : 1 + C * (A * R^(3*p)) ≤ (1 + C * A) * R^(3*p) := by
        calc
          _ ≤ R ^ (3*p) + C * (A * R ^ (3*p)) := add_le_add hPow le_rfl
          _ = _ := by ring
      have hProduct : 2 * (1 + C * (A * R ^ (3*p))) * (9 * R) ≤
          2 * ((1 + C * A) * R ^ (3*p)) * (9 * R) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hOne (by norm_num : 0 ≤ (2 : ℝ))) (by positivity)
      apply add_le_add le_rfl
      exact hProduct.trans_eq (show 2 * ((1 + C * A) * R ^ (3*p)) * (9 * R) =
        (18 * (1 + C * A)) * (R * R^(3*p)) by ring)
    _ ≤ M * R^q + (18 * (1 + C * A)) * R^q := by gcongr
    _ = D * R^q := by dsimp only [D]; ring

end QG.Scalar.Fields
