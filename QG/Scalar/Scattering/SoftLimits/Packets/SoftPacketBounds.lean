import QG.Scalar.Scattering.SoftLimits.Packets.HardCartesian
import QG.Scalar.Scattering.SoftLimits.Packets.HardScale
import QG.Scalar.Scattering.SoftLimits.Packets.SoftBandData
import QG.Scalar.Scattering.SoftLimits.Packets.SoftDilation

/-! Common Cartesian frequency bounds for the hard pair and the soft band. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Scattering

open ScalarModel

private theorem cartesian_leg_le_of_supported {c : Constants} {n : ℕ}
    {A : Set (Shell n)} {v : Sector n} (hv : supported A v)
    {M : ℝ} (hM : ∀ k ∈ A, ∀ i, ‖k i‖ ≤ M) :
    ∀ᵐ q ∂volume, cartesian c v q ≠ 0 → ∀ i, ‖q i‖ ≤ M / c.hbar := by
  have hScale := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n)) c.quantum.ne'
  filter_upwards [hScale.ae hv.2] with q hOutside
  intro hq i
  have hmem : c.hbar • q ∈ A := by
    by_contra hMiss
    apply hq
    funext j
    simp only [cartesian, hOutside hMiss, Pi.zero_apply, zero_div]
  have hleg := hM (c.hbar • q) hmem i
  rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg c.quantum.le, mul_comm c.hbar] at hleg
  exact (le_div_iff₀ c.quantum).mpr hleg

/-- One positive radius works for both supported Cartesian unit balls at every
scale in `(0, 1]`. The anisotropic third leg contracts at least as fast as
the two hard legs. The frequency bounds hold almost everywhere for shell volume. -/
theorem softPacket_bounds {c : Constants} {U V : Set (Shell 2)} (hUV : Hard U V)
    {r R : ℝ} (hr : 0 < r) :
    let P := {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R}
    ∃ ρ > (0 : ℝ), ∀ a ∈ Ioc (0 : ℝ) 1,
      (∀ y : Sector 2, supported V y → normSector (cartesian c y) ≤ 1 →
        let v := rescalePacket a y
        Ordered (cartesian c v) ∧ normSector (cartesian c v) ≤ 2 ∧
          ∀ᵐ q ∂volume, cartesian c v q ≠ 0 → ∀ i, ‖q i‖ ≤ a * ρ) ∧
      (∀ y : Sector 3, supported P y → normSector (cartesian c y) ≤ 1 →
        let v := softPacket a y
        Ordered (cartesian c v) ∧ normSector (cartesian c v) ≤ 2 ∧
          ∀ᵐ q ∂volume, cartesian c v q ≠ 0 → ∀ i, ‖q i‖ ≤ a * ρ) := by
  let P := {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R}
  have hV := hUV.2.1
  have ⟨d, hd, _, hVFloor, _⟩ := hUV.2.2
  obtain ⟨hP, ⟨δ, hδ, hPFloor⟩, _, _⟩ := softBand_data (R := R) hUV hr
  obtain ⟨BV, hBV⟩ := hV.isBounded.exists_norm_le
  obtain ⟨BP, hBP⟩ := hP.isBounded.exists_norm_le
  let B := max 1 (max BV BP)
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hVLeg (k : Shell 2) (hk : k ∈ V) (i : Fin 2) : ‖k i‖ ≤ B :=
    (norm_le_pi_norm k i).trans
      ((hBV k hk).trans ((le_max_left BV BP).trans (le_max_right _ _)))
  have hPLeg (k : Shell 3) (hk : k ∈ P) (i : Fin 3) : ‖k i‖ ≤ B :=
    (norm_le_pi_norm k i).trans
      ((hBP k hk).trans ((le_max_right BV BP).trans (le_max_right _ _)))
  refine ⟨B / c.hbar, div_pos hB c.quantum, ?_⟩
  intro a ha
  have ha₀ : 0 < a := ha.1
  have ha₁ : a ≤ 1 := ha.2
  constructor
  · intro y hy hyNorm
    have hOrd := ordered_cartesian_supported c hV
      (fun k hk i => norm_ne_zero_iff.mp (hd.trans_le ((hVFloor k hk).1 i)).ne') hy
    refine ⟨ordered_rescale c a ha₀ y hOrd, ?_, ?_⟩
    · rw [ordered_rescale_norm c y ha₀]
      exact hyNorm.trans (by norm_num)
    · rw [← mul_div_assoc]
      apply cartesian_leg_le_of_supported (supported_rescale hy ha₀)
      rintro _ ⟨k, hk, rfl⟩ i
      change ‖a • k i‖ ≤ a * B
      rw [norm_smul, Real.norm_of_nonneg ha₀.le]
      exact mul_le_mul_of_nonneg_left (hVLeg k hk i) ha₀.le
  · intro y hy hyNorm
    have hOrd := ordered_cartesian_supported c hP
      (fun k hk i => norm_ne_zero_iff.mp (hδ.trans_le (hPFloor k hk i)).ne') hy
    refine ⟨ordered_softPacket c ha₀ y hOrd, ?_, ?_⟩
    · rw [normSector_softPacket c ha₀ y]
      calc
        Real.sqrt 3 * normSector (cartesian c y) ≤ Real.sqrt 3 * 1 :=
          mul_le_mul_of_nonneg_left hyNorm (Real.sqrt_nonneg _)
        _ ≤ 2 := by
          rw [mul_one]
          exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    · rw [← mul_div_assoc]
      apply cartesian_leg_le_of_supported (supported_softPacket hy ha₀)
      rintro _ ⟨k, hk, rfl⟩ i
      have hPow : a ^ 6 ≤ a := by
        simpa only [pow_one] using pow_le_pow_of_le_one ha₀.le ha₁ (by decide : (1 : ℕ) ≤ 6)
      fin_cases i
      · change ‖a • k 0‖ ≤ a * B
        rw [norm_smul, Real.norm_of_nonneg ha₀.le]
        exact mul_le_mul_of_nonneg_left (hPLeg k hk 0) ha₀.le
      · change ‖a • k 1‖ ≤ a * B
        rw [norm_smul, Real.norm_of_nonneg ha₀.le]
        exact mul_le_mul_of_nonneg_left (hPLeg k hk 1) ha₀.le
      · change ‖a ^ 6 • k 2‖ ≤ a * B
        rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ha₀.le 6)]
        exact (mul_le_mul_of_nonneg_right hPow (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (hPLeg k hk 2) ha₀.le)

end QG.Scalar.Scattering
