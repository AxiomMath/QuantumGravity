import QG.Scalar.Geometry.Radial.Mesh.RadialNativeScalarError
import QG.Scalar.Geometry.Radial.Mesh.RadialCompactFourierTail

/-! One native scalar projection price across a compact continuation set. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.ScalarModel.BH (Schedule active r units)
open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification
open private amplitude_translated from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- One pointwise infrared envelope for all native active windows and all
dates in a compact set. The representative is in the volume a.e. class. -/
theorem continuation_compact_native_infrared_envelope (A : Continuation g J)
    {I : Set ℝ} (hI : IsCompact I) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ I, ∀ R j, active R j →
      ∀ᵐ k ∂(volume : Measure Space3), 0 < ‖k‖ →
        ‖native R j (A.y t) k sc‖ ≤ C / Real.sqrt ‖k‖ := by
  obtain ⟨C, hC, hF⟩ := continuation_compact_native_radial_euler A hI
  refine ⟨16 * C / Real.sqrt units.hbar, by positivity, fun t ht R j hR => ?_⟩
  obtain ⟨F, hb, hf⟩ := hF t ht
  let L := R / r j
  have hL := active_ratio R j hR
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num) hL.1
  have hLpow : L ^ 2 ≤ 16 := (pow_le_pow_left₀ hLpos.le hL.2 2).trans_eq (by norm_num)
  filter_upwards [hf R j hR] with k hk hkn
  rw [hk, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (16 / Real.sqrt units.hbar * (Real.sqrt ‖k‖)⁻¹) * C := by
      gcongr
      exact (hb _ (mul_pos hLpos hkn)).2.1
    _ = _ := by ring

/-- Native scalar Fourier-Lebesgue L² error on every active dyad after a
single late-stage threshold. The high-frequency input is an explicit
uniform bound on the original order-`p` Fourier energy. -/
theorem continuation_compact_native_projection_of_xNorm (A : Continuation g J)
    {I : Set ℝ} (hI : IsCompact I) (s : Schedule)
    {p : ℕ} (hp : p ≤ 27) {B : ℝ} (hB : 0 ≤ B)
    (hX : ∀ t ∈ I, xNorm p (A.y t) ≤ B) :
    ∃ C ≥ (0 : ℝ), ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ t ∈ I, ∀ R, active R j →
      ∀ a : Space3, ‖a‖ ≤ s.band j →
        let z := DS.translate a (native R j (A.y t))
        lpNorm (fun k => nativeRadialPhysicalProject s j z k sc - z k sc) 2 volume ≤
          C / s.band j ^ p := by
  obtain ⟨C₀, hC₀, hE⟩ := continuation_compact_native_infrared_envelope A hI
  obtain ⟨C₁, hC₁, hM⟩ := continuation_compact_native_physical_firstMoment A hI s
  let C₂ := 3 * C₀ * Real.sqrt (∫ x, shellMajorant 0 x ^ 2)
  let C₃ := 2 * 4 ^ p * B / Real.sqrt units.hbar
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  have hC₃ : 0 ≤ C₃ := by dsimp [C₃]; positivity
  obtain ⟨j₀, hIR⟩ := eventually_atTop.1 (radial_mesh_infrared_rate s p)
  refine ⟨2 * C₂ + C₃ + C₁, by positivity, j₀, fun j hj t ht R hR a ha => ?_⟩
  let z := DS.translate a (native R j (A.y t))
  let b := s.band j
  have hb : 1 ≤ b := by
    have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
    linarith [s.aperture j, Real.log_nonneg hr]
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hz : Amplitude z := amplitude_translated (continuation_active_native_fourier A t R j hR).1 a
  obtain ⟨hSum, hMom⟩ := hM t ht j R hR a ha
  have hLow := continuation_active_native_infrared_of_pointwise A t R s j hR hC₀
    (by
      filter_upwards [hE t ht R j hR] with k hk hkn _
      exact (hk hkn).trans (div_le_div_of_nonneg_right
        (by nlinarith [mul_nonneg hC₀ (abs_nonneg (Real.log ‖k‖))]) (Real.sqrt_nonneg _))) a
  have hLow' := hLow.trans (mul_le_mul_of_nonneg_left (hIR j hj) hC₂)
  have hHigh := (continuation_active_native_high_tail_le A t R j hR hb p a).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hX t ht) (by positivity))
      (by positivity))
  have hError := nativeRadialPhysicalProject_scalar_error_le z hz hb₀ hSum
  refine hError.trans ?_
  have hTrunc : C₁ * b ^ 5 / b ^ (32 : ℕ) ≤ C₁ / b ^ p := by
    calc
      _ ≤ C₁ * b ^ 5 / b ^ (p + 5) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ hb (by omega))
      _ = _ := by rw [pow_add]; field_simp
  calc
    _ ≤ C₂ * (2 / b ^ p) + (2 * 4 ^ p * B) / (Real.sqrt units.hbar * b ^ p) +
        C₁ / b ^ p :=
      add_le_add (add_le_add hLow' hHigh)
        ((div_le_div_of_nonneg_right hMom (by positivity)).trans hTrunc)
    _ = _ := by
      dsimp only [C₃, b]
      rw [← mul_div_assoc, mul_comm C₂ 2, ← div_div, ← add_div, ← add_div]

/-- The common native error bound on a compact continuation set, with
the energy bound derived from the physical slice decay. Order eight
in particular pays for an inverse-band order-seven chart width. -/
theorem continuation_compact_native_projection (A : Continuation g J)
    {I : Set ℝ} (hI : IsCompact I) (s : Schedule) {p : ℕ} (hp : p ≤ 27) :
    ∃ C ≥ (0 : ℝ), ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ t ∈ I, ∀ R, active R j →
      ∀ a : Space3, ‖a‖ ≤ s.band j →
        let z := DS.translate a (native R j (A.y t))
        lpNorm (fun k => nativeRadialPhysicalProject s j z k sc - z k sc) 2 volume ≤
          C / s.band j ^ p := by
  obtain ⟨B, hB, hX⟩ := continuation_compact_xNorm_bound A hI p
  exact continuation_compact_native_projection_of_xNorm A hI s hp hB hX

/-- When a stage family realizes the native scalar action on physical
amplitudes, the same estimate holds on its actual projected inputs. -/
theorem continuation_compact_stage_scalar_projection (A : Continuation g J)
    {I : Set ℝ} (hI : IsCompact I) {s : Schedule} (S : ∀ j, Stage s j)
    {j₁ p : ℕ} (hp : p ≤ 27)
    (hProject : ∀ j ≥ j₁, ∀ z, Amplitude z →
      scalar ((S j).project z) = scalar (nativeRadialPhysicalProject s j z)) :
    ∃ C ≥ (0 : ℝ), ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ t ∈ I, ∀ R, active R j →
      ∀ a : Space3, ‖a‖ ≤ s.band j →
        let z := DS.translate a (native R j (A.y t))
        lpNorm (fun k => (S j).project z k sc - z k sc) 2 volume ≤
          C / s.band j ^ p := by
  obtain ⟨C, hC, j₀, hNative⟩ := continuation_compact_native_projection A hI s hp
  refine ⟨C, hC, max j₀ j₁, fun j hj t ht R hR a ha => ?_⟩
  let z := DS.translate a (native R j (A.y t))
  have hz : Amplitude z := amplitude_translated (continuation_active_native_fourier A t R j hR).1 a
  have hS (k : Space3) : (S j).project z k sc = nativeRadialPhysicalProject s j z k sc :=
    congrFun (congrFun (hProject j ((le_max_right _ _).trans hj) z hz) k) sc
  change lpNorm (fun k => (S j).project z k sc - z k sc) 2 volume ≤ _
  simp only [hS]
  exact hNative j ((le_max_left _ _).trans hj) t ht R hR a ha

end QG.Scalar.Geometry
