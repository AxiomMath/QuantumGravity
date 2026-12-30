import QG.Scalar.Scattering.LateTime.Waves.LateSampleEscape
import QG.Scalar.Scattering.SoftLimits.Packets.LateRaiseNorm

/-! First raising on free smooth pairs, uniformly in the chosen
physical window and either sign of the date. -/

noncomputable section
open Set MeasureTheory
namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private late_sample_measurable from QG.Scalar.Scattering.LateTime.Waves.LateSampleEscape

variable {c : Constants} {δ : ℝ} {P : Set (Shell 2)} {F : Set (Sector 2)}

theorem late_marked_escape (hP : IsCompact P) (hδ : 0 < δ)
    (hl : ∀ p ∈ P, ∀ j, δ ≤ ‖p j‖) (hF : SmoothPackets c F P) :
    ∃ C ≥ (0 : ℝ), ∀ {a : ℝ}, 0 < a → a ≤ 1 → ∀ u ∈ F, ∀ {B : ℝ},
      0 < B → B ≤ c.mass/2 → ∀ (t : ℝ) (k : Shell 3) (j : Spins 3),
        ‖hardShiftFreeMarked c B c.mass t (rescalePacket a u) k j‖ *
          |t/c.hbar| ≤ C / a^113 := by
  obtain ⟨C,hC,h⟩ := late_sample_escape hP hδ hl hF
  refine ⟨2 * |c.vertex| * C, by positivity, ?_⟩
  intro a ha ha' u hu B hB hb t k j
  unfold hardShiftFreeMarked
  split
  · rename_i hg
    obtain ⟨hk,hm,hc⟩ := hg
    let m := hardShiftMask c B (arguments k)
    have hmask : |m| ≤ 1 := by
      have hm' := hardShiftMask_bounds c B (arguments k)
      exact (abs_of_nonneg hm'.1).trans_le hm'.2
    have hr : 0 < radius k := norm_pos_iff.mpr (hk.1 2)
    have hn := (hardShiftMask_geometry c hB hb k hk hm).1.2.2.1
    let f (i : Fin 2) := ∫ z, hardShiftFreePhase c t k i z *
      sample c k i (fun l => j l.castSucc) (rescalePacket a u) z ∂sampleMeasure
    let g (i : Fin 2) := ((-c.vertex * m / (2 * radius k) : ℝ) : ℂ) *
      ((soft k i (j 2) : ℂ) * f i)
    have hterm (i : Fin 2) : ‖g i‖ * |t/c.hbar| ≤ |c.vertex| * (C / a^113) := by
      unfold g
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_div, abs_mul, abs_neg, abs_of_pos (show 0 < 2*radius k by positivity)]
      calc
        _ ≤ |c.vertex| * 1 / (2*radius k) * (2*energy k * ‖f i‖) * |t/c.hbar| := by
          gcongr
          exact hardShiftSoft_le k i hk hn (j 2)
        _ = |c.vertex| * (‖f i‖ * |t/c.hbar| * (energy k / radius k)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (h ha ha' u hu hB hb hk hm hc i _ t) (abs_nonneg _)
    rw [Finset.mul_sum]
    change ‖∑ i, g i‖ * |t/c.hbar| ≤ _
    calc
      _ ≤ (∑ i, ‖g i‖) * |t/c.hbar| :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) (abs_nonneg _)
      _ = ∑ i, ‖g i‖ * |t/c.hbar| := Finset.sum_mul _ _ _
      _ ≤ ∑ _i : Fin 2, |c.vertex| * (C / a^113) := Finset.sum_le_sum fun i _ => hterm i
      _ = _ := by rw [Fin.sum_univ_two]; ring
  · rw [norm_zero, zero_mul]
    positivity

theorem late_pair_raise (hP : IsCompact P) (hδ : 0 < δ)
    (hl : ∀ p ∈ P, ∀ j, δ ≤ ‖p j‖) (hF : SmoothPackets c F P) :
    ∃ C ≥ (0 : ℝ), ∀ {a : ℝ}, 0 < a → a ≤ 1 → ∀ u ∈ F, ∀ {B : ℝ}
      (hB : 0 < B) (hb : B ≤ c.mass/2), ∀ t : ℝ, t ≠ 0 →
        normSector (cartesian c (Canonical.HardShift.raise (hardShiftData c hB hb)
          (hardShiftFreeMultiply c t (rescalePacket a u)))) ≤ C / (a^113 * |t/c.hbar|) := by
  obtain ⟨C,hC,h⟩ := late_marked_escape hP hδ hl hF
  obtain ⟨M,hM,hR⟩ := late_raise_norm c
  refine ⟨M*C, by positivity, ?_⟩
  intro a ha ha' u hu B hB hb t ht
  have ht' := abs_pos.mpr (div_ne_zero ht c.quantum.ne')
  rw [mul_div_assoc, ← div_div]
  apply hR hB hb t _ _ (by positivity) (late_sample_measurable hF hu a)
  exact fun k j => (le_div_iff₀ ht').mpr (h ha ha' u hu hB hb t k j)

end QG.Scalar.Scattering
