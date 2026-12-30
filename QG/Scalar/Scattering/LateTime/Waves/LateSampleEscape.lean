import QG.Scalar.Scattering.Shifts.LateSamplePrice

/-! Uniform escape of the jittered helicity contraction. The absolute
date is unrestricted. The energy floor is used only on active samples. -/

noncomputable section
open Set MeasureTheory
namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private late_sample_floor late_jitter_prices late_sample_packet
  from QG.Scalar.Scattering.Shifts.LateSamplePrice
open private hardShift_mass_pos from QG.Scalar.Scattering.Shifts.HardShiftWindow

private theorem late_product_sum {ι : Type} [Fintype ι] (f g : ι → ℝ) (u v : ι → ℂ)
    {D A Δ : ℝ} (hD : 0 ≤ D) (hΔ : 0 ≤ Δ)
    (hf : ∀ i, |f i| ≤ D ∧ |f i - g i| ≤ D*Δ)
    (hu : ∀ i, ‖u i‖ ≤ A ∧ ‖u i - v i‖ ≤ A*Δ) (hv : ∀ i, ‖v i‖ ≤ A) :
    let C := (Fintype.card ι : ℝ) * (2*D*A)
    ‖∑ i, (f i : ℂ) * u i‖ ≤ C ∧
      ‖(∑ i, (f i : ℂ) * u i) - ∑ i, (g i : ℂ) * v i‖ ≤ C*Δ := by
  constructor
  · refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : ι, 2*D*A := Finset.sum_le_sum fun i _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul ((hf i).1.trans (by linarith)) (hu i).1 (norm_nonneg _) (by positivity)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : ι, 2*D*A*Δ := Finset.sum_le_sum fun i _ => by
      rw [show (f i : ℂ) * u i - (g i : ℂ) * v i =
        (f i : ℂ) * (u i - v i) + ((f i : ℂ) - (g i : ℂ)) * v i by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      exact (add_le_add (mul_le_mul (hf i).1 (hu i).2 (norm_nonneg _) hD)
        (mul_le_mul (hf i).2 (hv i) (norm_nonneg _) (by positivity))).trans_eq (by ring)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]

private theorem late_escape_prices {I C T L K a R S : ℝ}
    (hI : 0 ≤ I) (hC : 0 ≤ C) (hK : 0 < K)
    (ha : 0 < a) (hR : 0 ≤ R) (hr : R ≤ L^6 / a^6)
    (hs : a^8/K ≤ S) (h : I * |T*S| ≤ C * R^16 / a^3) :
    I * |T| * R ≤ C * L^102 * K / a^113 := by
  have hs' := (div_pos (pow_pos ha 8) hK).trans_le hs
  rw [abs_mul, abs_of_pos hs', ← mul_assoc] at h
  calc
    _ ≤ (C * R^16 / a^3) / (a^8/K) * R := by
      apply mul_le_mul_of_nonneg_right _ hR
      exact (le_div_iff₀ (by positivity)).mpr
        ((mul_le_mul_of_nonneg_left hs (by positivity)).trans h)
    _ = C * R^17 * K / a^11 := by field_simp
    _ ≤ C * (L^6 / a^6)^17 * K / a^11 := by gcongr
    _ = _ := by rw [div_pow, ← pow_mul, ← pow_mul]; ring

variable {c : Constants} {δ : ℝ} {P : Set (Shell 2)} {F : Set (Sector 2)}

private theorem late_sample_measurable (hF : SmoothPackets c F P)
    {u : Sector 2} (hu : u ∈ F) (a : ℝ) (s : Spins 2) :
    Measurable fun p => rescalePacket a u p s :=
  measurable_const.mul (((hF.1 u hu).2.2 s 0).continuous.measurable.comp
    (measurable_const_smul _))

set_option maxHeartbeats 650000 in
theorem late_sample_escape (hP : IsCompact P) (hδ : 0 < δ)
    (hl : ∀ p ∈ P, ∀ j, δ ≤ ‖p j‖) (hF : SmoothPackets c F P) :
    ∃ C ≥ (0 : ℝ), ∀ {a : ℝ}, 0 < a → a ≤ 1 → ∀ u ∈ F, ∀ {B : ℝ},
      0 < B → B ≤ c.mass/2 → ∀ {k : Shell 3}, massShell k →
      hardShiftMask c B (arguments k) ≠ 0 → energy k ≤ c.mass →
      ∀ (i : Fin 2) (j : Spins 2) (t : ℝ),
        ‖∫ z, hardShiftFreePhase c t k i z *
          sample c k i j (rescalePacket a u) z ∂sampleMeasure‖ *
            |t/c.hbar| * (energy k / radius k) ≤ C / a^113 := by
  obtain ⟨M,hM,hj⟩ := late_jitter_sample
  obtain ⟨D,hD,hf⟩ := late_sample_packet hF
  let L := c.mass/δ
  let K := L^7/δ
  let N : ℝ := Fintype.card (Spins 2)
  let C := M * N * (2 * (8 * 128^4) * D)
  have hC : 0 ≤ C := by unfold C N; positivity
  have hL : 0 < L := div_pos (hardShift_mass_pos c) hδ
  have hK : 0 < K := by unfold K; positivity
  refine ⟨C * L^102 * K, by positivity, ?_⟩
  intro a ha ha' u hu B hB hb k hk hm hc i j t
  by_cases he : a*δ ≤ energy k
  · obtain ⟨hr,hs⟩ := late_jitter_prices hB hk hm hδ ha he hc
    have hr₀ := div_nonneg ((mul_pos ha hδ).le.trans he) (show 0 ≤ radius k from norm_nonneg _)
    apply late_escape_prices (norm_nonneg _) hC hK ha hr₀ hr hs
    let R := energy k / radius k
    let A := 8 * 128^4 * R^16
    have hA : 0 ≤ A := by unfold A; positivity
    have hg := hardShiftMask_geometry c hB hb k hk hm
    have h := hj c t k i j (rescalePacket a u) (late_sample_measurable hF hu a)
      hg.2.1.1.ne' hg.1.2.2.1 (hg.2.2 i)
      (N * (2 * A * (D/a^3))) (by unfold N; positivity)
    refine (h ?_).trans_eq (by unfold C A R; ring)
    intro f n b b' hz hz'
    let g (q : ℝ) (s : Spins 2) := ∏ m : Fin 2, spinEntry c k i m q n (s m) (j m)
    let w (q : ℝ) (s : Spins 2) := rescalePacket a u (incoming c k i q n) s
    apply late_product_sum (g b) (g b') (w b) (w b') hA (abs_nonneg (b-b'))
    · exact fun s => late_spin_product c hB hb hk hm i hz hz' s j
    · exact fun s => hf ha ha' u hu hB hb hk hm hc i s n b b' hz.1 hz'.1
    · exact fun s => (hf ha ha' u hu hB hb hk hm hc i s n b' b hz'.1 hz.1).1
  · have hzero (z : Sample) : sample c k i j (rescalePacket a u) z = 0 := by
      unfold sample
      split
      · rename_i hz
        have hz' (s : Spins 2) : rescalePacket a u (incoming c k i z.1 z.2) s = 0 :=
          Classical.byContradiction fun h => he (late_sample_floor hB hb hk hm hP hl hF hu ha i hz.1.1 z.2 s h)
        simp only [hz', mul_zero, Finset.sum_const_zero]
      · rfl
    simp only [hzero, mul_zero, integral_zero, norm_zero, zero_mul]
    positivity

end QG.Scalar.Scattering
