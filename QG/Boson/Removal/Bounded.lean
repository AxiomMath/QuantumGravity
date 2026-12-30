import QG.Boson.Removal
import QG.Boson.TripleBound
import QG.Boson.Coordinates
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! Bounded operators for kernels with a common spectator sector. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace
namespace QG.Boson.Removal
open ScalarModel

abbrev Kernel (d e : ℕ) :=
  ∀ n : ℕ, (Modes d × Modes e) × Modes n → ℂ

variable {H : Hilbert} (S : Sectors H) {d e : ℕ}

private abbrev kernelMeasure (d e n : ℕ) := ((dm d).prod (dm e)).prod (dm n)

private def integrand (M : Kernel d e) (v w : H.E) (n : ℕ)
    (p : (Modes d × Modes e) × Modes n) : ℂ :=
  M n p * conj (raw (S.wave (d + n) v) p.1.1 p.2) *
    raw (S.wave (e + n) w) p.1.2 p.2

private def term (M : Kernel d e) (v w : H.E) (n : ℕ) : ℂ :=
  ∫ p, integrand S M v w n p ∂kernelMeasure d e n

/-- The kernel matrix element obtained by summing over the shared spectator occupation. -/
def form (M : Kernel d e) (v w : H.E) : ℂ :=
  ∑' n, ∫ p, M n p * conj (raw (S.wave (d + n) v) p.1.1 p.2) *
    raw (S.wave (e + n) w) p.1.2 p.2 ∂((dm d).prod (dm e)).prod (dm n)

private theorem form_eq_tsum (M : Kernel d e) (v w : H.E) :
    form S M v w = ∑' n, term S M v w n := rfl

private def sectorMass (v : H.E) (k : ℕ) : ℝ :=
  (sectorInner (S.wave k v) (S.wave k v)).re

private theorem sectorMass_nonneg (v : H.E) (k : ℕ) : 0 ≤ sectorMass S v k := by
  rw [sectorMass, ← sector_integral_sq (S.valid k v)]
  exact integral_nonneg fun _ => sq_nonneg _

private theorem sum_sectorMass_le (v : H.E) (k : ℕ) (s : Finset ℕ) :
    (∑ n ∈ s, sectorMass S v (k + n)) ≤ ‖v‖ ^ 2 := by
  classical
  have hsum : HasSum (sectorMass S v) (‖v‖ ^ 2) := by
    have h := Complex.hasSum_re (S.inner v v)
    rwa [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, Complex.ofReal_re] at h
  calc
    _ = ∑ j ∈ s.image (k + ·), sectorMass S v j := by
      rw [Finset.sum_image (fun _ _ _ _ h => Nat.add_left_cancel h)]
    _ ≤ _ := hsum.tsum_eq ▸ hsum.summable.sum_le_tsum _ (fun j _ => sectorMass_nonneg S v j)

private theorem raw_measurable {k n : ℕ} {u : Sector (k + n)} (hu : SymmetricSector u) :
    AEStronglyMeasurable (fun p : Modes k × Modes n => raw u p.1 p.2) ((dm k).prod (dm n)) :=
  (((sector_memLp hu).comp_measurePreserving (join_preserving k n)).const_mul _).aestronglyMeasurable

private theorem sqrt_nine_mul {a b : ℝ} (h : b ≤ 9 * a) :
    Real.sqrt b ≤ 3 * Real.sqrt a := by
  calc
    _ ≤ Real.sqrt (9 * a) := Real.sqrt_le_sqrt h
    _ = _ := by rw [Real.sqrt_mul (by norm_num : 0 ≤ (9 : ℝ)), show Real.sqrt 9 = 3 by norm_num]

variable {M : Kernel d e} {D : Modes d × Modes e → ℂ} {ω : Space3 → ℝ}

private theorem term_bound (hd : d ≤ 2) (he : e ≤ 2) (hω : ∀ k, 0 ≤ ω k)
    (hm : Measurable ω) (hD : MemLp D 2 ((dm d).prod (dm e)))
    (hM : ∀ n, AEStronglyMeasurable (M n) (kernelMeasure d e n))
    (hb : ∀ n, ∀ᵐ p ∂kernelMeasure d e n,
      ‖M n p‖ ≤ ‖D p.1‖ * weight ω p.1.1 p.2 * weight ω p.1.2 p.2)
    (v w : H.E) (n : ℕ) :
    Integrable (integrand S M v w n) (kernelMeasure d e n) ∧
      ‖term S M v w n‖ ≤ (9 * Real.sqrt (∫ p, ‖D p‖ ^ 2 ∂(dm d).prod (dm e))) *
        (Real.sqrt (sectorMass S v (d + n)) * Real.sqrt (sectorMass S w (e + n))) := by
  obtain ⟨hg, hgv⟩ := weighted_removal_bound hd hω hm (S.valid (d + n) v)
  obtain ⟨hh, hhw⟩ := weighted_removal_bound he hω hm (S.valid (e + n) w)
  have hleft := (raw_measurable (S.valid (d + n) v)).comp_quasiMeasurePreserving
    (triple_fst_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n))
  have hright := (raw_measurable (S.valid (e + n) w)).comp_quasiMeasurePreserving
    (triple_snd_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n))
  have hz : AEStronglyMeasurable (integrand S M v w n) (kernelMeasure d e n) :=
    ((hM n).mul (Complex.continuous_conj.comp_aestronglyMeasurable hleft)).mul hright
  obtain ⟨hi, hle⟩ := triple_bound hg hh hD hz (by
    filter_upwards [hb n] with p hp
    have hwa : 0 ≤ weight ω p.1.1 p.2 := Real.sqrt_nonneg _
    have hwb : 0 ≤ weight ω p.1.2 p.2 := Real.sqrt_nonneg _
    simp only [integrand, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hwa, abs_of_nonneg hwb]
    calc
      _ ≤ (‖D p.1‖ * weight ω p.1.1 p.2 * weight ω p.1.2 p.2) *
          ‖raw (S.wave (d + n) v) p.1.1 p.2‖ * ‖raw (S.wave (e + n) w) p.1.2 p.2‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring)
  refine ⟨hi, hle.trans ?_⟩
  calc
    _ ≤ Real.sqrt (∫ p, ‖D p‖ ^ 2 ∂(dm d).prod (dm e)) *
        (3 * Real.sqrt (sectorMass S v (d + n))) *
        (3 * Real.sqrt (sectorMass S w (e + n))) := by
      gcongr
      · exact sqrt_nine_mul hgv
      · exact sqrt_nine_mul hhw
    _ = _ := by ring

private theorem form_bound (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ v w n, ‖term S M v w n‖ ≤ C *
      (Real.sqrt (sectorMass S v (d + n)) * Real.sqrt (sectorMass S w (e + n))))
    (v w : H.E) :
    Summable (fun n => ‖term S M v w n‖) ∧ ‖form S M v w‖ ≤ C * ‖v‖ * ‖w‖ := by
  have hsum (s : Finset ℕ) : (∑ n ∈ s, ‖term S M v w n‖) ≤ C * ‖v‖ * ‖w‖ := by
    calc
      _ ≤ ∑ n ∈ s, C * (Real.sqrt (sectorMass S v (d + n)) *
          Real.sqrt (sectorMass S w (e + n))) := Finset.sum_le_sum fun n _ => h v w n
      _ ≤ C * (Real.sqrt (∑ n ∈ s, sectorMass S v (d + n)) *
          Real.sqrt (∑ n ∈ s, sectorMass S w (e + n))) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le s
          (fun n => sectorMass_nonneg S v (d + n))
          (fun n => sectorMass_nonneg S w (e + n))) hC
      _ ≤ C * (Real.sqrt (‖v‖ ^ 2) * Real.sqrt (‖w‖ ^ 2)) := by
        gcongr <;> apply sum_sectorMass_le
      _ = _ := by rw [Real.sqrt_sq (norm_nonneg v), Real.sqrt_sq (norm_nonneg w), mul_assoc]
  have hs := summable_of_sum_le (fun n => norm_nonneg (term S M v w n)) hsum
  rw [form_eq_tsum]
  exact ⟨hs, (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_of_sum_le hsum)⟩

/-- Under the active majorant, every spectator integral exists and their series
converges absolutely. -/
theorem form_integrable_summable (hd : d ≤ 2) (he : e ≤ 2) (hω : ∀ k, 0 ≤ ω k)
    (hm : Measurable ω) (hD : MemLp D 2 ((dm d).prod (dm e)))
    (hM : ∀ n, AEStronglyMeasurable (M n) (((dm d).prod (dm e)).prod (dm n)))
    (hb : ∀ n, ∀ᵐ p ∂((dm d).prod (dm e)).prod (dm n),
      ‖M n p‖ ≤ ‖D p.1‖ * weight ω p.1.1 p.2 * weight ω p.1.2 p.2)
    (v w : H.E) :
    (∀ n, Integrable (fun p : (Modes d × Modes e) × Modes n =>
      M n p * conj (raw (S.wave (d + n) v) p.1.1 p.2) * raw (S.wave (e + n) w) p.1.2 p.2)
        (((dm d).prod (dm e)).prod (dm n))) ∧
    Summable (fun n => ‖∫ p, M n p * conj (raw (S.wave (d + n) v) p.1.1 p.2) *
      raw (S.wave (e + n) w) p.1.2 p.2 ∂((dm d).prod (dm e)).prod (dm n)‖) := by
  let C := 9 * Real.sqrt (∫ p, ‖D p‖ ^ 2 ∂(dm d).prod (dm e))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hn := term_bound S hd he hω hm hD hM hb
  exact ⟨fun n => (hn v w n).1, (form_bound S C hC (fun v w n => (hn v w n).2) v w).1⟩

private theorem raw_add_ae (k n : ℕ) (v w : H.E) :
    ∀ᵐ p ∂(dm k).prod (dm n),
      raw (S.wave (k + n) (v + w)) p.1 p.2 =
        raw (S.wave (k + n) v) p.1 p.2 + raw (S.wave (k + n) w) p.1 p.2 := by
  filter_upwards [ae_join (d := k) (n := n) (S.wave_add (k + n) v w)] with p hp
  simp only [raw, hp, Pi.add_apply, mul_add]

private theorem raw_smul_ae (k n : ℕ) (c : ℂ) (v : H.E) :
    ∀ᵐ p ∂(dm k).prod (dm n),
      raw (S.wave (k + n) (c • v)) p.1 p.2 =
        c * raw (S.wave (k + n) v) p.1 p.2 := by
  filter_upwards [ae_join (d := k) (n := n) (S.wave_smul (k + n) c v)] with p hp
  simp only [raw, hp, Pi.smul_apply, smul_eq_mul]
  ring

private def sesquilinearForm
    (hi : ∀ v w n, Integrable (integrand S M v w n) (kernelMeasure d e n))
    (hs : ∀ v w, Summable (term S M v w)) :
    H.E →ₗ⋆[ℂ] H.E →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (form S M)
    (by
      intro v₁ v₂ w
      simp only [form_eq_tsum]
      rw [← (hs v₁ w).tsum_add (hs v₂ w)]
      apply tsum_congr
      intro n
      simp only [term]
      rw [← integral_add (hi v₁ w n) (hi v₂ w n)]
      apply integral_congr_ae
      filter_upwards [triple_fst_quasiMeasurePreserving.ae (raw_add_ae S d n v₁ v₂)]
        with p hp
      simp only [integrand, hp, map_add]
      ring)
    (by
      intro c v w
      change form S M (c • v) w = conj c * form S M v w
      simp only [form_eq_tsum]
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      simp only [term]
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [triple_fst_quasiMeasurePreserving.ae (raw_smul_ae S d n c v)]
        with p hp
      simp only [integrand, hp, map_mul]
      ring)
    (by
      intro v w₁ w₂
      simp only [form_eq_tsum]
      rw [← (hs v w₁).tsum_add (hs v w₂)]
      apply tsum_congr
      intro n
      simp only [term]
      rw [← integral_add (hi v w₁ n) (hi v w₂ n)]
      apply integral_congr_ae
      filter_upwards [triple_snd_quasiMeasurePreserving.ae (raw_add_ae S e n w₁ w₂)]
        with p hp
      simp only [integrand, hp, mul_add])
    (by
      intro c v w
      change form S M v (c • w) = c * form S M v w
      simp only [form_eq_tsum]
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      simp only [term]
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [triple_snd_quasiMeasurePreserving.ae (raw_smul_ae S e n c w)]
        with p hp
      simp only [integrand, hp]
      ring)

/-- An active square-integrable majorant gives a bounded operator even when the kernel
depends on all spectator modes. -/
theorem bounded_form (hd : d ≤ 2) (he : e ≤ 2) (hω : ∀ k, 0 ≤ ω k)
    (hm : Measurable ω) (hD : MemLp D 2 ((dm d).prod (dm e)))
    (hM : ∀ n, AEStronglyMeasurable (M n) (((dm d).prod (dm e)).prod (dm n)))
    (hb : ∀ n, ∀ᵐ p ∂((dm d).prod (dm e)).prod (dm n),
      ‖M n p‖ ≤ ‖D p.1‖ * weight ω p.1.1 p.2 * weight ω p.1.2 p.2) :
    ∃ T : Op H, ‖T‖ ≤ 9 * Real.sqrt (∫ p, ‖D p‖ ^ 2 ∂(dm d).prod (dm e)) ∧
      ∀ v w, ⟪v,T w⟫_ℂ = form S M v w := by
  let C := 9 * Real.sqrt (∫ p, ‖D p‖ ^ 2 ∂(dm d).prod (dm e))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hn := term_bound S hd he hω hm hD hM hb
  have hf := form_bound (M := M) S C hC (fun v w n => (hn v w n).2)
  let B := sesquilinearForm S (fun v w n => (hn v w n).1) (fun v w => (hf v w).1.of_norm)
  let A := InnerProductSpace.continuousLinearMapOfBilin
    (B.mkContinuous₂ C (fun v w => (hf v w).2))
  let T := ContinuousLinearMap.adjoint A
  have hT (v w : H.E) : ⟪v,T w⟫_ℂ = form S M v w := by
    change ⟪v, ContinuousLinearMap.adjoint A w⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact InnerProductSpace.continuousLinearMapOfBilin_apply _ v w
  refine ⟨T, T.opNorm_le_bound hC ?_, hT⟩
  intro w
  by_cases hv : T w = 0
  · rw [hv, norm_zero]
    exact mul_nonneg hC (norm_nonneg _)
  · have hbnd := (hf (T w) w).2
    rw [← hT, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), pow_two, mul_right_comm] at hbnd
    exact le_of_mul_le_mul_right hbnd (norm_pos_iff.mpr hv)

end QG.Boson.Removal
