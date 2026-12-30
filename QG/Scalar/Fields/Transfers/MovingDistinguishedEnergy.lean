import QG.Scalar.Fields.Transfers.MovingDistinguishedSector
import QG.Scalar.Fields.Transfers.MovingAdditiveGraphPrice
import QG.Boson.Removal.Bounded
import Mathlib.Analysis.Normed.Lp.lpSpace

/-! The direct sum of distinguished-leg removal rows on the original
physical energy graph. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Removal QG.Spectral
open private raw_add_ae raw_smul_ae from QG.Boson.Removal.Bounded

variable {H : Hilbert}

private theorem movingDistinguished_sector_pair {n : ℕ} {w : Space3 → ℝ}
    {u v : Sector n} (hu : SymmetricSector u) (hv : SymmetricSector v)
    (hV : ∀ᵐ k ∂volume, v k = ((∑ i, w (k i) : ℝ) : ℂ) • u k) :
    (sectorInner u v).re = ∫ p : Modes n, (∑ i, w (p.1 i)) * ‖u p.1 p.2‖ ^ 2 ∂dm n := by
  let F (p : Modes n) := conj (u p.1 p.2) * v p.1 p.2
  have hF : Integrable F (dm n) := (sector_memLp hu).star.integrable_mul (sector_memLp hv)
  have hI : (∫ p, F p ∂dm n) = sectorInner u v := by
    rw [dm, integral_prod _ hF]
    simp only [F, integral_count, sectorInner]
  rw [← hI]
  change RCLike.re (∫ p, F p ∂dm n) = _
  rw [← integral_re hF]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hV] with p hp
  have he : v p.1 p.2 = ((∑ i, w (p.1 i) : ℝ) : ℂ) * u p.1 p.2 := congrFun hp p.2
  change (conj (u p.1 p.2) * v p.1 p.2).re = _
  rw [he, ← mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re]

private theorem movingDistinguished_rows_normSq (S : Sectors H) {w : Space3 → ℝ}
    (hw : Measurable w) {M : ℝ} (hM : ∀ k, w k ∈ Set.Icc 0 M) {v y : H.E}
    (hy : Graph (Spectrum.operator ((sharpAdditiveObservable w hw).spectral S)) v y) :
    HasSum (fun n : ℕ => ∫ p, ‖movingDistinguishedWave w (S.wave (1+n) v) p‖^2
      ∂(dm 1).prod (dm n)) (⟪v,y⟫_ℂ).re := by
  have hG := ((sharpAdditiveObservable w hw).spectral_graph S freqMeas v y).mp hy
  let f (n : ℕ) := (sectorInner (S.wave n v) (S.wave n y)).re
  have h (n : ℕ) : f n = ∫ p : Modes n, (∑ i, w (p.1 i)) * ‖S.wave n v p.1 p.2‖ ^ 2 ∂dm n :=
    movingDistinguished_sector_pair (S.valid n v) (S.valid n y) (hG n)
  have h₀ : f 0 = 0 := by rw [h]; simp
  have hs : HasSum f (⟪v,y⟫_ℂ).re := Complex.hasSum_re (S.inner v y)
  have ht : HasSum (fun n => f (n+1)) (⟪v,y⟫_ℂ).re := by
    apply (hasSum_nat_add_iff (f := f) 1).mpr
    simpa only [Finset.sum_range_one,h₀,add_zero] using hs
  refine ht.congr_fun fun n => ?_
  rw [Nat.add_comm n 1, h, (movingDistinguished_sector_norm hw hM (S.valid (1+n) v)).2]

private theorem movingDistinguished_toLp_normSq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖^2 = ∫ p, ‖f p‖^2 ∂μ := by
  rw [Lp.norm_toLp, toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat,Real.rpow_two]
  rw [show (2 : ℝ)⁻¹ = 1/2 by norm_num, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

/-- The summed squared norm of the actual Cartesian distinguished
leg is precisely the expectation of its additive second quantization.
The vacuum contributes zero and every spectator sector is retained. -/
theorem movingDistinguished_energy_hasSum (S : Sectors H) {w : Space3 → ℝ}
    (hw : Measurable w) {M : ℝ} (hM : ∀ k, w k ∈ Set.Icc 0 M) {v y : H.E}
    (hy : Graph (Spectrum.operator ((sharpAdditiveObservable w hw).spectral S)) v y) :
    let row n := (movingDistinguished_sector_norm hw hM (S.valid (1+n) v)).1
    HasSum (fun n : ℕ => ‖(row n).toLp (movingDistinguishedWave w (S.wave (1+n) v))‖ ^ 2)
      (⟪v,y⟫_ℂ).re := by
  intro row
  exact (movingDistinguished_rows_normSq S hw hM hy).congr_fun fun _ =>
    movingDistinguished_toLp_normSq _

/-- A distinguished mode, and the original remaining occupation, with
Lebesgue momentum and counting spin measure on both slots. -/
abbrev MovingDistinguishedSpace :=
  lp (fun n : ℕ => Lp ℂ 2 ((dm 1).prod (dm n))) 2

/-- Removal of the weighted distinguished mode is a bounded linear
map after one free graph inverse. Its exact norm is the additive
energy expectation, and its bound is uniform in the spectator count. -/
theorem movingDistinguished_energy_extraction (S : Sectors H) {h : ℝ} (hh : 0 < h)
    {w : Space3 → ℝ} (hw : Measurable w) {M κ : ℝ} (hM : ∀ k, w k ∈ Set.Icc 0 M)
    (hκ : 0 ≤ κ) (hW : ∀ k, w k ≤ κ * (h * ‖k‖)) :
    let G := graphInverse (S.fock h).energy 1
    ∃ D : H.E →L[ℂ] MovingDistinguishedSpace,
      ‖D‖ ≤ Real.sqrt κ ∧
      (∀ v n, ((D v) n : Modes 1 × Modes n → ℂ) =ᵐ[(dm 1).prod (dm n)]
        movingDistinguishedWave w (S.wave (1+n) (G v))) ∧
      ∀ v y, Graph (Spectrum.operator ((sharpAdditiveObservable w hw).spectral S)) (G v) y →
        ‖D v‖^2 = (⟪G v,y⟫_ℂ).re := by
  let E := (S.fock h).energy
  let G := graphInverse E 1
  have hE := (S.energyScale hh).nonnegative
  have hG (v : H.E) : Graph (E.power 1) (G v) v := by
    simpa only [Nat.cast_one] using (graphInverse_iff hE 1 _ _).mpr (Eq.refl (G v))
  have hW' (k : Space3) : |w k| ≤ κ * (h * ‖k‖) := by
    rw [abs_of_nonneg (hM k).1]
    exact hW k
  choose y hy hP using fun v => moving_additive_energy_graph S hh hw hκ hW' 0
    (by simpa only [Nat.cast_zero, zero_add] using hG v)
  have hBound (v : H.E) : ‖y v‖ ≤ κ * ‖v‖ := by
    obtain ⟨z,hz,hzB⟩ := hP v
    exact (powerZero E _ _).mp (by simpa only [Nat.cast_zero] using hz) ▸ hzB
  let Q (v : H.E) (n : ℕ) : Modes 1 × Modes n → ℂ :=
    movingDistinguishedWave w (S.wave (1+n) (G v))
  let q (v : H.E) (n : ℕ) : MemLp (Q v n) 2 ((dm 1).prod (dm n)) :=
    (movingDistinguished_sector_norm hw hM (S.valid (1+n) (G v))).1
  let R (v : H.E) (n : ℕ) := (q v n).toLp (Q v n)
  have hSum (v : H.E) : HasSum (fun n => ‖R v n‖^2) (⟪G v,y v⟫_ℂ).re :=
    movingDistinguished_energy_hasSum S hw hM (hy v)
  have hRep (v : H.E) (n : ℕ) : (R v n : Modes 1 × Modes n → ℂ) =ᵐ[(dm 1).prod (dm n)] Q v n :=
    (q v n).coeFn_toLp
  let A : H.E →ₗ[ℂ] MovingDistinguishedSpace :=
    { toFun := fun v => ⟨R v, memℓp_gen (by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (hSum v).summable)⟩
      map_add' := by
        intro v u
        apply lp.ext
        funext n
        change R (v+u) n = R v n + R u n
        apply Lp.ext
        filter_upwards [hRep (v+u) n,hRep v n,hRep u n,Lp.coeFn_add (R v n) (R u n),
          raw_add_ae S 1 n (G v) (G u)] with p h₁ h₂ h₃ h₄ hp
        simp only [h₁,h₄,Pi.add_apply,h₂,h₃,Q,movingDistinguishedWave,map_add,hp,mul_add]
      map_smul' := by
        intro b v
        apply lp.ext
        funext n
        change R (b • v) n = b • R v n
        apply Lp.ext
        filter_upwards [hRep (b • v) n,hRep v n,Lp.coeFn_smul b (R v n),
          raw_smul_ae S 1 n b (G v)] with p h₁ h₂ h₃ hp
        simp only [h₁,h₃,Pi.smul_apply,h₂,Q,movingDistinguishedWave,map_smul,hp,smul_eq_mul]
        ring }
  have hNorm (v : H.E) : ‖A v‖^2 = (⟪G v,y v⟫_ℂ).re := by
    rw [← (hSum v).tsum_eq]
    change ‖A v‖^2 = ∑' i, ‖A v i‖^2
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) (A v)
  have hLinear (v : H.E) : ‖A v‖ ≤ Real.sqrt κ * ‖v‖ := by
    have hGv : ‖G v‖ ≤ ‖v‖ := powerExpansive hE zero_le_one (hG v)
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [hNorm,mul_pow,Real.sq_sqrt hκ]
    calc
      _ ≤ ‖⟪G v,y v⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖G v‖ * ‖y v‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (κ * ‖v‖) := mul_le_mul hGv (hBound v) (norm_nonneg _) (norm_nonneg _)
      _ = κ * ‖v‖^2 := by ring
  let D := A.mkContinuous (Real.sqrt κ) hLinear
  refine ⟨D,D.opNorm_le_bound (Real.sqrt_nonneg _) hLinear,hRep,?_⟩
  intro v z hz
  rw [graphUnique hz (hy v)]
  exact hNorm v

end QG.Scalar.Fields
