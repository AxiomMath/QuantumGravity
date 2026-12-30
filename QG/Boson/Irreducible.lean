import QG.Boson.Joint
import QG.Boson.Free
import QG.Boson.PowerCore.Coefficients

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace
namespace QG.Boson
open ScalarModel Recognition

namespace Sectors

variable {H : Hilbert} (S : Sectors H)

private theorem coherent_commutant_pair (T : Op H)
    (hT : ∀ f : Amp, Amplitude f → ∀ v, T (S.displacement f v) = S.displacement f (T v))
    {f : Amp} (hf : Amplitude f) :
    ⟪S.vac, T (S.expVec f)⟫_ℂ = ⟪S.expVec (-f), T S.vac⟫_ℂ := by
  have he : ⟪S.vac, T (S.displacement f S.vac)⟫_ℂ =
      ⟪(S.displacement f).symm S.vac, T S.vac⟫_ℂ := by
    rw [hT f hf]
    calc
      _ = ⟪S.displacement f ((S.displacement f).symm S.vac),
          S.displacement f (T S.vac)⟫_ℂ := by rw [LinearIsometryEquiv.apply_symm_apply]
      _ = _ := LinearIsometryEquiv.inner_map_map _ _ _
  have hn : pairAmp (-f) (-f) = pairAmp f f := by simp [pairAmp]
  rw [S.displacement_symm hf, vac, S.displacement_vac hf, S.displacement_vac (amplitude_neg hf),
    map_smul, inner_smul_right, inner_smul_left, hn, ← Complex.exp_conj] at he
  simp only [map_div₀, map_neg, pair_conj f f, map_ofNat] at he
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) he

private theorem ray_coefficients {f : Amp} (hf : Amplitude f) {x y : H.E}
    (hxy : ∀ c : ℂ, ⟪x, S.expVec (c • f)⟫_ℂ = ⟪S.expVec (-(c • f)), y⟫_ℂ)
    (a : ℂ) (n : ℕ) :
    a ^ n * sectorInner (S.wave n x) (exponentialSector f n) =
      (-conj a) ^ n * sectorInner (exponentialSector f n) (S.wave n y) := by
  let L (j : ℕ) := sectorInner (S.wave j x) (exponentialSector f j)
  let R (j : ℕ) := sectorInner (exponentialSector f j) (S.wave j y)
  have hseries (t : ℝ) :
      HasSum (fun j => (a ^ j * L j - (-conj a) ^ j * R j) * (t : ℂ) ^ j) 0 := by
    let c := (t : ℂ) * a
    have hs := (S.inner x (S.expVec (c • f))).sub (S.inner (S.expVec (-(c • f))) y)
    rw [sub_eq_zero.mpr (hxy c)] at hs
    apply hs.congr_fun
    intro j
    have hw : S.wave j (S.expVec (-(c • f))) =ᵐ[volume]
        (-c) ^ j • exponentialSector f j := by
      rw [← neg_smul, ← exponential_scale]
      exact S.exponential (amplitude_smul _ hf) j
    rw [sectorInner_congr EventuallyEq.rfl (S.exponential (amplitude_smul c hf) j),
      sectorInner_congr hw EventuallyEq.rfl, exponential_scale, sector_smul_right, sector_smul_left]
    simp only [c, map_pow, map_neg, map_mul, Complex.conj_ofReal, ← mul_neg, mul_pow, L, R]
    ring
  exact sub_eq_zero.mp (power_coeff_zero_real hseries n)

private theorem imaginary_power (n : ℕ) (hn : n ≠ 0) :
    ∃ a : ℂ, a ^ n = Complex.I ∧ conj a ^ n = -Complex.I := by
  let a := Complex.exp ((Real.pi : ℂ) / (2 * (n : ℂ)) * Complex.I)
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have ha : a ^ n = Complex.I := by
    dsimp only [a]
    rw [← Complex.exp_nat_mul]
    calc
      _ = Complex.exp ((Real.pi : ℂ) / 2 * Complex.I) := by
        congr 1
        field_simp
      _ = _ := Complex.exp_pi_div_two_mul_I
  exact ⟨a, ha, by rw [← map_pow, ha, Complex.conj_I]⟩

private theorem ray_positive_coeff_zero {f : Amp} (hf : Amplitude f) {x y : H.E}
    (hxy : ∀ c : ℂ, ⟪x, S.expVec (c • f)⟫_ℂ = ⟪S.expVec (-(c • f)), y⟫_ℂ)
    {n : ℕ} (hn : n ≠ 0) :
    sectorInner (exponentialSector f n) (S.wave n y) = 0 := by
  let L := sectorInner (S.wave n x) (exponentialSector f n)
  let R := sectorInner (exponentialSector f n) (S.wave n y)
  have h₁ : L = (-1 : ℂ) ^ n * R := by
    simpa only [one_pow, one_mul, map_one] using S.ray_coefficients hf hxy 1 n
  obtain ⟨a, ha, hac⟩ := imaginary_power n hn
  have h₂ : Complex.I * L = -(((-1 : ℂ) ^ n * Complex.I) * R) := by
    have he : a ^ n * L = (-conj a) ^ n * R := S.ray_coefficients hf hxy a n
    rw [ha, ← neg_one_mul (conj a), mul_pow, hac] at he
    simpa only [mul_neg, neg_mul] using he
  have hz : Complex.I * (((-1 : ℂ) ^ n) * R) = 0 := by
    rw [h₁] at h₂
    linear_combination h₂ / 2
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left Complex.I_ne_zero)).resolve_left
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

/-- An operator commuting with every ordinary displacement acts by a scalar. -/
theorem ordinary_commutant (T : Op H)
    (hT : ∀ f : Amp, Amplitude f → ∀ v, T (S.displacement f v) = S.displacement f (T v)) :
    ∃ s : ℂ, ∀ v, T v = s • v := by
  have hz (n : ℕ) (hn : n ≠ 0) : S.wave n (T S.vac) =ᵐ[volume] 0 := by
    apply sector_zero_of_powers (S.valid n (T S.vac))
    intro f hf
    have h := S.ray_positive_coeff_zero hf (x := T.adjoint S.vac) (y := T S.vac)
      (fun c => by rw [T.adjoint_inner_left]; exact S.coherent_commutant_pair T hT (amplitude_smul c hf)) hn
    rw [exponential_factor, sector_smul_left, map_inv₀, Complex.conj_ofReal] at h
    exact (mul_eq_zero.mp h).resolve_left
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by positivity)).ne'))
  let s : ℂ := ⟪S.vac, T S.vac⟫_ℂ
  have hv : T S.vac = s • S.vac := vacuum_line (S.fock 1) _ hz
  have ht : T = s • ContinuousLinearMap.id ℂ H.E := by
    apply onTotal S.translate_total
    rintro ⟨f, hf⟩
    change T (S.displacement f S.vac) = s • S.displacement f S.vac
    rw [hT f hf, hv, map_smul]
  exact ⟨s, fun v => DFunLike.congr_fun ht v⟩

end Sectors
end QG.Boson
