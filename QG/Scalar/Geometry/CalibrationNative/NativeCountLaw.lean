import QG.Boson.AmpSpace
import QG.Boson.Coordinates
import QG.Canonical.BlackHoles.FractionSymbol
import Mathlib.Probability.Distributions.Poisson.Basic

/-! Total occupation of the actual coherent columns, including spectators. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

namespace QG.Scalar.Geometry.NativeCountLaw
open ScalarModel Boson Recognition

private def sectors {H : Hilbert} {h : ℝ} (F : Fock H h) : Sectors H :=
  ⟨F.wave, F.valid, F.inner, F.full⟩

def countRate (f : Amp) : ℝ≥0 := ⟨(normAmp f)^2, sq_nonneg _⟩

private theorem coherent_sector {H : Hilbert} {h : ℝ} (F : Fock H h) {f : Amp}
    (hf : Amplitude f) (n : ℕ) :
    sectorInner (F.wave n (F.D f F.o)) (F.wave n (F.D f F.o)) =
      ((Real.exp (-(countRate f : ℝ)) * (countRate f : ℝ)^n / n.factorial : ℝ) : ℂ) := by
  have hColumn : F.D f F.o = Complex.exp (-pairAmp f f / 2) • F.expVec f := by
    rw [Fock.o, F.ordinary f 0 hf zero_amplitude, show pairAmp f 0 = 0 by simp [pairAmp],
      sub_zero, add_zero]
  rw [hColumn]
  have hWave := ((sectors F).wave_smul n (Complex.exp (-pairAmp f f / 2)) (F.expVec f)).trans
    ((F.exponential f hf n).mono fun k hk => congrArg (Complex.exp (-pairAmp f f / 2) • ·) hk)
  change F.wave n (Complex.exp (-pairAmp f f / 2) • F.expVec f) =ᵐ[volume]
    Complex.exp (-pairAmp f f / 2) • exponentialSector f n at hWave
  rw [sectorInner_congr hWave hWave, sector_smul_left, sector_smul_right, exponential_inner]
  have hr : pairAmp f f = ((countRate f : ℝ) : ℂ) := by rw [pair_norm_sq hf, ← Complex.ofReal_pow]; rfl
  rw [hr, ← Complex.exp_conj]
  push_cast
  rw [map_div₀, map_neg, Complex.conj_ofReal, map_ofNat, ← mul_assoc, ← Complex.exp_add]
  rw [show -(↑(countRate f : ℝ) : ℂ) / 2 + -↑(countRate f : ℝ) / 2 = -↑(countRate f : ℝ) by ring]
  ring

/-- The actual number law of a normalized coherent column uses the full
Fock number, including all modes outside a selected mesh. -/
theorem coherent_count_law {H : Hilbert} {h : ℝ} (F : Fock H h) {f : Amp} (hf : Amplitude f) :
    F.number.law (F.D f F.o) = (poissonMeasure (countRate f)).map (Nat.cast : ℕ → ℝ) := by
  classical
  let u := F.D f F.o
  ext B hB
  let := F.number.finite u
  have hFinite : ((poissonMeasure (countRate f)).map (Nat.cast : ℕ → ℝ)) B ≠ ∞ := measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal (measure_ne_top (F.number.law u) B), ← ENNReal.ofReal_toReal hFinite]
  congr 1
  change (F.number.law u).real B = ((poissonMeasure (countRate f)).map (Nat.cast : ℕ → ℝ)).real B
  rw [F.number.mass u B hB]
  let Y := F.number.P B u
  have hSum := Complex.hasSum_re (F.inner Y Y)
  rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    Complex.ofReal_re] at hSum
  have hTerm (n : ℕ) : (sectorInner (F.wave n Y) (F.wave n Y)).re =
      if (n : ℝ) ∈ B then Real.exp (-(countRate f : ℝ)) * (countRate f : ℝ)^n / n.factorial else 0 := by
    by_cases hn : (n : ℝ) ∈ B
    · have hEq : F.wave n Y =ᵐ[volume] F.wave n u := (F.count B hB n u).mono fun k hk => by simpa [hn] using hk
      rw [sectorInner_congr hEq hEq, ite_eq_left hn]
      exact congrArg Complex.re (coherent_sector F hf n)
    · have hEq : F.wave n Y =ᵐ[volume] 0 := (F.count B hB n u).mono fun k hk => by simpa [hn] using hk
      rw [sectorInner_congr hEq hEq, ite_eq_right hn]
      simp [sectorInner]
  rw [← hSum.tsum_eq]
  simp_rw [hTerm]
  have hIndicator : (∫ x, B.indicator (fun _ => (1 : ℝ)) x ∂(poissonMeasure (countRate f)).map (Nat.cast : ℕ → ℝ)) =
      ((poissonMeasure (countRate f)).map (Nat.cast : ℕ → ℝ)).real B := by
    rw [integral_indicator_const (1 : ℝ) hB, smul_eq_mul, mul_one]
  rw [← hIndicator, integral_map (measurable_of_countable (Nat.cast : ℕ → ℝ)).aemeasurable
    ((measurable_const.indicator hB).aestronglyMeasurable), integral_poissonMeasure]
  apply tsum_congr
  intro n
  by_cases hn : (n : ℝ) ∈ B <;> simp [hn, Set.indicator, smul_eq_mul]

end QG.Scalar.Geometry.NativeCountLaw
