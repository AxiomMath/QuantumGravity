import QG.Scalar.Measurements.Area.Modular.AreaWickAnnihilationDifference
import QG.Spectral.Powers

/-! A joint half-graph bound from the squared first-order row sums. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

variable {H : Hilbert}

/-- On the first graph domain, the unshifted diagonal and Hilbert norm
give the squared shifted half-graph norm. -/
theorem areaWick_halfGraph_diag {E : Spectrum H} (hE : E.nonnegative)
    {v y : H.E} (hy : Graph (E.power 1) v y) :
    ∃ z, Graph (E.power (1/2)) v z ∧ ‖z‖^2 = (⟪v, y⟫_ℂ).re := by
  obtain ⟨z, hz, _⟩ := powerMono hE (by norm_num : (1 : ℝ)/2 ≤ 1) hy
  have hzy := (powerProduct hE hz (1/2) y).mpr
    (by convert hy using 1; norm_num)
  have h := symmetricPair (symmetricOfSelfAdjoint (powerSelfAdjoint E (1/2))) hz hzy
  exact ⟨z, hz, (norm_sq_eq_re_inner (𝕜 := ℂ) z).trans (congrArg Complex.re h)⟩

/-- The signed phase difference pays its bare norm on the coherent rows
and the squared linear contraction on the differentiated rows. This
uses only the one-slot weighted removal sum. -/
theorem areaWick_phase_difference_halfGraph_of_rows (S : Sectors H) (B : WhiteBasis)
    (P : WickForm) (hLin : P.L = 0) (hScalar : P.r = 0) (t r : ℝ)
    {g : Amp} (hg : Amplitude g) (f : ℕ → Amp)
    (hf : ∀ i, Amplitude (f i)) (hShift : ∀ i, shift (f i) = 0)
    (X Y Z : ℕ → Spectrum H)
    (hX : ∀ i, Stone (X i) (fun s => S.displacement (s • f i)))
    (hY : ∀ i, Stone (Y i) (fun s => S.displacement (s • (Complex.I • f i))))
    (hZ : ∀ i, Stone (Z i) (fun s =>
      S.displacement (s • configuration ((P.translated (shift (Complex.I • f i))).drift 1))))
    {E : Spectrum H} (hE : E.nonnegative) {G ε : ℝ} {D : ℕ → ℝ} :
    let v := S.displacement g S.vac
    let w := wave t r • P.action S B t v - v
    ∀ {y : H.E}, Graph (E.power 1) w y → ‖w‖ ≤ ε →
      HasSum (fun i => ‖pairAmp (f i) g‖^2) G →
      (∀ i, ∃ a b d, Graph (X i).operator v a ∧ Graph (Y i).operator v b ∧
        Graph (Z i).operator v d ∧ ‖d‖^2 ≤ D i) →
      Summable D →
      (∀ a b : ℕ → H.E, (∀ i, Graph (X i).operator w (a i)) →
        (∀ i, Graph (Y i).operator w (b i)) →
        HasSum (fun i => ‖(1/2 : ℂ) • (b i - Complex.I • a i)‖^2)
          ((⟪w,y⟫_ℂ).re - ‖w‖^2)) →
      E.graphBound (1/2) w (Real.sqrt ((1 + 2 * G) * ε^2 + (t^2/2) * (∑' i, D i))) := by
  intro v w y hy hw hG hIn hD hRows
  choose a b d ha hb hd hdN using hIn
  choose a' b' ha' hb' hRow using fun i =>
    areaWick_phase_annihilation_difference S B P hLin hScalar t r (hf i) hg (hShift i)
      (hX i) (hY i) (hZ i) (ha i) (hb i) (hd i)
  let U := P.action S B t
  let γ := wave t r
  have hHalf : ‖(1/2 : ℂ)‖ = (1/2 : ℝ) := by norm_num [norm_div]
  have hPt (i : ℕ) : ‖(1/2 : ℂ) • (b' i - Complex.I • a' i)‖^2 ≤
      (2 * ε^2) * ‖pairAmp (f i) g‖^2 + (t^2 / 2) * D i := by
    rw [hRow i]
    change ‖pairAmp (f i) g • w - γ • U ((1/2 : ℂ) • (t • d i))‖^2 ≤ _
    have hA : ‖pairAmp (f i) g • w‖^2 ≤ ‖pairAmp (f i) g‖^2 * ε^2 := by
      rw [norm_smul, mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 2) (sq_nonneg _)
    have hB : ‖γ • U ((1/2 : ℂ) • (t • d i))‖^2 ≤ (t^2 / 4) * D i := by
      rw [norm_smul, show ‖γ‖ = 1 from waveNorm t r, one_mul, U.norm_map, norm_smul, hHalf,
        norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
      calc
        _ = (t^2 / 4) * ‖d i‖^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hdN i) (by positivity)
    calc
      _ ≤ (‖pairAmp (f i) g • w‖ + ‖γ • U ((1/2 : ℂ) • (t • d i))‖)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
      _ ≤ 2 * ‖pairAmp (f i) g • w‖^2 + 2 * ‖γ • U ((1/2 : ℂ) • (t • d i))‖^2 := by
        nlinarith [sq_nonneg (‖pairAmp (f i) g • w‖ - ‖γ • U ((1/2 : ℂ) • (t • d i))‖)]
      _ ≤ 2 * (‖pairAmp (f i) g‖^2 * ε^2) + 2 * ((t^2 / 4) * D i) :=
        add_le_add (mul_le_mul_of_nonneg_left hA (by norm_num)) (mul_le_mul_of_nonneg_left hB (by norm_num))
      _ = _ := by ring
  have hS := hRows a' b' ha' hb'
  have hTotal := ((hG.mul_left (2 * ε^2)).add (hD.hasSum.mul_left (t^2 / 2)))
  have hEn := hasSum_le hPt hS hTotal
  obtain ⟨z, hz, hzN⟩ := areaWick_halfGraph_diag hE hy
  refine ⟨z, hz, Real.le_sqrt_of_sq_le ?_⟩
  rw [hzN]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hw 2]

end QG.Scalar.Laboratory
