import QG.Scalar.Fields.Operators.Ordinary
import QG.Spectral.Calculus
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Ordinary Stone Gram forms on coherent inputs. -/

noncomputable section

open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral

set_option autoImplicit false

variable {H : Hilbert}

/-- The Gram of two ordinary Stone graph values on exponential vectors. -/
theorem labSplitGram (S : Sectors H) {f g u v : Amp}
    (hf : Amplitude f) (hg : Amplitude g) (hu : Amplitude u) (hv : Amplitude v)
    {F G : Spectrum H} (hF : Stone F (fun t => S.displacement (t • f)))
    (hG : Stone G (fun t => S.displacement (t • g))) {x y : H.E}
    (hx : Graph F.operator (S.expVec u) x) (hy : Graph G.operator (S.expVec v) y) :
    ⟪x, y⟫_ℂ =
      (pairAmp f g + (pairAmp u f - pairAmp f v) * (pairAmp g v - pairAmp u g)) *
        Complex.exp (pairAmp u v) := by
  obtain ⟨z, hz, hSymbol⟩ := ordinary_graph S hg hv hG
  have hzy : z = y := graphUnique hz hy
  subst z
  let D (t : ℝ) := S.displacement (t • f) (S.expVec u)
  let A (t : ℝ) := -Complex.I * ((t : ℂ) * pairAmp f g + pairAmp u g - pairAmp g v)
  let B (t : ℝ) := ⟪D t, S.expVec v⟫_ℂ
  have hForm (t : ℝ) : ⟪D t, y⟫_ℂ = A t * B t := by
    have ht : Amplitude ((t : ℂ) • f) := amplitude_smul _ hf
    change ⟪S.displacement ((t : ℂ) • f) (S.expVec u), y⟫_ℂ =
      A t * ⟪S.displacement ((t : ℂ) • f) (S.expVec u), S.expVec v⟫_ℂ
    rw [S.ordinary ht hu, inner_smul_left, inner_smul_left, hSymbol (amplitude_add ht hu),
      S.coherent_pair (amplitude_add ht hu) hv, pair_add_left ht hu hg, pair_smul_left,
      Complex.conj_ofReal]
    dsimp only [A]
    ring
  have hB₀ : B 0 = Complex.exp (pairAmp u v) := by
    simp only [B, D, zero_smul, S.displacement_zero, S.coherent_pair hu hv]
  have hB : HasDerivAt B
      ((pairAmp f v - pairAmp u f) * Complex.exp (pairAmp u v)) 0 := by
    have h := (S.displacement_derivative hf hu hv).star
    change HasDerivAt (fun t => conj ⟪S.expVec v, D t⟫_ℂ)
      (conj ((pairAmp v f - pairAmp f u) * Complex.exp (pairAmp v u))) 0 at h
    simpa only [B, inner_conj_symm, map_mul, map_sub, ← Complex.exp_conj, pair_conj] using h
  have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).ofReal_comp
  have hA : HasDerivAt A (-Complex.I * pairAmp f g) 0 := by
    simpa only [A, one_mul] using
      ((((ht.mul_const (pairAmp f g)).add_const (pairAmp u g)).sub_const
        (pairAmp g v)).const_mul (-Complex.I))
  have hD : HasDerivAt D (Complex.I • x) 0 := (hF.2 _ _).mpr hx
  have hDeriv : HasDerivAt (fun t => ⟪D t, y⟫_ℂ) (-Complex.I * ⟪x, y⟫_ℂ) 0 := by
    simpa only [inner_zero_right, zero_add, inner_smul_left, Complex.conj_I]
      using hD.inner ℂ (hasDerivAt_const (0 : ℝ) y)
  rw [show (fun t => ⟪D t, y⟫_ℂ) = (fun t => A t * B t) from funext hForm] at hDeriv
  have hEq := hDeriv.unique (hA.mul hB)
  simp only [A, hB₀, Complex.ofReal_zero, zero_mul, zero_add] at hEq
  apply mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero)
  rw [hEq]
  ring

/-- The ordinary vacuum Gram is the amplitude pairing. -/
theorem labSplitGram_vacuum (S : Sectors H) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g)
    {F G : Spectrum H} (hF : Stone F (fun t => S.displacement (t • f)))
    (hG : Stone G (fun t => S.displacement (t • g))) {x y : H.E}
    (hx : Graph F.operator S.vac x) (hy : Graph G.operator S.vac y) :
    ⟪x, y⟫_ℂ = pairAmp f g := by
  simpa [pairAmp] using labSplitGram S hf hg zero_amplitude zero_amplitude hF hG hx hy

/-- Subtract the vacuum pairing times the coherent overlap. -/
theorem labSplitGram_sub_vacuum (S : Sectors H) {f g u v : Amp}
    (hf : Amplitude f) (hg : Amplitude g) (hu : Amplitude u) (hv : Amplitude v)
    {F G : Spectrum H} (hF : Stone F (fun t => S.displacement (t • f)))
    (hG : Stone G (fun t => S.displacement (t • g))) {x y x₀ y₀ : H.E}
    (hx : Graph F.operator (S.expVec u) x) (hy : Graph G.operator (S.expVec v) y)
    (hx₀ : Graph F.operator S.vac x₀) (hy₀ : Graph G.operator S.vac y₀) :
    ⟪x, y⟫_ℂ - ⟪x₀, y₀⟫_ℂ * Complex.exp (pairAmp u v) =
      (pairAmp u f - pairAmp f v) * (pairAmp g v - pairAmp u g) *
        Complex.exp (pairAmp u v) := by
  rw [labSplitGram S hf hg hu hv hF hG hx hy, labSplitGram_vacuum S hf hg hF hG hx₀ hy₀,
    add_mul, add_sub_cancel_left]

end QG.Scalar.Fields
