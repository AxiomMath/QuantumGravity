import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourEnergy
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourExpSpectral
import QG.Scalar.Scattering.Radial.OccupationRadialPhase

/-! The two spectral exponential conventions on the registered energy band. -/

noncomputable section

open Set MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Recognition Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Laboratory (newtonColourWeight)
open private colour_weight_bb from QG.Scalar.Laboratory.Newton.Localizers.NewtonColourEnergy
open private closingColourExpSymbol_borel from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourExpSpectral

set_option autoImplicit false

theorem newton_colour_exp_selfAdjoint (c : Constants) (D : ℝ) :
    IsSelfAdjoint ((base c).F.energy.bounded (closingColourExpSymbol D 1)) := by
  let E := (base c).F.energy
  change star (E.bounded (closingColourExpSymbol D 1)) = _
  rw [ContinuousLinearMap.star_eq_adjoint, boundedAdj E (closingColourExpSymbol_borel D zero_le_one)]
  congr 1
  funext e
  exact Complex.conj_ofReal _

theorem newton_colour_weight_selfAdjoint (c : Constants) {d : ℝ} (hd : 0 < d) (σ : ℝ) :
    IsSelfAdjoint ((base c).F.energy.bounded (newtonColourWeight d σ)) := by
  let E := (base c).F.energy
  change star (E.bounded (newtonColourWeight d σ)) = _
  rw [ContinuousLinearMap.star_eq_adjoint, boundedAdj E (colour_weight_bb hd σ)]
  congr 1
  funext e
  exact Complex.conj_ofReal _

theorem newton_colour_weight_finiteCount (c : Constants) {d : ℝ} (hd : 0 < d) (σ : ℝ)
    {n : ℕ} {v : (base c).H.E} (hv : finiteCount (base c) n v) :
    finiteCount (base c) n ((base c).F.energy.bounded (newtonColourWeight d σ) v) := by
  apply (finiteCount_iff n _).mpr
  intro m hm
  filter_upwards [fock_energy_bounded_wave (base c).F (colour_weight_bb hd σ) m v,
    (finiteCount_iff n v).mp hv m hm] with k hk hk₀
  rw [hk]
  change (base c).F.wave m v k = (0 : Spins m → ℂ) at hk₀
  rw [hk₀, smul_zero]
  rfl

theorem newton_colour_weight_support (c : Constants) {d : ℝ} (hd : 0 < d) (σ : ℝ)
    {v : (base c).H.E} (hv : (base c).F.energy.P (Icc (d / 4) (4 * d)) v = v) :
    let E := (base c).F.energy
    let W := E.bounded (newtonColourWeight d σ)
    E.P (Icc (d / 4) (4 * d)) (W v) = W v := by
  intro E W
  have hf := colour_weight_bb hd σ
  have hI : MeasurableSet (Icc (d / 4) (4 * d)) := measurableSet_Icc
  change E.P (Icc (d / 4) (4 * d)) (E.bounded (newtonColourWeight d σ) v) = _
  rw [← boundedInd E hI, boundedMul E (indBB hI) hf, mul_comm, ← boundedMul E hf (indBB hI),
    boundedInd E hI, hv]

/-- On the registered band the larger ceiling does not change the
positive exponential, and its product with the negative weight is the identity. -/
theorem newton_colour_exp_on_band (c : Constants) {d D : ℝ} (hd : 0 < d) (hD : 4 * d ≤ D)
    {v : (base c).H.E} (hv : (base c).F.energy.P (Icc (d / 4) (4 * d)) v = v) :
    let E := (base c).F.energy
    let G := E.bounded (closingColourExpSymbol D 1)
    let W (σ : ℝ) := E.bounded (newtonColourWeight d σ)
    G v = W 1 v ∧ G (W (-1) v) = v := by
  intro E G W
  let I := Icc (d / 4) (4 * d)
  let g := closingColourExpSymbol D 1
  let w := newtonColourWeight d
  have hI : MeasurableSet I := measurableSet_Icc
  have hg : IsBoundedBorel g := closingColourExpSymbol_borel D zero_le_one
  have hw : ∀ σ, IsBoundedBorel (w σ) := colour_weight_bb hd
  have hGe {e : ℝ} (he : e ∈ I) : g e = (Real.exp e : ℂ) := by
    simp only [g, closingColourExpSymbol, min_eq_left (he.2.trans hD), one_mul]
  have hWe (σ : ℝ) {e : ℝ} (he : e ∈ I) : w σ e = (Real.exp (σ * e) : ℂ) := by
    have he₀ := (div_nonneg hd.le (by norm_num : 0 ≤ (4 : ℝ))).trans he.1
    simp only [w, newtonColourWeight, max_eq_right he₀, min_eq_left he.2]
  have hCut (f : ℝ → ℂ) (hf : IsBoundedBorel f) :
      E.bounded f v = E.bounded (f * ind I) v := by
    rw [← boundedMul E hf (indBB hI), boundedInd E hI]
    exact congrArg (E.bounded f) hv.symm
  constructor
  · change E.bounded g v = E.bounded (w 1) v
    rw [hCut g hg, hCut (w 1) (hw 1)]
    congr 2
    funext e
    by_cases he : e ∈ I
    · simp only [Pi.mul_apply, hGe he, hWe 1 he, one_mul]
    · simp [ind, he]
  · change E.bounded g (E.bounded (w (-1)) v) = v
    have hProd : (g * w (-1)) * ind I = ind I := by
      funext e
      by_cases he : e ∈ I
      · simp only [Pi.mul_apply, hGe he, hWe (-1) he, ← Complex.ofReal_mul, ← Real.exp_add,
          neg_one_mul, add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]
      · simp [ind, he]
    rw [boundedMul E hg (hw (-1)), hCut _ (bbMul hg (hw (-1))), hProd, boundedInd E hI]
    exact hv

end QG.Scalar.Fields
