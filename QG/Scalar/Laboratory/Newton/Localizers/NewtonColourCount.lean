import QG.Scalar.Integration.Splitting.RegisteredColourClip
import QG.Scalar.Integration.LocalTests.RegisteredColourInterval

/-! Uniform number compression of the registered Newton colour groups. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Recognition Spectral Scattering
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (colourStone_radialClip_uniform)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries (Interval)
open private stone_zero from QG.Scalar.Scattering.UpperClock.Operators.UpperGroupIntertwine
open private bbSub boundedSub from QG.Spectral.Continuous

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem rescaled_graphCore {H : Hilbert} (G G' : Spectrum H)
    {D : Set H.E} (hCore : IsGraphCore G.operator D) {b : ℂ} (hb : b ≠ 0)
    (hGraph : ∀ v w : H.E, Graph G'.operator v (b • w) ↔ Graph G.operator v w) :
    IsGraphCore G'.operator D := by
  let f : H.E × H.E → H.E × H.E := fun p => (p.1, b • p.2)
  have hf : Continuous f := by dsimp only [f]; fun_prop
  intro v w
  constructor
  · intro hw
    have he : b • (b⁻¹ • w) = w := smul_inv_smul₀ hb w
    have hw' : Graph G'.operator v (b • (b⁻¹ • w)) := by rwa [he]
    have h := (hCore v (b⁻¹ • w)).mp ((hGraph v _).mp hw')
    have hImage : f '' {p : H.E × H.E | p.1 ∈ D ∧ Graph G.operator p.1 p.2} ⊆
        {p : H.E × H.E | p.1 ∈ D ∧ Graph G'.operator p.1 p.2} := by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨hp.1, (hGraph _ _).mpr hp.2⟩
    simpa only [f, he] using
      closure_mono hImage (image_closure_subset_closure_image hf ⟨_, h, rfl⟩)
  · exact fun hw => graphMem.mpr (closure_minimal
      (t := (G'.operator.graph : Set (H.E × H.E)))
      (fun _ hp => graphMem.mp hp.2) (G'.real id measurable_id).isClosed hw)

private theorem interval_clip_bounded_time (c : Constants) {C : ℝ} (hC : 0 ≤ C)
    (r : ℕ) (T : ℝ) :
    ∃ R ≥ (1 : ℝ), ∀ {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
      {K : ℕ → ℕ → Op completedHilbert} {near D : ℕ → Op completedHilbert} {A : Set ℝ}
      (g : Interval c s visible first stage K near D C A) (t : ℝ), |t| ≤ T →
      ∀ L v, ‖radialClip (radialNumber (base c)) 0 L r (g.flow t v)‖ ≤
        R * ‖radialClip (radialNumber (base c)) 0 L r v‖ := by
  have hPrice : 0 ≤ max 0 T * (5 * C) := by positivity
  obtain ⟨R, hR, hClip⟩ := colourStone_radialClip_uniform c hPrice r 1
  refine ⟨R, hR, fun {_ _ _ _ _ _ _ _} g t ht L v => ?_⟩
  by_cases hZero : t = 0
  · rw [hZero, stone_zero g.stone]
    exact le_mul_of_one_le_left (norm_nonneg _) hR
  let q (e : ℝ) := t * e
  have hq : Measurable q := measurable_const.mul measurable_id
  let G : Spectrum completedHilbert := (marginal g.generator hq).spectral
  let U (u : ℝ) := g.flow (t * u)
  have hStone : Stone G U := by
    apply stoneOfGroup
    intro u w
    change g.flow (t * u) w = G.bounded (wave u) w
    have hwave : wave (t * u) = wave u ∘ q := by
      funext e
      simp only [wave, Function.comp_apply, q, mul_left_comm t u e, mul_assoc]
    rw [show g.flow (t * u) w = g.generator.bounded (wave (t * u)) w from g.stone.1 _ _,
      hwave, marginalBounded g.generator hq (waveBB u)]
  have hGraph (w y : completedHilbert.E) :
      Graph G.operator w ((t : ℂ) • y) ↔ Graph g.generator.operator w y :=
    (marginalGraph g.generator hq freqMeas w _).trans (scaledGraph g.generator hZero w y)
  have hCore := rescaled_graphCore g.generator G g.core (Complex.ofReal_ne_zero.mpr hZero) hGraph
  have hStep (n : ℕ) (w : completedHilbert.E) (hw : w ∈ collisionCore (base c))
      (hn : finiteCount (base c) n w) :
      ∃ y, Graph G.operator w y ∧ finiteCount (base c) (n + 1) y ∧
        ‖y‖ ≤ (max 0 T * (5 * C)) * ((n : ℝ) + 1) * ‖w‖ := by
    obtain ⟨y, hy, hyCount, hyNorm⟩ := g.step n w hw hn
    refine ⟨(t : ℂ) • y, (hGraph _ _).mpr hy, ?_, ?_⟩
    · let P : Op completedHilbert := (base c).F.number.P (Iic ((n + 1 : ℕ) : ℝ))
      have hy' : P y = y := hyCount
      change P ((t : ℂ) • y) = (t : ℂ) • y
      rw [map_smul, hy']
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      calc
        _ ≤ |t| * (5 * C * ((n : ℝ) + 1) * ‖w‖) :=
          mul_le_mul_of_nonneg_left hyNorm (abs_nonneg _)
        _ ≤ max 0 T * (5 * C * ((n : ℝ) + 1) * ‖w‖) :=
          mul_le_mul_of_nonneg_right (ht.trans (le_max_right ..)) (by positivity)
        _ = _ := by ring
  simpa only [U, mul_one] using hClip G U hStone hCore hStep L v

private theorem radialClip_input {H : Hilbert} (F : Spectral H ℕ) (a L r : ℕ)
    {v : H.E} (hv : F.P (Iic a) v = v) :
    ‖radialClip F 0 L r v‖ ≤ (1 + (a : ℝ)) ^ r * ‖v‖ := by
  have hSupport : ∀ᵐ k ∂(F.law v).restrict (Iic a), k ∈ Iic a :=
    ae_restrict_mem measurableSet_Iic
  rw [← projLaw F measurableSet_Iic, hv] at hSupport
  have hDom : ∀ᵐ k ∂F.law v, ‖radialClipSymbol 0 L r k‖ ≤
      (1 + (a : ℝ)) ^ r * ‖(1 : ℕ → ℂ) k‖ := by
    filter_upwards [hSupport] with k hk
    rw [radialClipSymbol_norm, zero_max, Nat.cast_add, Nat.cast_one,
      Pi.one_apply, norm_one, mul_one]
    exact pow_le_pow_left₀ (by positivity)
      (add_le_add_right (Nat.cast_le.mpr ((min_le_right L k).trans hk)) 1) r
  have hBB := radialClipSymbol_bb 0 L r
  obtain ⟨w, hw, hwNorm⟩ := graphOfDomination hBB.1 bbOne.1 (graphOne F v) (by positivity) hDom
  simpa only [graphUnique hw (graphBounded F hBB v), radialClip] using hwNorm

private theorem radialClip_tail {H : Hilbert} (F : Spectral H ℕ) (n r : ℕ) (v : H.E) :
    ‖v - F.P (Iic n) v‖ ≤ ((1 + (n : ℝ)) ^ r)⁻¹ * ‖radialClip F 0 n r v‖ := by
  have hPow : 0 < (1 + (n : ℝ)) ^ r := by positivity
  have hBB := radialClipSymbol_bb 0 n r
  have hi := indBB (measurableSet_Iic (a := n))
  have hDom : ∀ᵐ k ∂F.law v, ‖((1 : ℕ → ℂ) - ind (Iic n)) k‖ ≤
      ((1 + (n : ℝ)) ^ r)⁻¹ * ‖radialClipSymbol 0 n r k‖ := by
    apply ae_of_all
    intro k
    by_cases hk : k ≤ n
    · simpa [ind, hk] using
        mul_nonneg (inv_nonneg.mpr hPow.le) (norm_nonneg (radialClipSymbol 0 n r k))
    · simp [ind, hk, radialClipSymbol_norm, min_eq_left (le_of_lt (lt_of_not_ge hk)), hPow.ne']
  obtain ⟨w, hw, hwNorm⟩ := graphOfDomination (bbOne.1.sub hi.1) hBB.1
    (graphBounded F hBB v) (inv_nonneg.mpr hPow.le) hDom
  rw [graphUnique hw (graphBounded F (bbSub bbOne hi) v), boundedSub F bbOne hi,
    boundedOne, boundedInd F measurableSet_Iic] at hwNorm
  exact hwNorm

/-- A finite-count input has a polynomial number-compression error of every
natural order, with one constant for all registered intervals and `|t| ≤ T`. -/
theorem newton_colour_count (c : Constants) {C : ℝ} (hC : 0 ≤ C) (r : ℕ) (T : ℝ) :
    ∃ R ≥ (1 : ℝ), ∀ {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
      {K : ℕ → ℕ → Op completedHilbert} {near D : ℕ → Op completedHilbert} {A : Set ℝ}
      (g : Interval c s visible first stage K near D C A) (t : ℝ), |t| ≤ T →
      ∀ (a n : ℕ) (v : completedHilbert.E), finiteCount (base c) a v →
        let cut : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
        ‖g.flow t v - cut (g.flow t v)‖ ≤
          R * ((1 + (a : ℝ)) / (1 + (n : ℝ))) ^ r * ‖v‖ := by
  obtain ⟨R, hR, hClip⟩ := interval_clip_bounded_time c hC r T
  refine ⟨R, hR, fun {_ _ _ _ _ _ _ _} g t ht a n v hv => ?_⟩
  intro cut
  let F := radialNumber (base c)
  have hInput : F.P (Iic a) v = v := by rwa [radialNumber_P_Iic]
  have hWeight := (hClip g t ht n v).trans
    (mul_le_mul_of_nonneg_left (radialClip_input F a n r hInput) (zero_le_one.trans hR))
  have hCut : F.P (Iic n) = cut := radialNumber_P_Iic (base c) n
  rw [← hCut]
  calc
    _ ≤ ((1 + (n : ℝ)) ^ r)⁻¹ * ‖radialClip F 0 n r (g.flow t v)‖ := radialClip_tail F n r _
    _ ≤ ((1 + (n : ℝ)) ^ r)⁻¹ * (R * ((1 + (a : ℝ)) ^ r * ‖v‖)) :=
      mul_le_mul_of_nonneg_left hWeight (by positivity)
    _ = _ := by rw [div_pow, div_eq_mul_inv]; ring

end QG.Scalar.Laboratory
