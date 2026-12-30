import QG.Spectral.Transport
import QG.Construction.Boundary
import QG.Recognition.Generators

/-! From the actual joint spectral resolution to translations and all
directional Stone graphs. Time in the end frame has the opposite sign
from a wait in the system. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Spectral
open ScalarModel Recognition

variable {H : Hilbert} {X : Type} [MeasurableSpace X] {hbar : ℝ}

/-- Bounded phases act unitarily on the same carrier. -/
def unitaryPhase (A : Spectral H X) {f : X → ℂ} (hf : IsBoundedBorel f)
    (hu : star f * f = 1) : Unitary H H where
  toFun := A.bounded f
  invFun := A.bounded (star f)
  left_inv v := by
    rw [boundedMul A (bbStar hf) hf, hu, boundedOne]
  right_inv v := by
    rw [boundedMul A hf (bbStar hf), mul_comm f, hu, boundedOne]
  map_add' := map_add _
  map_smul' := map_smul _
  norm_map' v := by
    have h := boundedPair A hf hf v v
    rw [hu, boundedOne, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast h)

/-- Dominated convergence for bounded multipliers on a fixed vector.
The convergence is needed only almost everywhere in that vector's law. -/
theorem boundedTendsto (A : Spectral H X) {ι : Type} {l : Filter ι}
    [l.IsCountablyGenerated] {u : ι → X → ℂ} {f : X → ℂ}
    (hu : ∀ i, IsBoundedBorel (u i)) (hf : IsBoundedBorel f) (v : H.E)
    {C : ℝ} (hb : ∀ᶠ i in l, ∀ᵐ x ∂A.law v, ‖u i x‖ ≤ C)
    (hl : ∀ᵐ x ∂A.law v, Tendsto (fun i => u i x) l (𝓝 (f x))) :
    Tendsto (fun i => A.bounded (u i) v) l (𝓝 (A.bounded f v)) := by
  let := A.finite v
  obtain ⟨D, hD⟩ := hf.2
  simp_rw [boundedEval A (hu _), boundedEval A hf]
  let rep : Represents (fromSpectral A).action v (A.law v) := (fromSpectral A).repr v
  apply (rep.iso.continuous.tendsto _).comp
  refine sqDominated (μ := A.law v) (fun i => bbLp _ (hu i)) (bbLp _ hf)
    (integrable_const ((C + D) ^ 2)) ?_ hl
  filter_upwards [hb] with i hi
  filter_upwards [hi] with x hx
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add hx (hD x))) 2

def translations (A : Spectral H Four) (hbar : ℝ) (a : Four) : Unitary H H :=
  unitaryPhase A (charBB hbar a) (by rw [← charNeg, ← charAdd, neg_add_cancel, charZero])

variable (A : Spectral H Four)

theorem translations_spectral (a : Four) (v : H.E) :
    translations A hbar a v = A.bounded (character hbar a) v := rfl

theorem translations_add (a b : Four) (v : H.E) :
    translations A hbar a (translations A hbar b v) = translations A hbar (a + b) v := by
  rw [translations_spectral, translations_spectral, translations_spectral,
    boundedMul _ (charBB _ _) (charBB _ _), charAdd]

theorem translations_zero (v : H.E) : translations A hbar 0 v = v := by
  rw [translations_spectral, charZero, boundedOne]

theorem translations_strong (v : H.E) :
    Continuous fun a => translations A hbar a v := by
  apply continuous_iff_continuousAt.mpr
  intro a
  refine boundedTendsto A (charBB hbar) (charBB hbar a) v (C := 1) ?_ ?_
  · exact Eventually.of_forall fun b => ae_of_all _ fun p => by
      rw [character, mul_comm, Complex.norm_exp_ofReal_mul_I]
  exact ae_of_all _ fun p =>
    (show Continuous fun b => character hbar b p by unfold character; fun_prop).tendsto a

/-- The generator on an arbitrary real line in the translation group. -/
theorem translations_derivative (a : Four) (v w : H.E) :
    HasDerivAt (fun t : ℝ => translations A hbar (t • a) v) (Complex.I • w) 0 ↔
      Graph (A.mult fun p => ((a.1 * p.1 - ⟪a.2, p.2⟫_ℝ) / hbar : ℝ)) v w := by
  let q (p : Four) := (a.1 * p.1 - ⟪a.2, p.2⟫_ℝ) / hbar
  have hq : Measurable q := by unfold q; fun_prop
  have he (t : ℝ) : character hbar (t • a) = wave t ∘ q := by
    funext p
    simp only [character, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_left,
      Function.comp_apply, wave, q, ← mul_div_assoc, mul_assoc, mul_sub]
  have hs : Stone (marginal A hq).spectral (fun t : ℝ => translations A hbar (t • a)) := by
    apply stoneOfGroup
    intro t u
    rw [translations_spectral, he, marginalBounded A hq (waveBB t)]
  exact (hs.2 v w).trans (marginalGraph A hq freqMeas v w)

theorem translations_coordinate (a : Four) {q : Four → ℝ} (hq : Measurable q)
    {c : ℝ} (hc : c ≠ 0) (h : ∀ p : Four, (a.1 * p.1 - ⟪a.2, p.2⟫_ℝ) / hbar = c * q p)
    (v w : H.E) :
    HasDerivAt (fun t : ℝ => translations A hbar (t • a) v) ((Complex.I * c) • w) 0 ↔
      Graph (A.mult fun p => (q p : ℂ)) v w := by
  have hm : Measurable (fun e : ℝ => ((c * e : ℝ) : ℂ)) := by fun_prop
  rw [mul_smul, translations_derivative]
  simp_rw [h]
  exact (marginalGraph A hq hm v _).symm.trans
    ((scaledGraph _ hc v w).trans (marginalGraph A hq freqMeas v w))

theorem translations_space (hh : 0 < hbar) (i : Axis) (v w : H.E) :
    HasDerivAt (fun t : ℝ => translations A hbar (0, t • axis i) v)
      ((-Complex.I / hbar) • w) 0 ↔ Graph (A.mult fun p => (p.2 i : ℂ)) v w := by
  have h := translations_coordinate (hbar := hbar) A (0, axis i)
    (q := fun p => p.2 i) (by fun_prop) (neg_ne_zero.mpr (inv_ne_zero hh.ne'))
    (by intro p; simp [axis, EuclideanSpace.inner_single_left, div_eq_mul_inv, mul_comm]) v w
  simpa [div_eq_mul_inv] using h

variable (F : Fock H hbar)

theorem translations_time (t : ℝ) (v : H.E) :
    translations F.charge hbar (-t, 0) v = F.free t v := by
  have h := transportMarginal (A := F.charge) (D := F.energy)
    (U := LinearIsometryEquiv.refl ℂ H.E) measurable_fst
    (fun s hs u => congrArg (fun T : Op H => T u) (F.totalEnergy s hs).symm)
  have he : character hbar (-t, 0) = forward hbar t ∘ Prod.fst := by
    ext p
    simp [character, forward, neg_div]
  rw [translations_spectral, he, ← marginalBounded F.charge measurable_fst (forwardBB _ _)]
  exact transportBounded h (forwardBB _ _) v

/-- Differentiation of the actual wait detects the whole energy graph. -/
theorem wait_derivative (hh : 0 < hbar) (v w : H.E) :
    HasDerivAt (fun t : ℝ => translations F.charge hbar (-t, 0) v)
      ((-Complex.I / hbar) • w) 0 ↔ Graph F.energy.operator v w := by
  rw [energyGraph]
  have h := translations_coordinate (hbar := hbar) F.charge (-1, 0) measurable_fst
    (neg_ne_zero.mpr (inv_ne_zero hh.ne'))
    (by intro p; simp [div_eq_mul_inv, mul_comm]) v w
  simpa [div_eq_mul_inv] using h

/-- The positive translation parameter has the positive energy sign. -/
theorem time_derivative (hh : 0 < hbar) (v w : H.E) :
    HasDerivAt (fun t : ℝ => translations F.charge hbar (t, 0) v)
      ((Complex.I / hbar) • w) 0 ↔ Graph F.energy.operator v w := by
  rw [energyGraph]
  have h := translations_coordinate (hbar := hbar) F.charge (1, 0) measurable_fst
    (inv_ne_zero hh.ne') (by intro p; simp [div_eq_mul_inv, mul_comm]) v w
  simpa [div_eq_mul_inv] using h

theorem free_derivative (hh : 0 < hbar) (v w : H.E) :
    HasDerivAt (fun t : ℝ => F.free t v) ((-Complex.I / hbar) • w) 0 ↔
      Graph F.energy.operator v w := by
  simp_rw [← translations_time]
  exact wait_derivative F hh v w

private theorem derivativeDomain {f : ℝ → H.E} {T : PartialOp H} {v : H.E} {c : ℂ}
    (hc : c ≠ 0) (h : ∀ w, HasDerivAt f (c • w) 0 ↔ Graph T v w) :
    DifferentiableAt ℝ f 0 ↔ v ∈ T.domain := by
  constructor
  · intro hd
    exact ((h (c⁻¹ • deriv f 0)).mp (by rw [smul_inv_smul₀ hc]; exact hd.hasDerivAt)).choose
  · intro hv
    exact ((h (T ⟨v, hv⟩)).mpr ⟨hv, rfl⟩).differentiableAt

/-- Existence of an arbitrary strong derivative tests the maximal domain. -/
theorem translations_domain (a : Four) (v : H.E) :
    DifferentiableAt ℝ (fun t : ℝ => translations A hbar (t • a) v) 0 ↔
      v ∈ (A.mult fun p => ((a.1 * p.1 - ⟪a.2, p.2⟫_ℝ) / hbar : ℝ)).domain :=
  derivativeDomain Complex.I_ne_zero (translations_derivative A a v)

theorem space_domain (hh : 0 < hbar) (i : Axis) (v : H.E) :
    DifferentiableAt ℝ (fun t : ℝ => translations A hbar (0, t • axis i) v) 0 ↔
      v ∈ (A.mult fun p => (p.2 i : ℂ)).domain :=
  derivativeDomain (div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hh.ne')) (translations_space A hh i v)

theorem time_domain (hh : 0 < hbar) (v : H.E) :
    DifferentiableAt ℝ (fun t : ℝ => translations F.charge hbar (t, 0) v) 0 ↔
      v ∈ F.energy.operator.domain :=
  derivativeDomain (div_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hh.ne'))
    (time_derivative F hh v)

theorem free_domain (hh : 0 < hbar) (v : H.E) :
    DifferentiableAt ℝ (fun t : ℝ => F.free t v) 0 ↔ v ∈ F.energy.operator.domain :=
  derivativeDomain (div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hh.ne')) (free_derivative F hh v)

theorem free_fixed {v : H.E} (hv : Graph F.energy.operator v 0) (t : ℝ) :
    F.free t v = v := by
  apply (boundedCongr F.energy (forwardBB hbar t) bbOne _).trans (boundedOne F.energy v)
  filter_upwards [(graphZero F.energy freqMeas).mp hv] with e he
  have hz : e = 0 := Complex.ofReal_eq_zero.mp he
  simp [hz, forward]

/-- The remaining data belong to the sector construction. -/
def freeOrbit (future : F.charge.P coneᶜ = 0) (normalized : ⟪F.o, F.o⟫_ℂ = 1)
    (zero : Graph F.energy.operator F.o 0)
    (unique : ∀ v, Graph F.energy.operator v 0 → ∃ s : ℂ, v = s • F.o) :
    Construction.FreeOrbit F where
  V := translations F.charge hbar
  spectral := translations_spectral _
  strong := translations_strong _
  future := future
  normalized := normalized
  stationary t := (translations_time F t _).trans (free_fixed F zero t)
  unique := unique

end QG.Spectral
