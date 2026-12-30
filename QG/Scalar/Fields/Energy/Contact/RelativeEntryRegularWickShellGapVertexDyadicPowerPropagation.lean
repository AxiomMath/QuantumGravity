import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicPhysicalColourGroup
import QG.Spectral.Displacement

/-! Uniform power estimates pass through both strong limits in the physical colour group. -/

noncomputable section

open Filter NormedSpace Set MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel QG.Spectral QG.Recognition
open private exponentialGroup exponentialAction from QG.Scalar.Fields.Operators.PlateauFit

local instance colourPowerNormedAlgebraRat {H : Hilbert} : NormedAlgebra ℚ (Op H) := NormedAlgebra.restrictScalars ℚ ℂ _

/-- Uniform power graph balls are closed for strong convergence of Fock
vectors, by applying each bounded spectral cutoff before the limit. -/
theorem wickVertexDyadic_powerBound_strongLimit {H : Hilbert} (E : Spectrum H)
    (hE : E.nonnegative) {p : ℝ} (hp : 0 ≤ p)
    {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → H.E} {v : H.E} {C : ℝ}
    (hlim : Tendsto u l (𝓝 v)) (h : ∀ᶠ j in l, E.graphBound p (u j) C) :
    E.graphBound p v C := by
  apply graphBound_of_displacementPowerCuts E hE hp
  intro n _
  apply le_of_tendsto (((displacementPowerCut E p n).continuous.tendsto v).comp hlim).norm
  filter_upwards [h] with j hj
  obtain ⟨w, hw, hC⟩ := hj
  exact (displacementPowerCut_norm_le E hE hp n hw).trans hC

/-- A relative commutator controls any bounded graph cutoff along the
bounded approximating group, uniformly in the generator norm. -/
theorem wickVertexDyadic_boundedFlow_cutoffBound {H : Hilbert}
    (A : Op H) (hA : IsSelfAdjoint A) (D : Op H) {K : ℝ}
    (hComm : ∀ u : H.E, ‖D (A u) - A (D u)‖ ≤ K * ‖D u‖)
    (t : ℝ) (u : H.E) :
    ‖D (exp (((t : ℂ) * Complex.I) • A) u)‖ ≤ Real.exp (K * |t|) * ‖D u‖ := by
  rw [← Complex.real_smul, smul_assoc]
  change ‖D (exponentialGroup A hA t u)‖ ≤ _
  let v (s : ℝ) := exponentialGroup A hA (t*s) u
  let y (s : ℝ) := t • A (v s)
  have hv (s : ℝ) : HasDerivAt v (Complex.I • y s) s := by
    let B : Op H := t • (Complex.I • A)
    have hd := ((ContinuousLinearMap.apply ℂ H.E u).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      s (hasDerivAt_exp_smul_const (𝕂 := ℝ) B s)
    change HasDerivAt (fun a => exp (a • B) u) ((exp (s • B) * B) u) s at hd
    rw [((Commute.refl B).smul_left s).exp_left.eq] at hd
    have hEq (a : ℝ) : exp (a • B) u = v a := by
      change exp (a • (t • (Complex.I • A))) u = exp ((t*a) • (Complex.I • A)) u
      rw [smul_smul, mul_comm]
    simp only [mul_apply_eq_comp, hEq, B, smul_apply] at hd
    simpa only [y, smul_comm t Complex.I] using hd
  have hg : (everywhere (t • A)).IsFormalAdjoint (everywhere (t • A)) := by
    have hStar : IsSelfAdjoint (t • A) := by
      rw [IsSelfAdjoint, RCLike.real_smul_eq_coe_smul (K := ℂ), star_smul, hA.star_eq]
      simp
    intro a b
    change ⟪(t • A) (a : H.E), (b : H.E)⟫_ℂ = ⟪(a : H.E), (t • A) (b : H.E)⟫_ℂ
    nth_rw 1 [← hStar.star_eq]
    exact ContinuousLinearMap.adjoint_inner_left _ _ _
  let z (s : ℝ) := t • A (D (v s))
  have hz (s : ℝ) : Graph (everywhere (t • A)) (D (v s)) (z s) :=
    (everywhereGraph _).mpr rfl
  have he (s : ℝ) : ‖D (y s) - z s‖ ≤ (K * |t|) * ‖D (v s)‖ := by
    dsimp only [y, z]
    have hD : D (t • A (v s)) = t • D (A (v s)) := (D.restrictScalars ℝ).map_smul _ _
    rw [hD, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_comm K, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hComm (v s)) (abs_nonneg _)
  have hprop := boundedDisplacementGronwall hg D (fun s _ => (hv s).hasDerivWithinAt)
    (fun s _ => hz s) (fun s _ => he s) (t := 1) (by norm_num)
  have hv₀ : v 0 = u := by simp [v, exponentialGroup, exponentialAction]
  have hv₁ : v 1 = exponentialGroup A hA t u := by simp [v]
  rw [hv₀, hv₁, mul_one] at hprop
  exact hprop

/-- A uniform relative cutoff commutator controls the bounded approximant
at every signed time. The estimate uses the commutator constant and is
uniform in the norm of the approximating generator. -/
theorem wickVertexDyadic_boundedFlow_powerBound {H : Hilbert} (E : Spectrum H)
    (hE : E.nonnegative) {p : ℝ} (hp : 0 ≤ p) (A : Op H) (hA : IsSelfAdjoint A)
    {K : ℝ}
    (hComm : ∀ n, 0 < n → ∀ u : H.E, let D := displacementPowerCut E p n
      ‖D (A u) - A (D u)‖ ≤ K * ‖D u‖)
    (t : ℝ) {u w : H.E} (h : Graph (E.power p) u w) :
    E.graphBound p (exp (((t : ℂ) * Complex.I) • A) u) (Real.exp (K * |t|) * ‖w‖) := by
  apply graphBound_of_displacementPowerCuts E hE hp
  intro n hn
  exact (wickVertexDyadic_boundedFlow_cutoffBound A hA (displacementPowerCut E p n)
    (hComm n hn) t u).trans (mul_le_mul_of_nonneg_left (displacementPowerCut_norm_le E hE hp n h)
      (Real.exp_nonneg _))

/-- The same relative cutoff commutator bound at every energy window and
every square-block prefix suffices for the full signed group. The two
strong limits preserve the same constant. -/
theorem wickVertexDyadic_colourFlow_powerBound {H : Hilbert} (E : Spectrum H)
    (hE : E.nonnegative) {p : ℝ} (hp : 0 ≤ p) (A : ℕ → ℕ → Op H)
    (hA : ∀ M j, IsSelfAdjoint (A M j)) {K : ℝ}
    (hComm : ∀ M j n, 0 < n → ∀ u : H.E, let D := displacementPowerCut E p n
      ‖D (A M j u) - A M j (D u)‖ ≤ K * ‖D u‖)
    (W : ℕ → ℝ → Unitary H H) (V : ℝ → Unitary H H) (scale : ℝ)
    (hW : ∀ M (t : ℝ) (u : H.E), Tendsto
      (fun j => exp (((t : ℂ) * Complex.I) • A M j) u) atTop (𝓝 (W M t u)))
    (hV : ∀ t (u : H.E), Tendsto (fun M => W M (scale*t) u) atTop (𝓝 (V t u)))
    (t : ℝ) {u w : H.E} (hu : Graph (E.power p) u w) :
    E.graphBound p (V t u) (Real.exp ((K * |scale|) * |t|) * ‖w‖) := by
  rw [mul_assoc, ← abs_mul]
  apply wickVertexDyadic_powerBound_strongLimit E hE hp (hV t u)
  filter_upwards [] with M
  apply wickVertexDyadic_powerBound_strongLimit E hE hp (hW M (scale*t) u)
  filter_upwards [] with j
  exact wickVertexDyadic_boundedFlow_powerBound E hE hp (A M j) (hA M j)
    (hComm M j) (scale*t) hu

/-- The two strong limits preserve the same bounded cutoff estimate. -/
theorem wickVertexDyadic_colourFlow_cutoffBound {H : Hilbert} (A : ℕ → ℕ → Op H)
    (hA : ∀ M j, IsSelfAdjoint (A M j)) (D : Op H) {K : ℝ}
    (hComm : ∀ M j (u : H.E), ‖D (A M j u) - A M j (D u)‖ ≤ K * ‖D u‖)
    (W : ℕ → ℝ → Unitary H H) (V : ℝ → Unitary H H) (scale : ℝ)
    (hW : ∀ M (t : ℝ) (u : H.E), Tendsto
      (fun j => exp (((t : ℂ) * Complex.I) • A M j) u) atTop (𝓝 (W M t u)))
    (hV : ∀ t (u : H.E), Tendsto (fun M => W M (scale*t) u) atTop (𝓝 (V t u)))
    (t : ℝ) (u : H.E) : ‖D (V t u)‖ ≤ Real.exp ((K * |scale|) * |t|) * ‖D u‖ := by
  rw [mul_assoc, ← abs_mul]
  apply le_of_tendsto ((D.continuous.tendsto _).comp (hV t u)).norm
  filter_upwards [] with M
  apply le_of_tendsto ((D.continuous.tendsto _).comp (hW M (scale*t) u)).norm
  filter_upwards [] with j
  exact wickVertexDyadic_boundedFlow_cutoffBound (A M j) (hA M j) D
    (hComm M j) (scale*t) u

/-- A uniform estimate on dominated convergent cutoffs supplies the
maximal spectral graph, also for homogeneous powers. -/
theorem wickVertexDyadic_graph_of_cutoffBound {H : Hilbert} (E : Spectrum H)
    {f : ℝ → ℂ} (hf : Measurable f) (g : ℕ → ℝ → ℂ)
    (hg : ∀ n, IsBoundedBorel (g n))
    (hDom : ∀ (u : H.E) n, ∀ᵐ x ∂E.law u, ‖g n x‖ ≤ ‖f x‖)
    (hLim : ∀ u : H.E, ∀ᵐ x ∂E.law u, Tendsto (fun n => g n x) atTop (𝓝 (f x)))
    (V : Unitary H H) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ (u : H.E) n, ‖E.bounded (g n) (V u)‖ ≤ L * ‖E.bounded (g n) u‖)
    {u w : H.E} (hw : Graph (E.mult f) u w) :
    ∃ z, Graph (E.mult f) (V u) z ∧ ‖z‖ ≤ L * ‖w‖ := by
  apply graphOfCutBound (l := atTop) hf (fun n => (hg n).1) (hLim (V u))
  apply Frequently.of_forall
  intro n
  have hgn := graphBounded E (hg n) u
  have hle : ‖E.bounded (g n) u‖ ≤ ‖w‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [graphNorm E (hg n).1 hgn, graphNorm E hf hw]
    exact integral_mono_ae ((E.domain _ (hg n).1 u).mp hgn.choose)
      ((E.domain _ hf u).mp hw.choose)
      ((hDom u n).mono fun x hx => pow_le_pow_left₀ (norm_nonneg _) hx 2)
  exact ⟨_, graphBounded E (hg n) (V u), (h u n).trans
    (mul_le_mul_of_nonneg_left hle hL)⟩

end QG.Scalar.Fields
