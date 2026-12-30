import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Tactic

/-! Closedness and standardness of the exact sum of an interval space and a
low-band real space. The propagation estimates are on the original carrier. -/

open Filter Set
open scoped InnerProductSpace Topology

noncomputable section

namespace QG.Scalar.Laboratory.Enlargement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The dense-domain condition for a real space on a complex Hilbert space. -/
def complexDomain (H : Submodule ℝ E) : Set E :=
  {v | ∃ f ∈ H, ∃ g ∈ H, f + Complex.I • g = v}

/-- The two real coordinates have trivial kernel. -/
def Separated (H : Submodule ℝ E) : Prop :=
  ∀ f ∈ H, ∀ g ∈ H, f + Complex.I • g = 0 → f = 0 ∧ g = 0

/-- Quantitative propagation of the complex combinations of interval labels. -/
def ComplexPropagation (H : Submodule ℝ E) (P : E →L[ℂ] E) (B α : ℝ) : Prop :=
  ∀ f ∈ H, ∀ g ∈ H,
    ‖f + Complex.I • g‖ ≤ Real.exp B * (‖f‖ + ‖g‖) ^ (1 - α) *
      ‖P (f + Complex.I • g)‖ ^ α

theorem realPropagation_of_complex {H : Submodule ℝ E} {P : E →L[ℂ] E} {B α : ℝ}
    (hα : 0 < α) (hα₁ : α ≤ 1) (hProp : ComplexPropagation H P B α) :
    ∀ f ∈ H, ‖f‖ ≤ Real.exp (B / α) * ‖P f‖ := by
  intro f hf
  by_cases hz : f = 0
  · simp [hz]
  have h := hProp f hf 0 H.zero_mem
  simp only [smul_zero, add_zero, norm_zero] at h
  have hpow : ‖f‖ ^ (1 - α) * ‖f‖ ^ α = ‖f‖ := by
    rw [← Real.rpow_add_of_nonneg (norm_nonneg f) (sub_nonneg.mpr hα₁) hα.le,
      sub_add_cancel, Real.rpow_one]
  have hdiv : ‖f‖ ^ α ≤ Real.exp B * ‖P f‖ ^ α := by
    refine le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) (1 - α))
    rw [hpow]
    calc
      ‖f‖ ≤ Real.exp B * ‖f‖ ^ (1 - α) * ‖P f‖ ^ α := h
      _ = ‖f‖ ^ (1 - α) * (Real.exp B * ‖P f‖ ^ α) := by ring
  have hproduct : (Real.exp (B / α) * ‖P f‖) ^ α = Real.exp B * ‖P f‖ ^ α := by
    rw [Real.mul_rpow (Real.exp_nonneg _) (norm_nonneg _), ← Real.exp_mul,
      div_mul_cancel₀ _ hα.ne']
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hα).mp (by rwa [hproduct])

theorem summand_bounds {H C_R : Submodule ℝ E} {P : E →L[ℂ] E} {A : ℝ}
    (hA : 0 ≤ A) (hContract : ∀ v, ‖P v‖ ≤ ‖v‖)
    (hReal : ∀ f ∈ H, ‖f‖ ≤ A * ‖P f‖) (hLow : ∀ c ∈ C_R, P c = 0)
    {f c : E} (hf : f ∈ H) (hc : c ∈ C_R) :
    ‖f‖ ≤ A * ‖f + c‖ ∧ ‖c‖ ≤ (1 + A) * ‖f + c‖ := by
  have hPc : P (f + c) = P f := by rw [map_add, hLow c hc, add_zero]
  have hf' := (hReal f hf).trans (mul_le_mul_of_nonneg_left
    (hPc ▸ hContract (f + c)) hA)
  refine ⟨hf', ?_⟩
  calc
    ‖c‖ = ‖f + c - f‖ := by congr 1; abel
    _ ≤ ‖f + c‖ + ‖f‖ := norm_sub_le _ _
    _ ≤ (1 + A) * ‖f + c‖ := by rw [add_mul, one_mul]; exact add_le_add_right hf' _

theorem sum_disjoint {H C_R : Submodule ℝ E} {P : E →L[ℂ] E} {A : ℝ}
    (hReal : ∀ f ∈ H, ‖f‖ ≤ A * ‖P f‖) (hLow : ∀ c ∈ C_R, P c = 0) :
    Disjoint H C_R := by
  rw [disjoint_iff]
  apply le_antisymm
  · intro v hv
    have h := hReal v hv.1
    rw [hLow v hv.2, norm_zero, mul_zero] at h
    exact (Submodule.mem_bot ℝ).mpr (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  · exact bot_le

theorem sum_closed [CompleteSpace E] {H C_R : Submodule ℝ E}
    {P : E →L[ℂ] E} {A : ℝ} (hA : 0 < A)
    (hH : IsClosed (H : Set E)) (hC : IsClosed (C_R : Set E))
    (hReal : ∀ f ∈ H, ‖f‖ ≤ A * ‖P f‖) (hLow : ∀ c ∈ C_R, P c = 0) :
    IsClosed ((H ⊔ C_R : Submodule ℝ E) : Set E) := by
  apply isSeqClosed_iff_isClosed.mp
  intro x y hx hxy
  have hx' (n : ℕ) : ∃ f ∈ H, ∃ c ∈ C_R, f + c = x n := Submodule.mem_sup.mp (hx n)
  choose f hf c hc hfc using hx'
  have hpCauchy : CauchySeq (fun n => P (x n)) :=
    (P.continuous.continuousAt.tendsto.comp hxy).cauchySeq
  have hp (n : ℕ) : P (x n) = P (f n) := by rw [← hfc n, map_add, hLow _ (hc n), add_zero]
  have hfCauchy : CauchySeq f := by
    rw [Metric.cauchySeq_iff] at hpCauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hpCauchy (ε / A) (div_pos hε hA)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hh := hReal (f m - f n) (H.sub_mem (hf m) (hf n))
    rw [map_sub, ← hp m, ← hp n, ← dist_eq_norm, ← dist_eq_norm] at hh
    exact hh.trans_lt (by
      calc
        A * dist (P (x m)) (P (x n)) < A * (ε / A) :=
          mul_lt_mul_of_pos_left (hN m hm n hn) hA
        _ = ε := by rw [mul_comm, div_mul_cancel₀ _ hA.ne'])
  obtain ⟨yH, hyH⟩ := cauchySeq_tendsto_of_complete hfCauchy
  have hyC : Tendsto c atTop (𝓝 (y - yH)) := by
    have hceq : c = fun n => x n - f n := funext fun n => by rw [← hfc n]; abel
    rw [hceq]
    exact hxy.sub hyH
  exact Submodule.mem_sup.mpr ⟨yH, hH.mem_of_tendsto hyH (Eventually.of_forall hf),
    y - yH, hC.mem_of_tendsto hyC (Eventually.of_forall hc), by abel⟩

/-- Isotropy in the complex one-particle inner product. -/
def Isotropic (C_R : Submodule ℝ E) : Prop :=
  ∀ x ∈ C_R, ∀ y ∈ C_R, (⟪x, y⟫_ℂ).im = 0

theorem isotropic_norm_sq {C_R : Submodule ℝ E} (hIsot : Isotropic C_R)
    {x y : E} (hx : x ∈ C_R) (hy : y ∈ C_R) :
    ‖x + Complex.I • y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [norm_add_sq (𝕜 := ℂ), inner_smul_right, norm_smul, Complex.norm_I]
  change ‖x‖ ^ 2 + 2 * (Complex.I * ⟪x, y⟫_ℂ).re + (1 * ‖y‖) ^ 2 = _
  rw [Complex.mul_re, Complex.I_re, Complex.I_im, hIsot x hx y hy]
  ring

theorem sum_separated {H C_R : Submodule ℝ E} {P : E →L[ℂ] E} {B α : ℝ}
    (hα : 0 < α) (hH : Separated H) (hIsot : Isotropic C_R)
    (hProp : ComplexPropagation H P B α) (hLow : ∀ c ∈ C_R, P c = 0) :
    Separated (H ⊔ C_R) := by
  intro x hx y hy heq
  obtain ⟨f, hf, c, hc, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨g, hg, d, hd, rfl⟩ := Submodule.mem_sup.mp hy
  have hsplit : (f + Complex.I • g) + (c + Complex.I • d) = 0 := by
    rw [smul_add] at heq
    convert heq using 1
    abel
  have hP := congrArg P hsplit
  have hLow' : P (c + Complex.I • d) = 0 := by
    rw [map_add, map_smul, hLow _ hc, hLow _ hd, smul_zero, add_zero]
  rw [map_add, hLow', add_zero, map_zero] at hP
  have hg0 := hProp f hf g hg
  rw [hP, norm_zero, Real.zero_rpow hα.ne', mul_zero] at hg0
  have hfg := norm_eq_zero.mp (le_antisymm hg0 (norm_nonneg _))
  obtain ⟨rfl, rfl⟩ := hH f hf g hg hfg
  simp only [smul_zero, add_zero, zero_add] at hsplit
  have hh := isotropic_norm_sq hIsot hc hd
  rw [hsplit, norm_zero] at hh
  have hc0 : c = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg c, sq_nonneg ‖d‖])
  have hd0 : d = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg d, sq_nonneg ‖c‖])
  simp [hc0, hd0]

theorem sum_complexDomain_dense {H C_R : Submodule ℝ E}
    (hH : Dense (complexDomain H)) : Dense (complexDomain (H ⊔ C_R)) :=
  hH.mono (by
    rintro v ⟨f, hf, g, hg, rfl⟩
    exact ⟨f, Submodule.mem_sup_left hf, g, Submodule.mem_sup_left hg, rfl⟩)

/-- The real-space Tomita graph on the original carrier. -/
def tomitaGraph (H : Submodule ℝ E) : Set (E × E) :=
  {p | ∃ f ∈ H, ∃ g ∈ H, p.1 = f + Complex.I • g ∧ p.2 = f - Complex.I • g}

private def graphReal (p : E × E) : E := (2 : ℂ)⁻¹ • (p.1 + p.2)

private def graphImag (p : E × E) : E := (-Complex.I / 2) • (p.1 - p.2)

private theorem graphReal_pair (f g : E) :
    graphReal (f + Complex.I • g, f - Complex.I • g) = f := by
  unfold graphReal
  change (2 : ℂ)⁻¹ • ((f + Complex.I • g) + (f - Complex.I • g)) = f
  have h : (f + Complex.I • g) + (f - Complex.I • g) = f + f := by abel
  rw [h, ← two_smul ℂ, smul_smul]
  norm_num

private theorem graphImag_pair (f g : E) :
    graphImag (f + Complex.I • g, f - Complex.I • g) = g := by
  unfold graphImag
  change (-Complex.I / 2) • ((f + Complex.I • g) - (f - Complex.I • g)) = g
  have h : (f + Complex.I • g) - (f - Complex.I • g) =
      Complex.I • g + Complex.I • g := by abel
  rw [h, ← two_smul ℂ, smul_smul, smul_smul]
  have hcoeff : (-Complex.I / 2 * 2 * Complex.I) = 1 := by
    calc
      _ = -(Complex.I * Complex.I) := by ring
      _ = 1 := by rw [Complex.I_mul_I, neg_neg]
  rw [hcoeff, one_smul]

private theorem graph_reconstruct (p : E × E) :
    graphReal p + Complex.I • graphImag p = p.1 ∧
      graphReal p - Complex.I • graphImag p = p.2 := by
  have hcoeff : Complex.I * (-Complex.I / 2) = (2 : ℂ)⁻¹ := by
    calc
      _ = -(Complex.I * Complex.I) / 2 := by ring
      _ = (2 : ℂ)⁻¹ := by rw [Complex.I_mul_I, neg_neg, one_div]
  unfold graphReal graphImag
  rw [smul_smul, hcoeff, ← smul_add, ← smul_sub]
  have hAdd : (p.1 + p.2) + (p.1 - p.2) = p.1 + p.1 := by abel
  have hSub : (p.1 + p.2) - (p.1 - p.2) = p.2 + p.2 := by abel
  rw [hAdd, hSub, ← two_smul ℂ p.1, ← two_smul ℂ p.2, smul_smul, smul_smul]
  norm_num

private theorem mem_tomitaGraph_iff (H : Submodule ℝ E) (p : E × E) :
    p ∈ tomitaGraph H ↔ graphReal p ∈ H ∧ graphImag p ∈ H := by
  constructor
  · rintro ⟨f, hf, g, hg, h₁, h₂⟩
    have hp : p = (f + Complex.I • g, f - Complex.I • g) := Prod.ext h₁ h₂
    rw [hp, graphReal_pair, graphImag_pair]
    exact ⟨hf, hg⟩
  · intro h
    exact ⟨graphReal p, h.1, graphImag p, h.2,
      (graph_reconstruct p).1.symm, (graph_reconstruct p).2.symm⟩

theorem tomitaGraph_closed {H : Submodule ℝ E} (hH : IsClosed (H : Set E)) :
    IsClosed (tomitaGraph H) := by
  have hRe : Continuous (graphReal : E × E → E) := by unfold graphReal; fun_prop
  have hIm : Continuous (graphImag : E × E → E) := by unfold graphImag; fun_prop
  have h : tomitaGraph H = graphReal ⁻¹' (H : Set E) ∩ graphImag ⁻¹' (H : Set E) :=
    Set.ext (mem_tomitaGraph_iff H)
  rw [h]
  exact (hH.preimage hRe).inter (hH.preimage hIm)

theorem tomitaGraph_single_valued {H : Submodule ℝ E} (hH : Separated H)
    {v w w' : E} (hw : (v, w) ∈ tomitaGraph H) (hw' : (v, w') ∈ tomitaGraph H) :
    w = w' := by
  obtain ⟨f, hf, g, hg, hv, rfl⟩ := hw
  obtain ⟨f', hf', g', hg', hv', rfl⟩ := hw'
  have hdiff : (f - f') + Complex.I • (g - g') = 0 := by
    rw [smul_sub]
    calc
      _ = (f + Complex.I • g) - (f' + Complex.I • g') := by abel
      _ = 0 := sub_eq_zero.mpr (hv.symm.trans hv')
  obtain ⟨heqf, heqg⟩ := hH _ (H.sub_mem hf hf') _ (H.sub_mem hg hg') hdiff
  simp only [sub_eq_zero.mp heqf, sub_eq_zero.mp heqg]

theorem tomitaGraph_domain (H : Submodule ℝ E) :
    Prod.fst '' tomitaGraph H = complexDomain H := by
  ext v
  constructor
  · rintro ⟨⟨v', w⟩, ⟨f, hf, g, hg, hv, _⟩, h⟩
    exact ⟨f, hf, g, hg, hv.symm.trans h⟩
  · rintro ⟨f, hf, g, hg, rfl⟩
    exact ⟨(f + Complex.I • g, f - Complex.I • g), ⟨f, hf, g, hg, rfl, rfl⟩, rfl⟩

theorem tomitaGraph_involution {H : Submodule ℝ E} {v w : E}
    (h : (v, w) ∈ tomitaGraph H) : (w, v) ∈ tomitaGraph H := by
  obtain ⟨f, hf, g, hg, rfl, rfl⟩ := h
  exact ⟨f, hf, -g, H.neg_mem hg, by simp [sub_eq_add_neg], by simp⟩

/-- The literal real sum is closed and direct. Its real-space Tomita graph
is single-valued and closed on a dense domain in the original Hilbert space. -/
theorem standard_sum [CompleteSpace E] {H C_R : Submodule ℝ E}
    {P : E →L[ℂ] E} {B α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1)
    (hH : IsClosed (H : Set E)) (hC : IsClosed (C_R : Set E))
    (hSep : Separated H) (hDense : Dense (complexDomain H))
    (hIsot : Isotropic C_R) (hProp : ComplexPropagation H P B α)
    (hLow : ∀ c ∈ C_R, P c = 0) :
    let H_R := H ⊔ C_R
    Disjoint H C_R ∧ IsClosed (H_R : Set E) ∧ Separated H_R ∧
    IsClosed (tomitaGraph H_R) ∧ Dense (Prod.fst '' tomitaGraph H_R) ∧
    ∀ ⦃v w w' : E⦄, (v, w) ∈ tomitaGraph H_R → (v, w') ∈ tomitaGraph H_R → w = w' := by
  intro H_R
  have hReal := realPropagation_of_complex hα hα₁ hProp
  have hClosed := sum_closed (Real.exp_pos (B / α)) hH hC hReal hLow
  have hSeparated := sum_separated hα hSep hIsot hProp hLow
  refine ⟨sum_disjoint hReal hLow, hClosed, hSeparated, tomitaGraph_closed hClosed, ?_,
    fun _ _ _ hw hw' => tomitaGraph_single_valued hSeparated hw hw'⟩
  rw [tomitaGraph_domain]
  exact sum_complexDomain_dense hDense

theorem isotropic_norm_eq {C_R : Submodule ℝ E} (hIsot : Isotropic C_R)
    {x y : E} (hx : x ∈ C_R) (hy : y ∈ C_R) :
    ‖x + Complex.I • y‖ = ‖x - Complex.I • y‖ := by
  have h₁ := isotropic_norm_sq hIsot hx hy
  have h₂ := isotropic_norm_sq hIsot hx (C_R.neg_mem hy)
  rw [smul_neg, ← sub_eq_add_neg, norm_neg] at h₂
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h₁.trans h₂.symm)

/-- Decomposition of a vector and its enlarged Tomita mate on the original
carrier. All four real coordinates have their indicated literal memberships.
The complex interval mate and low-band complex piece are small together. -/
theorem tomitaGraph_split {H C_R : Submodule ℝ E} {P : E →L[ℂ] E} {B α : ℝ}
    (hα : 0 < α) (hα₁ : α ≤ 1)
    (hContract : ∀ v, ‖P v‖ ≤ ‖v‖) (hIsot : Isotropic C_R)
    (hProp : ComplexPropagation H P B α) (hLow : ∀ c ∈ C_R, P c = 0)
    {v w : E} (hw : (v, w) ∈ tomitaGraph (H ⊔ C_R)) :
    let M := Real.exp (B / α) * (‖v‖ + ‖w‖)
    let ε := Real.exp B * M ^ (1 - α) * ‖w‖ ^ α
    ∃ f ∈ H, ∃ g ∈ H, ∃ c ∈ C_R, ∃ d ∈ C_R,
      v = (f + Complex.I • g) + (c + Complex.I • d) ∧
      w = (f - Complex.I • g) + (c - Complex.I • d) ∧
      (f + Complex.I • g, f - Complex.I • g) ∈ tomitaGraph H ∧
      ‖f‖ + ‖g‖ ≤ M ∧ ‖f - Complex.I • g‖ ≤ ε ∧
      ‖c + Complex.I • d‖ ≤ ‖w‖ + ε := by
  intro M ε
  obtain ⟨a, ha, b, hb, hv, hw⟩ := hw
  obtain ⟨f, hf, c, hc, rfl⟩ := Submodule.mem_sup.mp ha
  obtain ⟨g, hg, d, hd, rfl⟩ := Submodule.mem_sup.mp hb
  change v = _ at hv
  change w = _ at hw
  have hv' : v = (f + Complex.I • g) + (c + Complex.I • d) := by
    rw [hv, smul_add]
    abel
  have hw' : w = (f - Complex.I • g) + (c - Complex.I • d) := by
    rw [hw, smul_add]
    abel
  have hReal := realPropagation_of_complex hα hα₁ hProp
  have hA := Real.exp_nonneg (B / α)
  have hf' := (summand_bounds hA hContract hReal hLow hf hc).1
  have hg' := (summand_bounds hA hContract hReal hLow hg hd).1
  have hRe : graphReal (v, w) = f + c := by rw [hv, hw, graphReal_pair]
  have hIm : graphImag (v, w) = g + d := by rw [hv, hw, graphImag_pair]
  have hsum : ‖f + c‖ + ‖g + d‖ ≤ ‖v‖ + ‖w‖ := by
    rw [← hRe, ← hIm]
    unfold graphReal graphImag
    rw [norm_smul, norm_smul, norm_inv, norm_div, norm_neg, Complex.norm_I]
    have htwo : ‖(2 : ℂ)‖ = 2 := by
      simpa only [Complex.ofReal_ofNat] using (Complex.norm_real (2 : ℝ)).trans (by norm_num)
    rw [htwo]
    linarith [norm_add_le v w, norm_sub_le v w]
  have hM : ‖f‖ + ‖g‖ ≤ M := calc
    _ ≤ Real.exp (B / α) * ‖f + c‖ + Real.exp (B / α) * ‖g + d‖ := add_le_add hf' hg'
    _ ≤ M := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left hsum hA
  have hPw : P (f - Complex.I • g) = P w := by
    rw [hw', map_add, map_sub P c _, map_smul, hLow _ hc, hLow _ hd, smul_zero, sub_zero, add_zero]
  have hm := hProp f hf (-g) (H.neg_mem hg)
  rw [smul_neg, ← sub_eq_add_neg, hPw, norm_neg] at hm
  have hMate : ‖f - Complex.I • g‖ ≤ ε := hm.trans (by
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hM (by linarith)) (by positivity)
    · exact Real.rpow_le_rpow (norm_nonneg _) (hContract w) hα.le
    · positivity
    · positivity)
  have hWhite : ‖c + Complex.I • d‖ ≤ ‖w‖ + ε := calc
    _ = ‖c - Complex.I • d‖ := isotropic_norm_eq hIsot hc hd
    _ = ‖w - (f - Complex.I • g)‖ := by rw [hw']; congr 1; abel
    _ ≤ ‖w‖ + ε := (norm_sub_le _ _).trans (add_le_add_right hMate _)
  exact ⟨f, hf, g, hg, c, hc, d, hd, hv', hw', ⟨f, hf, g, hg, rfl, rfl⟩, hM, hMate, hWhite⟩

end QG.Scalar.Laboratory.Enlargement
