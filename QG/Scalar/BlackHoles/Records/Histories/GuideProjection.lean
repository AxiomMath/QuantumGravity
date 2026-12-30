import QG.Canonical.BlackHoles.GuideOffset
import QG.Scalar.BlackHoles.Records.OpticalTransport.Detuned
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! The canonical finite guide projection minimizes the positive-frequency
L² residual among all waves in the addressed guide span. -/

noncomputable section
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
open QG.Canonical.GuideOffset
open MeasureTheory Filter Set

private def positiveFrequencyMeasure : Measure ℝ :=
  volume.restrict (Ioi (0 : ℝ))

private abbrev PositiveFrequencyL2 := Lp ℂ 2 positiveFrequencyMeasure

private theorem positiveFrequency_inner {X Y : PositiveFrequencyL2} {f g : Wave}
    (hf : ⇑X =ᵐ[positiveFrequencyMeasure] f)
    (hg : ⇑Y =ᵐ[positiveFrequencyMeasure] g) :
    ⟪X,Y⟫_ℂ = waveGram f g := by
  rw [L2.inner_def, waveGram]
  apply integral_congr_ae
  filter_upwards [hf, hg] with k hk hk'
  rw [hk, hk', RCLike.inner_apply']

private theorem positiveFrequency_inner_self (X : PositiveFrequencyL2) :
    ⟪X,X⟫_ℂ = ((‖X‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow]
  exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) X

private theorem positiveFrequency_norm_sq {X : PositiveFrequencyL2} {f : Wave}
    (hf : ⇑X =ᵐ[positiveFrequencyMeasure] f) :
    ‖X‖ ^ 2 = ∫ k in Ioi (0 : ℝ), ‖f k‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← positiveFrequency_inner_self X, L2.inner_def, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [hf] with k hk
  rw [hk]
  rw [Complex.ofReal_pow]
  exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f k)

private theorem positiveFrequency_sum {ι : Type*} [Fintype ι] (V : ι → PositiveFrequencyL2)
    (g : ι → Wave) (hg : ∀ m, ⇑(V m) =ᵐ[positiveFrequencyMeasure] g m) (c : ι → ℂ) :
    ⇑(∑ m, c m • V m) =ᵐ[positiveFrequencyMeasure] (∑ m, c m • g m) := by
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have h (m : ι) : ⇑(c m • V m) =ᵐ[positiveFrequencyMeasure] (c m • g m) :=
    (Lp.coeFn_smul _ _).trans ((EventuallyEq.rfl (f := fun _ => c m)).smul (hg m))
  filter_upwards [eventually_all.mpr h] with k hk
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun m _ => hk m

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}
variable {t : Schedule F d R s₀} {L : Route t} {P : RecordTape.Tape}

private theorem guide_mem_positiveFrequency (hR : 0 < R) (hgap : 1 < guideWidth d R * gap d R)
    (u : t.Port) (q : ℝ) {f : Wave} (hf : f ∈ guideList L u q) :
    MemLp f 2 positiveFrequencyMeasure := by
  unfold guideList at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨n, _, rfl⟩ := hg
    have hband := detuned_positiveBand L hR hgap u q n
    exact ((hband.1 0).continuous.memLp_of_hasCompactSupport (μ := volume) hband.2.1).restrict _
  | zero => exact MemLp.zero
  | add g g' _ _ hg hg' => exact hg.add hg'
  | smul c g _ hg => exact hg.const_smul c

/-- A pointwise approximation by an element of the measured guide span
bounds the orthogonal residual and guarantees positive projected weight. -/
theorem guide_projection_estimate (D : Receiver t L P)
    (hR : 0 < R) (hgap : 1 < guideWidth d R * gap d R) (u : t.Port) (ρ : ℝ)
    {η : ℝ} (hη : 0 ≤ η) (hηlt : η < 1) {f : Wave}
    (hf : f ∈ guideList L u (L.recv u))
    (hpoint : ∀ k, ‖tilted D u (L.recv u) ρ k - f k‖ ≤ η * ‖D.G u 0 (L.recv u) k‖) :
    let e := tilted D u (L.recv u) ρ - projected D u ρ
    0 < weight D u ρ ∧ IntegrableOn (fun k => ‖e k‖^2) (Ioi (0 : ℝ)) ∧
      Real.sqrt (∫ k in Ioi (0 : ℝ), ‖e k‖^2) ≤ η := by
  let q := L.recv u
  let g (m : Mode R) := D.G u m q
  let φ := tilted D u q ρ
  let c := coefficient D u ρ
  let e := φ - projected D u ρ
  change 0 < weight D u ρ ∧ IntegrableOn (fun k => ‖e k‖^2) (Ioi (0 : ℝ)) ∧
    Real.sqrt (∫ k in Ioi (0 : ℝ), ‖e k‖^2) ≤ η
  have hG (q' : ℝ) (m : Mode R) : MemLp (D.G u m q') 2 positiveFrequencyMeasure := by
    apply guide_mem_positiveFrequency hR hgap u q'
    rw [← (D.basis u q').1]
    exact Submodule.subset_span ⟨m,rfl⟩
  have hφ : MemLp φ 2 positiveFrequencyMeasure := by
    rw [show φ = D.G u 0 (q+ρ) from tilted_eq D u q ρ]
    exact hG (q+ρ) 0
  have hfBasis : ∃ a : Mode R → ℂ, (∑ m, a m • g m) = f := by
    apply (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    simpa only [g, (D.basis u q).1] using hf
  obtain ⟨a, hfa⟩ := hfBasis
  let B (m : Mode R) : PositiveFrequencyL2 := (hG q m).toLp (g m)
  let X : PositiveFrequencyL2 := hφ.toLp φ
  let S : PositiveFrequencyL2 := ∑ m, c m • B m
  let Y : PositiveFrequencyL2 := ∑ m, a m • B m
  let E : PositiveFrequencyL2 := X - S
  have hb (m : Mode R) : ⇑(B m) =ᵐ[positiveFrequencyMeasure] g m := (hG q m).coeFn_toLp
  have hx : ⇑X =ᵐ[positiveFrequencyMeasure] φ := hφ.coeFn_toLp
  have hS : ⇑S =ᵐ[positiveFrequencyMeasure] projected D u ρ := positiveFrequency_sum B g hb c
  have hY : ⇑Y =ᵐ[positiveFrequencyMeasure] f := by
    rw [← hfa]
    exact positiveFrequency_sum B g hb a
  have hE : ⇑E =ᵐ[positiveFrequencyMeasure] e := (Lp.coeFn_sub X S).trans (hx.sub hS)
  have hXY : ⇑(X-Y) =ᵐ[positiveFrequencyMeasure] (φ-f) :=
    (Lp.coeFn_sub X Y).trans (hx.sub hY)
  have hOrtho (m n : Mode R) : ⟪B m,B n⟫_ℂ = if m = n then 1 else 0 :=
    (positiveFrequency_inner (hb m) (hb n)).trans ((D.basis u q).2.1 m n)
  have hBX (m : Mode R) : ⟪B m,X⟫_ℂ = c m := positiveFrequency_inner (hb m) hx
  have hBE (m : Mode R) : ⟪B m,E⟫_ℂ = 0 := by
    change ⟪B m,X-S⟫_ℂ = 0
    rw [inner_sub_right, hBX]
    unfold S
    simp [inner_sum, inner_smul_right, hOrtho, mul_ite]
  have hdecomp : (S-Y)+E = X-Y := by
    dsimp only [E]
    abel
  have hp : ‖E‖ ^ 2 ≤ ‖X-Y‖ ^ 2 := by
    have ho : ⟪S-Y,E⟫_ℂ = 0 := by
      simp only [S,Y,inner_sub_left,sum_inner,inner_smul_left,hBE,mul_zero,
        Finset.sum_const_zero,sub_zero]
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (S-Y) E ho
    rw [hdecomp, ← pow_two, ← pow_two, ← pow_two] at hpyth
    linarith [sq_nonneg ‖S-Y‖]
  have hUnit {Z : PositiveFrequencyL2} {v : Wave}
      (hv : ⇑Z =ᵐ[positiveFrequencyMeasure] v) (hn : waveGram v v = 1) : ‖Z‖^2 = 1 := by
    exact Complex.ofReal_injective ((positiveFrequency_inner_self Z).symm.trans
      ((positiveFrequency_inner hv hv).trans hn))
  have hB0 : ‖B 0‖ ^ 2 = 1 := hUnit (hb 0) (by simpa using (D.basis u q).2.1 0 0)
  have hX' : ‖X‖ ^ 2 = 1 := hUnit hx (by
    rw [show φ = D.G u 0 (q+ρ) from tilted_eq D u q ρ]
    simpa using (D.basis u (q+ρ)).2.1 0 0)
  have hI0 : Integrable (fun k => ‖g 0 k‖^2) positiveFrequencyMeasure :=
    (memLp_two_iff_integrable_sq_norm (hG q 0).aestronglyMeasurable).mp (hG q 0)
  have hIY : Integrable (fun k => ‖φ k - f k‖^2) positiveFrequencyMeasure := by
    have hmem := MemLp.ae_eq hXY (Lp.memLp (X-Y))
    exact (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  have hXYbound : ‖X-Y‖^2 ≤ η^2 := by
    rw [positiveFrequency_norm_sq hXY]
    have hle := integral_mono hIY (hI0.const_mul (η^2)) (fun k => by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hpoint k) _)
    have hnorm : (∫ k, ‖g 0 k‖^2 ∂positiveFrequencyMeasure) = 1 :=
      (positiveFrequency_norm_sq (hb 0)).symm.trans hB0
    rw [integral_const_mul, hnorm, mul_one] at hle
    exact hle
  have hEbound := hp.trans hXYbound
  have hWeight : 0 < weight D u ρ := by
    by_contra hn
    have hcoeff (m : Mode R) : c m = 0 := by
      have hle : ‖c m‖^2 ≤ weight D u ρ :=
        Finset.single_le_sum (fun i _ => sq_nonneg ‖c i‖) (Finset.mem_univ m)
      have hz : ‖c m‖ = 0 := by
        have hnon := norm_nonneg (c m)
        nlinarith [le_of_not_gt hn]
      exact norm_eq_zero.mp hz
    have hS0 : S = 0 := by simp [S,hcoeff]
    have hnormE : ‖E‖^2 = 1 := by simp [E,hS0,hX']
    rw [hnormE] at hEbound
    have hηsq : η^2 < (1 : ℝ)^2 := (sq_lt_sq₀ hη zero_le_one).mpr hηlt
    linarith
  have hE_mem := MemLp.ae_eq hE (Lp.memLp E)
  refine ⟨hWeight, (memLp_two_iff_integrable_sq_norm hE_mem.aestronglyMeasurable).mp hE_mem, ?_⟩
  exact (Real.sqrt_le_left hη).mpr ((positiveFrequency_norm_sq hE).symm.trans_le hEbound)

end QG.Scalar.Records
