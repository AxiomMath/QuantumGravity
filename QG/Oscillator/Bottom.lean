import QG.Oscillator.Wall
import QG.Oscillator.Orient
import QG.Spectral.Comparison

/-! Existence of a true bottom on the full Hilbert space. Compactness applies
to the unit eigenvectors with bounded energy. The shifted resolution is
tested on a total family, including all degeneracies. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace
namespace QG.Oscillator
open ScalarModel Spectral

variable {H : Hilbert} {n : ℕ} {hbar : ℝ} {T : PartialOp H}

structure Minimum (T : PartialOp H) (b : ℝ) (E : Spectrum H) : Prop where
  positive : E.nonnegative
  lower : ∀ x : T.domain, b * ‖(x : H.E)‖ ^ 2 ≤ (⟪(x : H.E), T x⟫_ℂ).re
  attained : ∃ v : H.E, v ≠ 0 ∧ Graph E.operator v 0
  shifted : ∀ v w, Graph E.operator v w ↔ Graph T v (w + b • v)

private theorem unit_eigen {x : H.E} {e : ℝ} (hx : x ≠ 0) (hg : Graph T x (e • x)) :
    ∃ v, ‖v‖ = 1 ∧ Graph T v (e • v) := by
  refine ⟨NormedSpace.normalize x, NormedSpace.norm_normalize hx, ?_⟩
  have h := Cutoffs.scaleGraph hg (‖x‖⁻¹)
  rwa [smul_comm] at h

private theorem eigen_lower {x : H.E} {e R : ℝ}
    (hl : ∀ v y, Graph T v y → -R * ‖v‖^2 ≤ (⟪v,y⟫_ℂ).re)
    (hx : ‖x‖ = 1) (hg : Graph T x (e • x)) : -R ≤ e := by
  have h := hl _ _ hg
  rw [← Complex.coe_smul, inner_smul_right, Complex.re_ofReal_mul,
    show (⟪x,x⟫_ℂ).re = ‖x‖ ^ 2 by rw [← RCLike.re_to_complex, inner_self_eq_norm_sq],
    hx, one_pow, mul_one, mul_one] at h
  exact h

private theorem minimum_eigen {R : ℝ} {S : Op H}
    (hl : ∀ v y, Graph T v y → -R * ‖v‖^2 ≤ (⟪v,y⟫_ℂ).re)
    (hi : InverseAt T (-(R : ℂ)) S) (hc : IsCompactOperator S)
    (hex : ∃ e : ℝ, ∃ x, ‖x‖ = 1 ∧ Graph T x (e • x)) :
    ∃ b : ℝ, (∃ x, ‖x‖ = 1 ∧ Graph T x (b • x)) ∧
      ∀ (e : ℝ) x, x ≠ 0 → Graph T x (e • x) → b ≤ e := by
  obtain ⟨c,u,hu,he⟩ := hex
  let F : Set (ℝ × H.E) := {p | ‖p.2‖ = 1 ∧ Graph T p.2 (p.1 • p.2)}
  have hF : IsClosed F := by
    have hg : IsClosed (T.graph : Set (H.E × H.E)) := hi.isClosed
    have he : F = {p : ℝ × H.E | ‖p.2‖ = 1} ∩
        (fun p : ℝ × H.E => (p.2,p.1 • p.2)) ⁻¹' (T.graph : Set (H.E × H.E)) := by
      ext p
      exact and_congr_right' Recognition.graphMem
    rw [he]
    exact (isClosed_eq continuous_snd.norm continuous_const).inter (hg.preimage (by fun_prop))
  let K := closure (S '' Metric.closedBall (0 : H.E) (c + R))
  have hk : IsCompact K := hc.isCompact_closure_image_closedBall (c + R)
  have hmem {e : ℝ} {x : H.E} (hx : ‖x‖ = 1) (hg : Graph T x (e • x)) (hle : e ≤ c) :
      (e,x) ∈ (Set.Icc (-R) c ×ˢ K) ∩ F := by
    have hl' := eigen_lower hl hx hg
    refine ⟨⟨⟨hl', hle⟩, subset_closure ⟨(e+R) • x, ?_, ?_⟩⟩, hx, hg⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hx, mul_one,
        Real.norm_of_nonneg (by linarith : 0 ≤ e+R)]
      linarith
    · have h := (hi _ _).mp hg
      rwa [neg_smul, sub_neg_eq_add, Complex.coe_smul, ← add_smul] at h
  obtain ⟨⟨b,x⟩,hb,hmin⟩ := ((isCompact_Icc.prod hk).inter_right hF).exists_isMinOn
    ⟨(c,u),hmem hu he le_rfl⟩ continuous_fst.continuousOn
  refine ⟨b, ⟨x,hb.2⟩, fun e v hv hev => ?_⟩
  rcases le_total e c with h | h
  · obtain ⟨y,hy,he'⟩ := unit_eigen hv hev
    exact hmin (hmem hy he' h)
  · exact hb.1.1.2.trans h

theorem spectrum_positive_form {E : Spectrum H} (hp : E.nonnegative)
    {x y : H.E} (hg : Graph E.operator x y) : 0 ≤ (⟪x,y⟫_ℂ).re := by
  rw [Recognition.graphDiag E Recognition.freqMeas hg]
  unfold Recognition.freq
  rw [integral_complex_ofReal, Complex.ofReal_re]
  exact integral_nonneg_of_ae (Recognition.positiveAE hp x)

theorem lower_of_shift {E : Spectrum H} {b : ℝ} (hp : E.nonnegative)
    (hs : ∀ v w, Graph E.operator v w ↔ Graph T v (w + b • v)) (x : T.domain) :
    b * ‖(x : H.E)‖ ^ 2 ≤ (⟪(x : H.E), T x⟫_ℂ).re := by
  have hv : Graph E.operator (x : H.E) (T x - b • (x : H.E)) :=
    (hs _ _).mpr (by rw [sub_add_cancel]; exact ⟨x.property, rfl⟩)
  have h := spectrum_positive_form hp hv
  rw [inner_sub_right, ← Complex.coe_smul, inner_smul_right, Complex.sub_re,
    Complex.re_ofReal_mul, sub_nonneg] at h
  rwa [← RCLike.re_to_complex, ← RCLike.re_to_complex, inner_self_eq_norm_sq,
    RCLike.re_to_complex] at h

/-- Any nontrivial semibounded self-adjoint graph with a compact real shifted
inverse has a true bottom and the exact PVM after subtraction. -/
theorem minimum_of_compact {R : ℝ} {S : Op H} {x₀ : H.E} (hx₀ : x₀ ≠ 0)
    (ht : IsSelfAdjoint T) (hl : ∀ v y, Graph T v y → -R * ‖v‖^2 ≤ (⟪v,y⟫_ℂ).re)
    (hi : InverseAt T (-(R : ℂ)) S) (hc : IsCompactOperator S) :
    ∃ b E, Minimum T b E := by
  obtain ⟨A, hA, hd, ha⟩ := spectrumOfCompact ht hi hc
  have hex : ∃ p : Eigenpair T, eigenvector T p ≠ 0 := by
    by_contra! h
    exact hx₀ (Recognition.eqByTotal ha fun i => by rw [h i, inner_zero_left, inner_zero_right])
  obtain ⟨p,hp⟩ := hex
  obtain ⟨b, ⟨v,hv,hg⟩,hmin⟩ := minimum_eigen hl hi hc
    ⟨eigenvalue p, unit_eigen hp (by rw [← Complex.coe_smul]; exact eigenGraph p)⟩
  let E := addSpectrum A (-b)
  have hs (x y : H.E) : Graph E.operator x y ↔ Graph T x (y + b • x) := by
    have h := addSpectrumGraph A (-b) x (y + b • x)
    rwa [neg_smul, add_neg_cancel_right, hA] at h
  have he : E.nonnegative := by
    apply Recognition.onTotal ha
    intro i
    let s := (fun t : ℝ => t + -b) ⁻¹' Set.Iio 0
    change A.P s (eigenvector T i) = 0
    rw [hd s (measurableSet_Iio.preimage (measurable_id.add measurable_const))]
    split
    · by_contra hn
      have ht := hmin (eigenvalue i) _ hn (by rw [← Complex.coe_smul]; exact eigenGraph i)
      have hl' : eigenvalue i + -b < 0 := by assumption
      linarith
    · rfl
  refine ⟨b,E,he,lower_of_shift he hs, ⟨v,norm_ne_zero_iff.mp (by rw [hv]; norm_num), ?_⟩,hs⟩
  exact (hs v 0).mpr (by rwa [zero_add])

variable {hh : 0 < hbar} {U : H.E ≃ₗᵢ[ℂ] Osc n} {b : Series} {d : ℕ} {w : Wall}
    {q : SymbolPoly n}

theorem WallLaw.minimum (h : WallLaw hh U b d w q T) : ∃ r E, Minimum T r E := by
  obtain ⟨_, _, hl, _, hc, hi⟩ := h.shift
  exact minimum_of_compact (core_one_ne hh U) h.selfAdjoint hl hi hc

/-- Both ranges on the raw domain. This uses the PVM before any subtraction. -/
theorem WallLaw.ranges (h : WallLaw hh U b d w q T) (x : H.E) :
    (∃ v, Graph T v (x + Complex.I • v)) ∧ (∃ v, Graph T v (x - Complex.I • v)) := by
  obtain ⟨_, _, _, _, hc, hi⟩ := h.shift
  obtain ⟨A, hA, _, _⟩ := spectrumOfCompact h.selfAdjoint hi hc
  have hp := inverseAtI A
  rw [hA] at hp
  have hm := hp.adjoint h.selfAdjoint
  rw [Complex.star_def, Complex.conj_I] at hm
  exact ⟨⟨_,hp.graph x⟩, ⟨_, by simpa only [neg_smul, sub_eq_add_neg] using hm.graph x⟩⟩

end QG.Oscillator
