import QG.Scalar.Fields.Probes.Moments.ResponseQuadraticStoneAffine
import QG.Scalar.Fields.Probes.Moments.ResponseEnergyParseval
import QG.Scalar.Fields.Operators.Gaussian

/-! The signed first-order annihilation row for a Wick quadratic and a scalar phase. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Recognition QG.Spectral QG.Scalar.Fields
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open private ordinary_annihilation_on_coherent from QG.Scalar.Fields.Probes.Moments.ResponseEnergyParseval

variable {H : Hilbert}

private theorem areaWick_translate_zero (P : WickForm) : P.translated 0 = P := by
  cases P
  simp [WickForm.translated]

private theorem areaWick_action_graph_of_zero_shift (S : Sectors H) (B : WhiteBasis)
    (P : WickForm) (t : ℝ) {f : Amp} (hf : Amplitude f) (hShift : shift f = 0)
    {X : Spectrum H} (hX : Stone X (fun s => S.displacement (s • f)))
    {v a : H.E} (ha : Graph X.operator v a) :
    Graph X.operator (P.action S B t v) (P.action S B t a) := by
  let U := P.action S B t
  have h (s : ℝ) : U (S.displacement (s • f) v) = S.displacement (s • f) (U v) := by
    change P.action S B t (S.displacement ((s : ℂ) • f) v) = _
    rw [P.action_translate S B (amplitude_smul (s : ℂ) hf), shift_smul s hf, hShift,
      smul_zero, areaWick_translate_zero]
    rfl
  have hd := (U.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt
    |>.comp_hasDerivAt 0 ((hX.2 _ _).mpr ha)
  change HasDerivAt (fun s : ℝ => U (S.displacement (s • f) v)) (U (Complex.I • a)) 0 at hd
  apply (hX.2 _ _).mp
  simpa only [h, map_smul] using hd

private theorem areaWick_annihilation_on_displaced_vacuum (S : Sectors H)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) {X Y : Spectrum H}
    (hX : Stone X (fun s => S.displacement (s • f)))
    (hY : Stone Y (fun s => S.displacement (s • (Complex.I • f))))
    {a b : H.E} (ha : Graph X.operator (S.displacement g S.vac) a)
    (hb : Graph Y.operator (S.displacement g S.vac) b) :
    (1/2 : ℂ) • (b - Complex.I • a) = pairAmp f g • S.displacement g S.vac := by
  let γ := Complex.exp (-pairAmp g g / 2)
  have hv : S.displacement g S.vac = γ • S.expVec g := S.displacement_vac hg
  obtain ⟨x, hx, _⟩ := ordinary_graph S hf hg hX
  obtain ⟨y, hy, _⟩ := ordinary_graph S (amplitude_smul _ hf) hg hY
  have hx' : Graph X.operator (S.displacement g S.vac) (γ • x) := by
    rw [hv]
    exact graphMem.mpr (X.operator.graph.smul_mem γ (graphMem.mp hx))
  have hy' : Graph Y.operator (S.displacement g S.vac) (γ • y) := by
    rw [hv]
    exact graphMem.mpr (Y.operator.graph.smul_mem γ (graphMem.mp hy))
  rw [graphUnique ha hx', graphUnique hb hy', hv, smul_comm Complex.I γ,
    ← smul_sub, smul_comm (1/2 : ℂ) γ, ordinary_annihilation_on_coherent S hf hg hX hY hx hy,
    smul_comm]

/-- Exact first-order row of the signed phase difference. The only
additional generator is the linear contraction of the centered quadratic
with the transverse direction. -/
theorem areaWick_phase_annihilation_difference (S : Sectors H) (B : WhiteBasis)
    (P : WickForm) (hLin : P.L = 0) (hScalar : P.r = 0) (t r : ℝ)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) (hShift : shift f = 0)
    {X Y Z : Spectrum H}
    (hX : Stone X (fun s => S.displacement (s • f)))
    (hY : Stone Y (fun s => S.displacement (s • (Complex.I • f))))
    (hZ : Stone Z (fun s =>
      S.displacement (s • configuration ((P.translated (shift (Complex.I • f))).drift 1)))) :
    let v := S.displacement g S.vac
    let U := P.action S B t
    let γ := wave t r
    let w := γ • U v - v
    ∀ {a b z : H.E}, Graph X.operator v a → Graph Y.operator v b → Graph Z.operator v z →
      ∃ a' b', Graph X.operator w a' ∧ Graph Y.operator w b' ∧
        (1/2 : ℂ) • (b' - Complex.I • a') =
          pairAmp f g • w - γ • U ((1/2 : ℂ) • (t • z)) := by
  intro v U γ w a b z ha hb hz
  have haU : Graph X.operator (U v) (U a) :=
    areaWick_action_graph_of_zero_shift S B P t hf hShift hX ha
  have hbU : Graph Y.operator (U v) (U (b - t • z)) :=
    P.quadratic_action_stone_affine S B hLin hScalar (amplitude_smul _ hf) hY hZ hb hz t
  refine ⟨γ • U a - a, γ • U (b - t • z) - b, ?_, ?_, ?_⟩
  · exact graphMem.mpr
      (X.operator.graph.sub_mem (X.operator.graph.smul_mem γ (graphMem.mp haU)) (graphMem.mp ha))
  · exact graphMem.mpr
      (Y.operator.graph.sub_mem (Y.operator.graph.smul_mem γ (graphMem.mp hbU)) (graphMem.mp hb))
  have hRow : (1/2 : ℂ) • (b - Complex.I • a) = pairAmp f g • v :=
    areaWick_annihilation_on_displaced_vacuum S hf hg hX hY ha hb
  have hDiff : (1/2 : ℂ) • ((γ • U (b - t • z) - b) - Complex.I • (γ • U a - a)) =
      γ • U ((1/2 : ℂ) • (b - Complex.I • a)) - (1/2 : ℂ) • (b - Complex.I • a) -
        γ • U ((1/2 : ℂ) • (t • z)) := by
    simp only [map_smul, map_sub, smul_sub, smul_comm Complex.I γ, smul_comm (1/2 : ℂ) γ]
    abel
  rw [hDiff, hRow, map_smul, smul_comm γ (pairAmp f g), ← smul_sub]

/-- The coherent input pays only the ordinary norm of the linear
contraction and its mean on that same input. -/
theorem areaWick_displaced_linear_graph_norm (S : Sectors H)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    {X : Spectrum H} (hX : Stone X (fun s => S.displacement (s • f))) :
    ∃ z, Graph X.operator (S.displacement g S.vac) z ∧
      ‖z‖ ≤ (1 + 2 * normAmp g) * normAmp f := by
  obtain ⟨a, ha, _⟩ := ordinary_vacuum_graph S hf hX
  have hNorm : ‖a‖ = normAmp f := by
    have h := ordinary_variance S hf hX
    rw [ProbabilityTheory.variance_eq_integral (measurable_id.aemeasurable)] at h
    have hMean : (∫ e, e ∂X.law S.vac) = 0 := ordinary_rawMean S hf hX
    simp only [id_eq, hMean, sub_zero] at h
    have hGraph := graphNorm X freqMeas ha
    simp only [freq, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hGraph
    exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (hGraph.trans h)
  have hz := weyl_graph (fun ha hb v => S.displacement_mul ha hb v)
    S.displacement_zero hX hf hg ha
  refine ⟨_, hz, ?_⟩
  rw [LinearIsometryEquiv.norm_map]
  refine (norm_add_le _ _).trans ?_
  rw [hNorm, norm_smul, S.vac_norm, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hPair := (Complex.abs_im_le_norm _).trans (pair_bound hg hf)
  linarith

end QG.Scalar.Laboratory
