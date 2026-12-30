import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeCover
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonPolarization
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Scalar and tensor cosine modes on the literal half-open cells. -/

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson
open QG.Canonical.PolygonView (unit cross)

open private frameProperties frameTensor_screen inner_components
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonPolarization
open private wickShellCosine from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellSeriesCosine

set_option maxHeartbeats 1200000

private theorem wickVertexCubeFrame_cross_screen (k u v : Space3)
    (huv : ⟪u, v⟫_ℝ = 0) (hku : ⟪k, u⟫_ℝ = 0) (hkv : ⟪k, v⟫_ℝ = 0) :
    Screen k (Sum.elim (fun ij : Axis × Axis =>
      (((u ij.1 * v ij.2 + v ij.1 * u ij.2) / Real.sqrt 2 : ℝ) : ℂ)) (fun _ => 0)) := by
  constructor
  · intro i j
    simp only [tt, Sum.elim_inl]
    congr 2
    ring
  constructor
  · have h : (∑ a, (u a * v a + v a * u a) / Real.sqrt 2) = 0 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, ← inner_components]
      have ht : ∑ a, v a * u a = ⟪u, v⟫_ℝ := by
        simpa only [mul_comm] using (inner_components u v).symm
      rw [ht, huv, add_zero, zero_div]
    simpa only [tt, Sum.elim_inl, Complex.ofReal_sum, Complex.ofReal_zero] using
      congrArg Complex.ofReal h
  · intro j
    have h : (∑ a, k a * ((u a * v j + v a * u j) / Real.sqrt 2)) =
        (⟪k, u⟫_ℝ * v j + ⟪k, v⟫_ℝ * u j) / Real.sqrt 2 := by
      simp only [inner_components, Fin.sum_univ_three]
      ring
    rw [hku, hkv, zero_mul, zero_mul, add_zero, zero_div] at h
    simpa only [tt, Sum.elim_inl, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_zero] using
      congrArg Complex.ofReal h

private theorem wickVertexCubeFrame_screen (w : Space3) (spin : Bool) {k : Space3}
    (hk : k ≠ 0) (hw : wickVertexFramePole w k ≠ 0) :
    Screen k (Sum.elim (fun ij : Axis × Axis => (wickVertexFrameEntry w spin ij k : ℂ))
      (fun _ => 0)) := by
  obtain ⟨hu, hv, huv, hku, hkv⟩ := frameProperties (w := w) hk hw
  cases spin
  · exact frameTensor_screen k _ _ hu hv hku hkv
  · exact wickVertexCubeFrame_cross_screen k _ _ huv hku hkv

/-- The patch multiplier uses the designated scalar or tensor polarization,
and zero on the other spin species. -/
def wickVertexCubePatchFibre (P : WickVertexFramePatch) (spin : Option Bool) (k : Space3) : Fibre :=
  match spin with
  | none => Sum.elim (fun _ => 0) (fun _ => (P.entry none k : ℂ))
  | some b => Sum.elim (fun ij => (P.entry (some (b, ij)) k : ℂ)) (fun _ => 0)

private theorem wickVertexCubePatchFibre_cont (P : WickVertexFramePatch)
    (spin : Option Bool) (a : Component) :
    Continuous (fun k => wickVertexCubePatchFibre P spin k a) := by
  cases spin <;> cases a
  all_goals first
    | exact continuous_const
    | exact Complex.continuous_ofReal.comp (P.entry_smooth _).continuous

private theorem wickVertexCubePatchFibre_screen (P : WickVertexFramePatch) (spin : Option Bool)
    {k : Space3} (hk : k ∈ closedBall P.center P.bump.rOut) :
    Screen k (wickVertexCubePatchFibre P spin k) := by
  cases spin with
  | none => simp [wickVertexCubePatchFibre, Screen, tt]
  | some b =>
      obtain ⟨hk₀, hP⟩ := P.transverse k hk
      convert screen_smul (P.bump k : ℂ) (wickVertexCubeFrame_screen P.pole b hk₀ hP) using 1
      ext a
      cases a <;> simp [wickVertexCubePatchFibre, WickVertexFramePatch.entry]

private theorem wickVertexCube_screen_smul_momentum {k : Space3} {v : Fibre}
    (h : Screen k v) (s : ℝ) : Screen (s • k) v := by
  refine ⟨h.1, h.2.1, fun j => ?_⟩
  simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum,
    h.2.2 j, mul_zero]

/-- Pullback from a dimensionless chart to the normalized physical scalar
mode. The zero extension chooses the half-open cell. -/
def wickVertexCubeMode (P : WickVertexFramePatch) (s t : ℝ) (i : Axis → ℤ)
    (spin : Option Bool) (n : Axis → ℕ) (k : Space3) : Fibre :=
  (wickVertexHalfOpenCube (s * t) i).indicator
    (fun q => relativeEntry_wickShell_normalizedMode (fun _ : Axis => s * t) n
      (fun a => q a / (s * t) - i a) • wickVertexCubePatchFibre P spin (s⁻¹ • q)) k

private theorem wickVertexCubeMode_core {s t : ℝ} (hs : 0 < s)
    {i : Axis → ℤ} {k : Space3} (hk : k ∈ wickVertexHalfOpenCube (s * t) i) :
    s⁻¹ • k ∈ wickVertexClosedCube t i := by
  apply (wickVertexClosedCube_smul_iff hs i (s⁻¹ • k)).1
  rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  exact fun a => ⟨(hk a).1, (hk a).2.le⟩

/-- The pointwise row lives in the physical screen, with the unscaled chart
evaluated at the corresponding point of the template cell. -/
theorem wickVertexCubeMode_screen (P : WickVertexFramePatch) {s t : ℝ} (hs : 0 < s)
    (i : Axis → ℤ) (hP : wickVertexClosedCube t i ⊆ ball P.center P.bump.rIn)
    (spin : Option Bool) (n : Axis → ℕ) (k : Space3) :
    Screen k (wickVertexCubeMode P s t i spin n k) := by
  by_cases hk : k ∈ wickVertexHalfOpenCube (s * t) i
  · rw [wickVertexCubeMode, indicator_of_mem hk]
    have hq := hP (wickVertexCubeMode_core hs hk)
    have hq' : s⁻¹ • k ∈ closedBall P.center P.bump.rOut :=
      ball_subset_closedBall.trans (closedBall_subset_closedBall P.bump.rIn_lt_rOut.le) hq
    have hscaled := wickVertexCube_screen_smul_momentum (wickVertexCubePatchFibre_screen P spin hq') s
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul] at hscaled
    exact screen_smul _ hscaled
  · rw [wickVertexCubeMode, indicator_of_notMem hk]
    exact screen_zero _

private theorem wickVertexCubeMode_uncut_cont (P : WickVertexFramePatch) (s t : ℝ)
    (i : Axis → ℤ) (spin : Option Bool) (a : Component) (n : Axis → ℕ) :
    Continuous (fun q : Space3 => relativeEntry_wickShell_normalizedMode (fun _ : Axis => s * t) n
      (fun j => q j / (s * t) - i j) * wickVertexCubePatchFibre P spin (s⁻¹ • q) a) := by
  have hcoord (j : Axis) : Continuous (fun q : Space3 => q j) :=
    (continuous_apply j).comp (PiLp.continuous_ofLp 2 (fun _ : Axis => ℝ))
  refine (Continuous.mul ?_ ((wickVertexCubePatchFibre_cont P spin a).comp
    (continuous_const_smul _)))
  unfold relativeEntry_wickShell_normalizedMode
  apply continuous_const.mul
  apply continuous_finsetProd _
  intro j _
  refine Complex.continuous_ofReal.comp (Real.continuous_cos.comp ?_)
  exact continuous_const.mul (((hcoord j).div_const _).sub continuous_const)

private theorem wickVertexCubeMode_component_memLp (P : WickVertexFramePatch) (s t : ℝ)
    (i : Axis → ℤ) (spin : Option Bool) (n : Axis → ℕ) (a : Component) :
    MemLp (fun k => wickVertexCubeMode P s t i spin n k a) 2 volume := by
  let g := fun q : Space3 => relativeEntry_wickShell_normalizedMode (fun _ : Axis => s * t) n
    (fun j => q j / (s * t) - i j) * wickVertexCubePatchFibre P spin (s⁻¹ • q) a
  let G := (wickVertexHalfOpenCube (s * t) i).indicator g
  have hEq : (fun k => wickVertexCubeMode P s t i spin n k a) = G := by
    funext k
    by_cases hk : k ∈ wickVertexHalfOpenCube (s * t) i
    · simp [wickVertexCubeMode, G, g, hk]
    · simp [wickVertexCubeMode, G, hk]
  rw [hEq]
  have hG : Continuous g := wickVertexCubeMode_uncut_cont P s t i spin a n
  have hK := wickVertexClosedCube_compact (s * t) i
  have hKsup : HasCompactSupport G := by
    apply hK.of_isClosed_subset isClosed_closure
    apply closure_minimal ?_ hK.isClosed
    intro k hk
    have hk' := support_indicator_subset hk
    exact fun j => ⟨(hk' j).1, (hk' j).2.le⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hG.continuousOn
  apply hKsup.memLp_of_bound
    (hG.measurable.indicator (wickVertexHalfOpenCube_measurable _ _)).aestronglyMeasurable (max C 0)
  apply ae_of_all
  intro k
  by_cases hk : k ∈ wickVertexHalfOpenCube (s * t) i
  · dsimp only [G]
    rw [indicator_of_mem hk]
    exact (hC k (fun j => ⟨(hk j).1, (hk j).2.le⟩)).trans (le_max_left _ _)
  · dsimp only [G]
    rw [indicator_of_notMem hk, norm_zero]
    exact le_max_right _ _

/-- The physical cube mode is a valid amplitude, including the zero
extension across its half-open faces. -/
theorem wickVertexCubeMode_amplitude (P : WickVertexFramePatch) {s t : ℝ} (hs : 0 < s)
    (i : Axis → ℤ) (hP : wickVertexClosedCube t i ⊆ ball P.center P.bump.rIn)
    (spin : Option Bool) (n : Axis → ℕ) : Amplitude (wickVertexCubeMode P s t i spin n) :=
  ⟨wickVertexCubeMode_component_memLp P s t i spin n,
    ae_of_all _ (wickVertexCubeMode_screen P hs i hP spin n)⟩

/-- The bound in the translated contact estimate is uniform in the whole
cosine list. The only geometric price is the cube normalization and the
maximum of the finitely many frame components on its closure. -/
theorem wickVertexCubeMode_uniform (P : WickVertexFramePatch) {s t : ℝ} (hwidth : 0 < s * t)
    (i : Axis → ℤ) (spin : Option Bool) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n k a, ‖wickVertexCubeMode P s t i spin n k a‖ ≤ M := by
  have hK := wickVertexClosedCube_compact (s * t) i
  have hG (a : Component) := (wickVertexCubePatchFibre_cont P spin a).comp
    (continuous_const_smul (s⁻¹ : ℝ))
  choose C hC using fun a => hK.exists_bound_of_continuousOn (hG a).continuousOn
  let A := ∑ a : Component, |C a|
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let Q := ∏ _ : Axis, Real.sqrt 2 / Real.sqrt (s * t)
  have hQ : 0 ≤ Q := by positivity
  refine ⟨Q * A, mul_nonneg hQ hA, ?_⟩
  intro n k a
  by_cases hk : k ∈ wickVertexHalfOpenCube (s * t) i
  · have ha : ‖wickVertexCubePatchFibre P spin (s⁻¹ • k) a‖ ≤ A := by
      have hM := hC a k (fun j => ⟨(hk j).1, (hk j).2.le⟩)
      have hC' : |C a| ≤ A := Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ a)
      exact hM.trans ((le_abs_self _).trans hC')
    rw [wickVertexCubeMode, indicator_of_mem hk, Pi.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul
      (relativeEntry_wickShell_normalizedMode_sup (fun _ : Axis => s * t) (fun _ => hwidth) n _)
      ha (norm_nonneg _) hQ
  · rw [wickVertexCubeMode, indicator_of_notMem hk, Pi.zero_apply, norm_zero]
    exact mul_nonneg hQ hA

end QG.Scalar.Fields
