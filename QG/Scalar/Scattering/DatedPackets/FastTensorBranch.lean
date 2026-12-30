import QG.Scalar.Scattering.Clustering.FastCubicEnvelope

/-! A branch of the joined tensor integrand in the output shell and relative
momentum coordinates. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel

/-- Multiply the daughter coefficient by the three-body packet, with the
spectator in the last slot. -/
def fastTensorBranch (b : Fin 2) (W : Space3 × Space3 → ℂ) (g : Sector 3)
    (i : Spins 3) (z : Shell 2 × Space3) : ℂ :=
  W (z.2, z.1 b - z.2) * g ![z.2, z.1 b - z.2, z.1 (Fin.rev b)] i

private theorem fastTensorBranch_pair_quasi (b : Fin 2) :
    Measure.QuasiMeasurePreserving (fun z : Shell 2 × Space3 => (z.2, z.1 b - z.2))
      ((volume : Measure (Shell 2)).prod volume) volume := by
  rw [Measure.volume_eq_prod]
  exact (measurePreserving_prod_sub_swap (volume : Measure Space3) volume).quasiMeasurePreserving.comp
    (QuasiMeasurePreserving.prodMap
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin 2 => (volume : Measure Space3)) b)
      (MeasurePreserving.id (volume : Measure Space3)).quasiMeasurePreserving)

/-- The annular branch has a common integrable majorant whose relative momentum
integral is in L² on the output shell. Pointwise compactness of the packets and
almost-everywhere convergence of the daughter coefficients pass to the branch.
All measures are product Lebesgue measures. -/
theorem fastTensor_branch (b : Fin 2) (i : Spins 3) {δ R B C : ℝ}
    (_hδ : 0 < δ) (hR : 0 < R) (hB : 0 < B) (hC : 0 ≤ C)
    (W : ℕ → Space3 × Space3 → ℂ)
    (hW : ∀ j, Measurable (W j))
    (hprice : ∀ j (p : Space3 × Space3), ‖p.1‖ ∈ Set.Icc δ R → ‖p.2‖ ∈ Set.Icc δ R →
      p.1 + p.2 ≠ 0 → ‖W j p‖ ≤ C / Real.sqrt ‖p.1 + p.2‖)
    (hWlim : ∃ V : Space3 × Space3 → ℂ,
      ∀ᵐ p ∂volume, Tendsto (fun j => W j p) atTop (𝓝 (V p)))
    (g : ℕ → Sector 3)
    (hg : ∀ j i, Measurable (fun k => g j k i))
    (hsize : ∀ j k i, ‖g j k i‖ ≤ B)
    (hsupport : ∀ j k i, g j k i ≠ 0 → ∀ a, ‖k a‖ ∈ Set.Icc δ R)
    (hcompact : ∀ s : ℕ → ℕ, StrictMono s → ∃ r : ℕ → ℕ, StrictMono r ∧
      ∃ g' : Sector 3, ∀ k i, Tendsto (fun j => g (s (r j)) k i) atTop (𝓝 (g' k i))) :
    let μ := (volume : Measure (Shell 2)).prod (volume : Measure Space3)
    let f := fun j => fastTensorBranch b (W j) (g j) i
    (∀ j, AEMeasurable (f j) μ) ∧
      ∃ M : Shell 2 × Space3 → ℝ, Integrable M μ ∧
        (∀ j, ∀ᵐ z ∂μ, ‖f j z‖ ≤ M z) ∧
        MemLp (fun l => ∫ k : Space3, M (l, k)) 2 volume ∧
        (∀ s : ℕ → ℕ, StrictMono s → ∃ r : ℕ → ℕ, StrictMono r ∧
          ∃ h : Shell 2 × Space3 → ℂ,
            ∀ᵐ z ∂μ, Tendsto (fun j => f (s (r j)) z) atTop (𝓝 (h z))) := by
  classical
  intro μ f
  have hq : Measurable (fun z : Shell 2 × Space3 =>
      (![z.2, z.1 b - z.2, z.1 (Fin.rev b)] : Shell 3)) := by
    apply measurable_pi_iff.mpr
    intro a
    fin_cases a
    · exact measurable_snd
    · exact ((measurable_pi_apply b).comp measurable_fst).sub measurable_snd
    · exact (measurable_pi_apply (Fin.rev b)).comp measurable_fst
  have hmeas (j : ℕ) : Measurable (f j) :=
    ((hW j).comp (fastTensorBranch_pair_quasi b).measurable).mul ((hg j i).comp hq)
  let K := Metric.closedBall (0 : Shell 2) (2 * R)
  let P := Metric.closedBall (0 : Space3) R
  let M := (K ×ˢ P).indicator (fun z => C * B / Real.sqrt ‖z.1 b‖)
  have hEnv : Integrable M μ ∧ MemLp (fun l => ∫ k : Space3, M (l, k)) 2 volume :=
    fastCubic_relative b (isCompact_closedBall _ _) (isCompact_closedBall _ _) (C * B)
  refine ⟨fun j => (hmeas j).aemeasurable, M, hEnv.1, ?_, hEnv.2, ?_⟩
  · intro j
    have hnonzero : ∀ᵐ z : Shell 2 × Space3 ∂μ, z.1 b ≠ 0 :=
      ((Measure.quasiMeasurePreserving_eval (fun _ : Fin 2 => (volume : Measure Space3)) b).comp
        Measure.quasiMeasurePreserving_fst).ae (Measure.ae_ne (volume : Measure Space3) 0)
    filter_upwards [hnonzero] with z hz
    let p := (z.2, z.1 b - z.2)
    let q : Shell 3 := ![p.1, p.2, z.1 (Fin.rev b)]
    change ‖W j p * g j q i‖ ≤ M z
    by_cases hzero : g j q i = 0
    · rw [hzero, mul_zero, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => by positivity) _
    have hlegs := hsupport j q i hzero
    have h₀ : ‖p.1‖ ∈ Set.Icc δ R := hlegs 0
    have h₁ : ‖p.2‖ ∈ Set.Icc δ R := hlegs 1
    have h₂ : ‖z.1 (Fin.rev b)‖ ∈ Set.Icc δ R := hlegs 2
    have hsum : p.1 + p.2 = z.1 b := by dsimp [p]; abel
    have hparent : ‖z.1 b‖ ≤ 2 * R := by
      rw [← hsum]
      exact (norm_add_le _ _).trans (by linarith [h₀.2, h₁.2])
    have hslot (a d : Fin 2) : a = d ∨ a = Fin.rev d := by
      fin_cases a <;> fin_cases d <;> decide
    have hK : z.1 ∈ K := by
      change z.1 ∈ Metric.closedBall (0 : Shell 2) (2 * R)
      rw [Metric.mem_closedBall, dist_zero_right]
      apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2 * R)).mpr
      intro a
      rcases hslot a b with rfl | ha
      · exact hparent
      · rw [ha]
        linarith [h₂.2]
    have hP : z.2 ∈ P := Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using h₀.2)
    have hWbound := hprice j p h₀ h₁ (hsum.trans_ne hz)
    rw [hsum] at hWbound
    rw [norm_mul, show M z = _ from Set.indicator_of_mem (Set.mk_mem_prod hK hP) _]
    calc
      _ ≤ (C / Real.sqrt ‖z.1 b‖) * B :=
        mul_le_mul hWbound (hsize j q i) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · intro s hs
    obtain ⟨r, hr, g', hpoint⟩ := hcompact s hs
    obtain ⟨V, hV⟩ := hWlim
    refine ⟨r, hr, fastTensorBranch b V g' i, ?_⟩
    filter_upwards [(fastTensorBranch_pair_quasi b).ae hV] with z hz
    exact (hz.comp (hs.tendsto_atTop.comp hr.tendsto_atTop)).mul (hpoint _ i)

end QG.Scalar.Scattering
