import QG.Geometry.Constraints.TTLimits
import QG.Geometry.Constraints.WeightedOneForm
import QG.Geometry.Constraints.GaugePlanes

/-! Reduction at a flat end. All bounds hold simultaneously on the same small TT ball. The
Banach norms take the maximum over components and ordered derivatives. The sum norm
dominates the input norm. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Geometry
open ScalarModel

set_option synthInstance.maxSize 1024

variable {c : Constants} {s : ℕ}

theorem TensorTT.metric_symm {z : Fields} (ht : TensorTT z.q) (c : Constants)
    (p : Potentials) (x : Space3) : (z.metric c p x).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [Fields.metric, Matrix.of_apply, kr, ht.symm i j, eq_comm (a := i) (b := j)]

theorem SolutionGerm.tt_branch (S : SolutionGerm c s) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ Z in 𝓝 0, (readData Z).IsTT →
      ‖S.solve Z‖ < ρ ∧ (readData Z).Constraints c (readPotential (S.solve Z)) ∧
      ∀ w : Unknown s, ‖w‖ < ρ → (readData Z).Constraints c (readPotential w) →
        w = S.solve Z := by
  obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff.mp S.unique
  have hw := S.analytic.continuousAt.norm.tendsto.eventually_lt_const
    (by rw [S.origin, norm_zero]; exact hρ : ‖S.solve 0‖ < ρ)
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [S.equations, S.bounds.metric_small c, hw, Metric.ball_mem_nhds 0 hρ]
    with Z he hb hw' hZ ht
  refine ⟨hw', (weighted_equations_iff ht
    (fun x => hb x (ht.1.metric_symm c _ x))).mp he, fun w hn hc => ?_⟩
  have hd : dist (Z, w) 0 < ρ := by
    rw [dist_zero_right, Prod.norm_def]
    exact max_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hZ) hn
  exact h hd ((weighted_equations_iff ht (fun x => (hc x).1)).mpr hc)

theorem SolutionGerm.energy_volume (S : SolutionGerm c s) :
    ∀ᶠ Z in 𝓝 0, let z := readData Z
      let p := readPotential (S.solve Z)
      let f := fun x => z.kinetic c p x - curvatureRemainder (z.metric c p) x / c.gamma
      Integrable f ∧ S.energy Z = ∫ x, f x := by
  filter_upwards [S.integrable, S.equations] with Z hi he
  let z := readData Z
  let p := readPotential (S.solve Z)
  have hγ := (gamma_pos c).ne'
  have h : (fun x => z.kinetic c p x - curvatureRemainder (z.metric c p) x / c.gamma) =
      fun x => -2 / c.gamma * grad2 p.u x := by
    funext x
    have hs : z.scalarSource c p x = -grad2 p.u x := he.1 x
    unfold Fields.scalarSource at hs
    field_simp
    linarith only [hs]
  dsimp only
  rw [h, integral_const_mul]
  exact ⟨hi.const_mul _, rfl⟩

structure ReducedAt (c : Constants) (solve gauge : FreeData 5 → Unknown 5)
    (op : FreeData 5 → Unknown 5 ≃L[ℝ] Sources 5) (ρ K : ℝ) (Z : FreeData 5) : Prop where
  solution : AnalyticAt ℝ solve Z
  lapse_shift : AnalyticAt ℝ gauge Z
  energy : AnalyticAt ℝ (fun W => adm c (readPotential (solve W))) Z
  potential_estimate : ‖solve Z‖ ≤ K * ‖Z‖^2
  multiplier_estimate : ‖gauge Z‖ ≤ K * ‖Z‖^2
  small : ‖solve Z‖ < ρ
  constraints : (readData Z).Constraints c (readPotential (solve Z))
  unique (w : Unknown 5) : ‖w‖ < ρ → (readData Z).Constraints c (readPotential w) → w = solve Z
  forward : AnalyticAt ℝ (fun y => (op y).toContinuousLinearMap) Z
  inverse : AnalyticAt ℝ (fun y => (op y).symm.toContinuousLinearMap) Z
  operator_bound : ‖(op Z).symm.toContinuousLinearMap‖ ≤ K
  bracket (u : Unknown 5) (i : SourceIndex) :
    sourceEval 5 i (op Z u) = gaugeBracket c (readData Z) (readPotential (solve Z))
      (readPotential u).u (readPotential u).Y i
  lapse_pos (x : Space3) : 0 < 1 + (readPotential (gauge Z)).u x
  preserves (w : Unknown 5) :
    PreservesGauge c (readData Z) (readPotential (solve Z)) (readPotential w) ↔ w = gauge Z
  canonical (v : Slice) (du : Function3) :
    let z := readData Z
    let p := readPotential (solve Z)
    Integrable (z.canonicalDensity c p v du) ∧ Integrable (z.flatPair v) ∧
      (∫ x, z.canonicalDensity c p v du x) = ∫ x, z.flatPair v x
  laplacian : Integrable (grad2 (readPotential (solve Z)).u)
  volume :
    let z := readData Z
    let p := readPotential (solve Z)
    let f := fun x => z.kinetic c p x - curvatureRemainder (z.metric c p) x / c.gamma
    Integrable f ∧ adm c p = ∫ x, f x
  adm_flux :
    Tendsto (fun r => surfaceFlux (admVector ((readData Z).metric c (readPotential (solve Z))))
      r / c.gamma) atTop (𝓝 (adm c (readPotential (solve Z))))
  momentum_flux (i : Axis) :
    let z := readData Z
    let p := readPotential (solve Z)
    Tendsto (fun r => -2 * surfaceFlux (momentumVector (z.metric c p) (z.momentum c p) i) r)
      atTop (𝓝 (z.momentum3 i))
  relative : |adm c (readPotential (solve Z)) - (readData Z).freeEnergy| ≤
    K * ‖Z‖ * (readData Z).freeEnergy
  cone : ‖(readData Z).momentum3‖ ≤ adm c (readPotential (solve Z))
  rigid : adm c (readPotential (solve Z)) = 0 → Z = 0

/-- One radius and one bound before the choice of any finite tests. -/
theorem weighted_reduction (c : Constants) :
    ∃ r ρ K : ℝ, 0 < r ∧ 0 < ρ ∧ 0 < K ∧ ∀ Z, ‖Z‖ < r → (readData Z).IsTT →
      ReducedAt c (einsteinGerm c 5).solve (einsteinGauge c 5).correction
        (einsteinGauge c 5).op ρ K Z := by
  let S := einsteinGerm c 5
  let G := einsteinGauge c 5
  obtain ⟨ρ, hρ, hb⟩ := S.tt_branch
  obtain ⟨r, A, hr, hA, hS⟩ := S.radius
  obtain ⟨B, _, hG⟩ := G.quantitative
  obtain ⟨D, _, hrel⟩ := weighted_relative c
  let K := max A (max B D)
  have hAK : A ≤ K := le_max_left _ _
  have hBK : B ≤ K := le_trans (le_max_left B D) (le_max_right _ _)
  have hDK : D ≤ K := le_trans (le_max_right B D) (le_max_right _ _)
  have h : ∀ᶠ Z in 𝓝 0, (readData Z).IsTT →
      ReducedAt c S.solve G.correction G.op ρ K Z := by
    filter_upwards [Metric.ball_mem_nhds 0 hr, hb, hG, hrel, S.integrable, S.energy_volume,
      eventually_all.mpr S.charge_integral, S.weighted_cone, weighted_rigid c]
      with Z hZ hsol hga hr' hi hv hq hcone hrig ht
    obtain ⟨ha, he, hs, _⟩ := hS Z (by simpa only [Metric.mem_ball, dist_zero_right] using hZ)
    obtain ⟨hw, hc, hu⟩ := hsol ht
    obtain ⟨hm, hf, hinv, hop, hg, hbr, hp, hpres⟩ := hga
    refine ⟨ha, hm, he, hs.trans (mul_le_mul_of_nonneg_right hAK (sq_nonneg _)),
      hg.trans (mul_le_mul_of_nonneg_right hBK (sq_nonneg _)), hw, hc, hu, hf, hinv,
      hop.trans hBK, hbr, hp, hpres ht, weighted_one_form c _ ht, hi, hv,
      weighted_adm_surface c ht hi, fun i => ?_, ?_, hcone ht, hrig ht⟩
    · exact weighted_momentum_surface ht hc i (hq i ht).1 (hq i ht).2
    · exact (hr' ht).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hDK (norm_nonneg _)) (weighted_free_nonneg Z))
  obtain ⟨ε, hε, hh⟩ := Metric.eventually_nhds_iff.mp h
  exact ⟨ε, ρ, K, hε, hρ, hA.trans_le hAK, fun Z hz => hh (y := Z) (by rwa [dist_zero_right])⟩

/-- The classical choices can be made uniformly in the positive value of ℏ. -/
theorem reduction_fixed_gravity (g : ℝ) (hg : 0 < g) :
    ∃ (S M : FreeData 5 → Unknown 5) (A : FreeData 5 → Unknown 5 ≃L[ℝ] Sources 5)
      (r ρ K : ℝ), 0 < r ∧ 0 < ρ ∧ 0 < K ∧ S 0 = 0 ∧ M 0 = 0 ∧
        HasFDerivAt S (0 : FreeData 5 →L[ℝ] Unknown 5) 0 ∧
        HasFDerivAt M (0 : FreeData 5 →L[ℝ] Unknown 5) 0 ∧
        ∀ (t : ℝ) (ht : 0 < t), ∀ Z, ‖Z‖ < r → (readData Z).IsTT →
          ReducedAt ⟨g, t, hg, ht⟩ S M A ρ K Z := by
  let c : Constants := ⟨g, 1, hg, one_pos⟩
  let S := einsteinGerm c 5
  let G := einsteinGauge c 5
  obtain ⟨r, ρ, K, hr, hρ, hK, h⟩ := weighted_reduction c
  refine ⟨S.solve, G.correction, G.op, r, ρ, K, hr, hρ, hK, S.origin, G.correction_zero, S.flat,
    G.correction_flat, fun _ _ Z hz ht => ?_⟩
  cases h Z hz ht
  constructor <;> assumption

end QG.Geometry
