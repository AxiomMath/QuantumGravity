import QG.Geometry.Constraints.WittenFlux
import QG.Geometry.Constraints.BranchRadius

/-! Existence of the full family of Witten spinors about flat data and the sharp energy
cone on the ball. -/

noncomputable section
open Matrix Filter
open scoped Topology ENNReal
namespace QG.Geometry
open ScalarModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {h F e P : E → Metric3} {c : Constants}

theorem wit_solve (c : Constants) (hh : MetricGerm 5 h)
    (hf : MetricGerm 5 F) (he : MetricGerm 5 e)
    (hp : ∀ i j, SobGerm 6 1 false (fun y x => P y x i j)) :
    ∃ W : E → Spinor →L[ℝ] SobSpin 8 0, W 0 = 0 ∧ AnalyticAt ℝ W 0 ∧
      ∀ᶠ y in 𝓝 0, (∀ x, (P y x).IsSymm) → ∀ (v : Spinor) (x : Space3),
        pauliSum (witDerivative (e y) (omega (h y) (F y) (e y))
          (frameStress c (h y) (P y) (F y)) (spinAtEnd v (W y v)) x) = 0 := by
  let A := fun y i x => framePauli (e y) i x - pauli i
  let B := fun y => spinMass (e y) (omega (h y) (F y) (e y)) (frameStress c (h y) (P y) (F y))
  obtain ⟨W, hz, ha, hw⟩ := twisted_dirac A B (pauli_delta he)
    (mass_germ he (omega_germ hh hf he) (stress_germ c hh hf hp))
  refine ⟨W, hz, ha, ?_⟩
  filter_upwards [hw] with y hy hs v x
  rw [wit_formula _ _ _ _ _ (stress_symm _ _ _ _ _ (hs x))]
  simpa only [A, add_sub_cancel] using! hy v x

theorem frame_near (hh : MetricGerm 5 h) (hf : MetricGerm 5 F) (he : MetricGerm 5 e)
    (hp : ∀ i j, SobGerm 6 1 false (fun y x => P y x i j)) :
    ∀ᶠ y in 𝓝 0, (∀ x, (F y x).IsSymm) → OrthoFrame (h y) (F y) (e y) →
      FrameAtEnd (h y) (F y) (e y) (P y) := by
  filter_upwards [hh.end_estimates, hh.inverse_germ.end_estimates, hf.end_estimates,
    he.end_estimates, hh.volume_end, hh.volume_smooth,
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      ((hp i j).lower (by decide : 1 ≤ 6)).smooth,
    eventually_all.mpr fun i => eventually_all.mpr fun j => (hp i j).decay.eventually_falls]
    with y hm hi hm' he' hv hs hp' hd hf' hO
  exact ⟨hO, hf', hm, hi, hm', he', hv, hs, hp', hd⟩

set_option synthInstance.maxSize 1024

theorem SolutionGerm.cone (S : SolutionGerm c 5) :
    ∀ᶠ Z in 𝓝 0, ∀ z, includeLabel 5 z = Z → ‖momentum3 z‖ ≤ adm c (S.atLabel z) := by
  let m := fun Z => (readData Z).metric c (readPotential (S.solve Z))
  let P := fun Z => (readData Z).momentum c (readPotential (S.solve Z))
  have hh : MetricGerm 5 m := S.bounds.metric c
  have hp : ∀ i j, SobGerm 6 1 false (fun y x => P y x i j) := S.bounds.momentum c
  obtain ⟨F, e, hf, he, hO⟩ := hh.frames
  obtain ⟨W, _, _, hw⟩ := wit_solve c hh hf he hp
  filter_upwards [frame_near hh hf he hp, hO, hw, S.near le_rfl (by norm_num : (0:ℝ) < 1)]
    with Z hF hO' hw' hS z hz
  obtain ⟨hr, hn, hc⟩ := hS z hz
  have hm : m Z = metric c z (S.atLabel z) := by
    dsimp only [m]
    rw [← hz, readData_include]
    rfl
  have hm' : P Z = piTensor c z (S.atLabel z) := by
    dsimp only [P]
    rw [← hz, readData_include]
    rfl
  rw [hm, hm'] at hF hw'
  rw [hm] at hO'
  obtain ⟨hs, horth⟩ := hO' (fun x => Matrix.ext fun i j => metric_symmetric c z _ x j i)
  apply wit_cone hc hr (hn.trans ENNReal.ofReal_lt_top) (hF hs horth)
  exact fun v => ⟨spinAtEnd v (W Z v), spinAtEnd_end _ _, hw' (tensor_symm c z _) v⟩

theorem einstein_cone (c : Constants) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z, smallData ε z → ‖momentum3 z‖ ≤ adm c (einsteinSolve c z) := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp (einsteinGerm c 5).cone
  refine ⟨ε, hε, fun z hz => h (y := includeLabel 5 z) ?_ z rfl⟩
  rw [dist_zero_right]
  exact smallData_include hz

end QG.Geometry
