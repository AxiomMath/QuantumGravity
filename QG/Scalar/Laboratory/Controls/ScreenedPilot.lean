import QG.Scalar.Laboratory.Controls.PatternLibrary

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.ScalarModel.Lab QG.Canonical.CellPatterns

private def cellPullback (p : Space3) (d : ℝ) (hd : 0 < d) : Space3 ≃ₜ Space3 :=
  (Homeomorph.addRight (-p)).trans (Homeomorph.smulOfNeZero d hd.ne').symm

private theorem cellPullback_apply (p x : Space3) {d : ℝ} (hd : 0 < d) :
    cellPullback p d hd x = d⁻¹ • (x - p) := by
  simp [cellPullback, sub_eq_add_neg, Homeomorph.smulOfNeZero_symm_apply]

private theorem cellPullback_dist (p x y : Space3) {d : ℝ} (hd : 0 < d) :
    dist (cellPullback p d hd x) y = d⁻¹ * dist x (p + d • y) := by
  simp only [cellPullback_apply, dist_eq_norm]
  have h : d⁻¹ • (x - p) - y = d⁻¹ • (x - (p + d • y)) := by
    rw [show x - (p + d • y) = x - p - d • y by abel]
    simp only [smul_sub, inv_smul_smul₀ hd.ne']
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]

private theorem cellPullback_ball (p a : Space3) (r : ℝ) {d : ℝ} (hd : 0 < d) :
    cellPullback p d hd ⁻¹' Metric.ball a r = Metric.ball (p + d • a) (d * r) := by
  ext x
  simp only [mem_preimage, Metric.mem_ball, cellPullback_dist _ _ _ hd, inv_mul_lt_iff₀ hd]

private theorem dilated_test_support {f g : Test} {p a : Space3} {d r t : ℝ}
    (hd : 0 < d) (he : ∀ x, f x = t * g (d⁻¹ • (x - p)))
    (hg : tsupport (g : Function3) ⊆ Metric.ball a r) :
    tsupport (f : Function3) ⊆ Metric.ball (p + d • a) (d * r) := by
  have hFun : (f : Function3) = t • ((g : Function3) ∘ cellPullback p d hd) := by
    funext x
    simp [he x, cellPullback_apply]
  rw [hFun]
  refine (tsupport_smul_subset_right (fun _ => t) _).trans ?_
  rw [tsupport_comp_eq_preimage, ← cellPullback_ball p a r hd]
  exact preimage_mono hg

/-- A physical dilation carries each component support into the corresponding physical ball. -/
theorem dilated_sliceSupport {f g : Slice} {p a : Space3} {d r : ℝ}
    (h : Dilated f g p d) (hg : SliceSupport g (Metric.ball a r)) :
    SliceSupport f (Metric.ball (p + d • a) (d * r)) :=
  ⟨dilated_test_support h.1 (fun x => (h.2 x).1) hg.1,
    fun i j => dilated_test_support h.1 (fun x => (h.2 x).2 i j) (hg.2 i j)⟩

private theorem transform_dilated {f g : Test} {p : Space3} {d t : ℝ}
    (hd : 0 < d) (he : ∀ x, f x = t * g (d⁻¹ • (x - p))) (k : Space3) :
    transform f k = (t : ℂ) * (d : ℂ)^3 * Complex.exp (-Complex.I * ⟪k,p⟫_ℝ) *
      transform g (d • k) := by
  let H : Space3 → ℂ := fun x => Complex.exp (-Complex.I * ⟪k,x⟫_ℝ) * f x
  let J : Space3 → ℂ := fun x => Complex.exp (-Complex.I * ⟪d • k,x⟫_ℝ) * g x
  let phase := Complex.exp (-Complex.I * ⟪k,p⟫_ℝ)
  have hHJ (x : Space3) : H (x + p) = ((t : ℂ) * phase) * J (d⁻¹ • x) := by
    have hinner : ⟪d • k,d⁻¹ • x⟫_ℝ = ⟪k,x⟫_ℝ := by
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hd.ne',
        one_mul]
    dsimp [H, J, phase]
    rw [he, add_sub_cancel_right, hinner, inner_add_right]
    push_cast
    rw [mul_add, Complex.exp_add]
    ring
  have hIntegral : (∫ x, H x) = ((t : ℂ) * phase) * ((d : ℂ)^3 * ∫ x, J x) := by
    rw [← integral_add_right_eq_self H p]
    simp_rw [hHJ]
    rw [integral_const_mul,
      Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Space3) J hd.le,
      finrank_euclideanSpace, Fintype.card_fin, Complex.real_smul]
    push_cast
    rfl
  unfold transform
  change _ * (∫ x, H x) = _ * (_ * ∫ x, J x)
  rw [hIntegral]
  ring

private theorem project_dilated (k : Space3) {d : ℝ} (hd : 0 < d) :
    Project (d • k) = Project k := by
  by_cases hk : k = 0
  · simp [hk]
  ext i j
  simp only [Project, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul, norm_smul,
    Real.norm_eq_abs, abs_of_pos hd, mul_pow]
  have hn := norm_ne_zero_iff.mpr hk
  field_simp [hd.ne']

/-- Dilation preserves a screen matrix. The scalar seed gains the factor d^6
in addition to the profile's amplitude. -/
theorem dilated_screen {f g : Slice} {p : Space3} {d : ℝ} {C : Mat3}
    (h : Dilated f g p d) (hg : Screen C g.1) : Screen C f.1 := by
  obtain ⟨seed, hCompact, hScreen⟩ := hg
  let A : ℝ := d ^ (-3 / 2 : ℝ)
  let S : Function3 := (A * d^6) • ((seed : Function3) ∘ cellPullback p d h.1)
  have hS : HasCompactSupport S :=
    (hCompact.comp_homeomorph _).smul_left (f := fun _ => A * d^6)
  have hSmooth : ContDiff ℝ (⊤ : ℕ∞) S := by
    have hE : S = fun x => (A * d^6) * seed (d⁻¹ • (x - p)) := by
      funext x
      simp [S, cellPullback_apply]
    rw [hE]
    exact contDiff_const.mul ((seed.smooth ⊤).comp (by fun_prop))
  let s : Test := hS.toSchwartzMap hSmooth
  refine ⟨s, hS, fun i j k => ?_⟩
  have hs (x : Space3) : s x = (A * d^6) * seed (d⁻¹ • (x - p)) := by
    change S x = _
    simp [S, cellPullback_apply]
  rw [transform_dilated h.1 (fun x => (h.2 x).2 i j) k,
    transform_dilated h.1 hs k, hScreen,
    show TTproject (d • k) C = TTproject k C by simp only [TTproject, project_dilated k h.1],
    norm_smul, Real.norm_eq_abs, abs_of_pos h.1]
  push_cast
  ring

/-- A supported, purely tensor screened pattern satisfies the laboratory shape
clause after placement at any positive cell scale. -/
theorem dilated_tensorRailShape {f g : Slice} {p : Space3} {d : ℝ} {C : Mat3}
    (h : Dilated f g p d) (hSupport : SliceSupport g (Metric.ball 0 0.4))
    (hScalar : g.2 = 0) (hSymm : C.IsSymm) (hScreen : Screen C g.1) :
    RailShape f true p d := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [mul_comm d] using dilated_sliceSupport h hSupport
  · ext x
    rw [(h.2 x).1, hScalar]
    simp
  · obtain ⟨seed, hCompact, hEq⟩ := dilated_screen h hScreen
    exact ⟨C, seed, hSymm, hCompact, hEq⟩

/-- Relabel a disjoint packing while carrying it to a common physical cell. -/
theorem dilated_disjointCells {ι κ : Type} {F : ι → Slice} {G : κ → Slice}
    {I : Set ι} {J : Set κ} {index : ι → κ} {p : Space3} {d : ℝ}
    (hd : 0 < d) (hIndex : Set.InjOn index I) (hMap : Set.MapsTo index I J)
    (hDilated : ∀ k ∈ I, Dilated (F k) (G (index k)) p d)
    (hCells : Library.disjointCells G J 1) :
    Library.disjointCells F I d := by
  obtain ⟨a, r, hBall, hPair⟩ := hCells
  refine ⟨fun k => p + d • a (index k), fun k => d * r (index k), ?_, ?_⟩
  · intro k hk
    obtain ⟨hr, hrMax, hSupport⟩ := hBall (index k) (hMap hk)
    refine ⟨mul_pos hd hr, ?_, dilated_sliceSupport (hDilated k hk) hSupport⟩
    rw [mul_comm (0.4 : ℝ) d]
    exact mul_lt_mul_of_pos_left (by simpa only [mul_one] using hrMax) hd
  · intro k hk l hl hkl
    have hne : index k ≠ index l := fun h => hkl (hIndex hk hl h)
    change Disjoint (Metric.ball (p + d • a (index k)) (d * r (index k)))
      (Metric.ball (p + d • a (index l)) (d * r (index l)))
    rw [← cellPullback_ball p _ _ hd, ← cellPullback_ball p _ _ hd]
    exact (hPair (hMap hk) (hMap hl) hne).preimage _

/-- Each preset's normalized configuration head uses the same fixed diagonal screen. -/
theorem dualPatternLibrary_pilotFiducial_screen (i : Fin 2) :
    Screen fiducialScreen (dualPatternLibrary.pattern (dualPatternLibrary.pilot i 0)).1 := by
  rw [dualPatternLibrary_pilotFiducial]
  by_cases hi : i = 0
  · simpa only [dualPilotStencil, hi, ite_true, centralRigidStencil] using rigidFiducial_screen
  · simpa only [dualPilotStencil, hi, ite_false, secondRigidStencil] using secondRigidFiducial_screen

/-- The configuration, clock, tag and enable slots have symmetric screen witnesses. -/
theorem dualPatternLibrary_pilotHead_screen (i : Fin 2) (j : Fin 10)
    (hj : j = 0 ∨ 7 ≤ j.val) :
    let z := dualPatternLibrary.pattern (dualPatternLibrary.pilot i j)
    z.2 = 0 ∧ ∃ C : Mat3, C.IsSymm ∧ Screen C z.1 := by
  rcases hj with rfl | hj
  · exact ⟨congrArg Prod.snd (dualPatternLibrary_pilotFiducial i),
      fiducialScreen, fiducialScreen_symm, dualPatternLibrary_pilotFiducial_screen i⟩
  · let k : Fin 3 := ⟨j.val - 7, by omega⟩
    have hk : k.natAdd 7 = j := by
      apply Fin.ext
      change 7 + (j.val - 7) = j.val
      omega
    rw [← hk]
    exact ⟨(dualPatternLibrary_pilotAuxiliary_screen i k).1, screenForm false,
      screenForm_symm false, (dualPatternLibrary_pilotAuxiliary_screen i k).2⟩

/-- Both presets satisfy the relay-head shape clause wherever installed via `pilotAt`. -/
theorem dualPatternLibrary_pilotAt_headShape {ι : Type} {F : ι → Slice}
    {P : Pilot ι} {p : Space3} {d : ℝ}
    (h : dualPatternLibrary.pilotAt F P p d) :
    ∀ k ∈ heads P, RailShape (F k) true p d := by
  obtain ⟨i, hi⟩ := h
  rintro k ⟨j, hj, rfl⟩
  obtain ⟨hScalar, C, hSymm, hScreen⟩ := dualPatternLibrary_pilotHead_screen i j hj
  exact dilated_tensorRailShape (hi j)
    (dualPatternLibrary.compact (dualPatternLibrary.pilot i j)) hScalar hSymm hScreen

end QG.Scalar.Laboratory
