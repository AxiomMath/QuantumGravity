import QG.Scalar.BlackHoles.Binding.Vacancies.BindingInstallation
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingInstallation
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingVacancyGeometry
import QG.Scalar.BlackHoles.Microscopic.Clocks.LateMomentum

/-! Compatibility of the actual binding, moving and full later emission
banks, and support criteria on the full late-clock block. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.BindingRanges
open QG.Scalar.Microscopic
open scoped InnerProductSpace

namespace QG.Scalar.Binding.MovingCompatibility

variable {c : Constants} {x : Realized c}

/-- Each moving bank is apart from the full emission bank, including
every depth, coefficient slot and reflected shape on both sides. -/
theorem moving_emission_apart (x : Realized c) (old late : ℕ → ℕ) (lower : ℕ → ℝ)
    (key : MovingPatch) (i : EmissionBanks.Key) :
    (MovingVacancyBanks.bank x old late lower key).apart (EmissionBanks.patch x i) := by
  let E := VacancyPatchBanks.bank x EmissionBanks.price EmissionBanks.label i
  have h (a : ℕ × ℕ) :
      (MovingVacancyBanks.bank x old late lower key).apart
        (vacancyFramePatch x (stripWindow (EmissionBanks.price i)) (EmissionBanks.label (i, a))) :=
    MovingVacancyBanks.emissionApart x old late lower key _
      (Nat.pair (Nat.pair i.1.toNat i.2) (Nat.pair a.1 a.2))
  constructor
  · change Disjoint (MovingVacancyBanks.bank x old late lower key).five.shapes E.five.shapes
    rw [show E.five.shapes = _ from VacancyPatchBanks.five_shapes x _ _ i,
      Set.disjoint_iUnion_right]
    exact fun a => (h a).1
  · change Disjoint (MovingVacancyBanks.bank x old late lower key).six.shapes E.six.shapes
    rw [show E.six.shapes = _ from VacancyPatchBanks.six_shapes x _ _ i,
      Set.disjoint_iUnion_right]
    exact fun a => (h a).2

/-- The only scalar amplitudes that can overlap a binding vacancy are the
pure-scalar components in degrees five and six. -/
def NoScalarVacancyWaves (x : Realized c) (v : x.H.E) : Prop :=
  ∀ n : ℕ, n = 5 ∨ n = 6 → ∀ᵐ k ∂volume, x.F.wave n v k (fun _ => sc) = 0

private theorem sector_inner_zero {n : ℕ} {I : Set ℝ} (P : Patch n) {u v : x.H.E}
    (hu : P.wave x I u) (hv : ∀ᵐ k ∂volume, x.F.wave n v k (fun _ => sc) = 0) :
    sectorInner (x.F.wave n u) (x.F.wave n v) = 0 := by
  unfold sectorInner
  trans ∫ _ : Shell n, (0 : ℂ)
  · apply integral_congr_ae
    filter_upwards [hu, hv] with k hk hvk
    apply Finset.sum_eq_zero
    intro σ _
    by_cases hσ : x.F.wave n u k σ = 0
    · simp [hσ]
    · have hs : σ = fun _ => sc := funext fun i => ((hk σ hσ).2.2.2 i).1
      rw [hs, hvk, mul_zero]
  · exact integral_zero _ _

/-- Pure-scalar sector exclusion is sufficient for orthogonality to every
physical vacancy, independently of its price or shape labels. -/
theorem inner_eq_zero_of_noScalarVacancy {I : Set ℝ} (P : Vacancy x I) {u v : x.H.E}
    (hu : P.reads u) (hv : NoScalarVacancyWaves x v) : ⟪u, v⟫_ℂ = 0 := by
  refine ((x.F.inner u v).congr_fun fun n => ?_).unique
    (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℂ)) 0)
  by_cases h5 : n = 5
  · subst n
    exact (sector_inner_zero P.five hu.2.1 (hv 5 (Or.inl rfl))).symm
  by_cases h6 : n = 6
  · subst n
    exact (sector_inner_zero P.six hu.2.2 (hv 6 (Or.inr rfl))).symm
  symm
  rw [QG.Boson.sectorInner_congr (hu.1 n h5 h6) EventuallyEq.rfl]
  simp [sectorInner]

variable {b : Radius} {p : Body.Calibration b} {f : Factors x} {M : Body.Assignment f p}

private theorem apply_eq_zero_of_inner {P : Op x.H} (hP : IsSelfAdjoint P) {v : x.H.E}
    (h : ∀ w, ⟪P w, v⟫_ℂ = 0) : P v = 0 := by
  apply ext_inner_left ℂ
  intro w
  rw [inner_zero_right, ← P.adjoint_inner_left, hP.adjoint_eq]
  exact h w

/-- A vector outside the fixed image and the pure-scalar vacancy sectors
is fixed by the installed binding. -/
theorem binding_fixes_of_support (D : Binding M) {v : x.H.E}
    (hFixed : M.fixed v = 0) (hScalar : NoScalarVacancyWaves x v) :
    f.binding v = v := by
  apply D.identityOutside
  · intro d m
    cases d with
    | zero =>
      rw [D.firstHead]
      have h := DFunLike.congr_fun (D.compression.fixedBelow m) v
      change D.compression.fixed m (M.fixed v) = D.compression.fixed m v at h
      simpa only [hFixed, map_zero] using h.symm
    | succ d =>
      apply apply_eq_zero_of_inner (D.firstChain.projection (d + 1) m).1
      intro w
      exact inner_eq_zero_of_noScalarVacancy _ (D.firstWave m d w) hScalar
  · rintro d ⟨m, i⟩
    apply apply_eq_zero_of_inner (D.assignedChain.projection d (m, i)).1
    intro w
    exact inner_eq_zero_of_noScalarVacancy _ (D.assignedWave m i d w) hScalar

/-- It suffices to check the fixed-row and scalar-vacancy support on the
whole high-clock placement pulled back by placement alone. This uses
no binding identity premise on the completed late block. -/
theorem lateBlock_binding_of_placement_support (D : Binding M) {J : ℝ} (C : Canonical.BH.HighClock x f J)
    (h : ∀ j ≥ C.s.floor, ∀ u : (C.H j).E,
      M.fixed (f.placement.symm (C.put j u)) = 0 ∧
        NoScalarVacancyWaves x (f.placement.symm (C.put j u))) (j : ℕ) (v : x.H.E) :
    f.binding (QG.Canonical.LateRanges.lateBlock C j v) =
      QG.Canonical.LateRanges.lateBlock C j v := by
  unfold QG.Canonical.LateRanges.lateBlock
  split
  · rename_i hj
    let u := (C.join j).right.pull (C.line.X.P {z | 3 * Δ C.s j < |z|})
      ((C.put j).toContinuousLinearMap.adjoint (f.placement (f.binding v)))
    let w := f.placement.symm (C.put j u)
    have hw := binding_fixes_of_support D (h j hj u).1 (h j hj u).2
    change f.binding (f.binding.symm w) = f.binding.symm w
    rw [f.binding.apply_symm_apply]
    apply f.binding.injective
    rw [f.binding.apply_symm_apply]
    exact hw
  · exact map_zero _

/-- Closed high-clock momentum support enlarges to the common open recoil
ball controlling both moving unit strips. The result uses the full late block. -/
theorem lateBlock_recoil {J : ℝ} (C : Canonical.BH.HighClock x f J) (j : ℕ)
    (hPut : C.s.floor ≤ j → ∀ u : (C.H j).E,
      RowMomentum.cut x (Metric.closedBall 0 (r j / 50)) (C.put j u) = C.put j u)
    (v : x.H.E) :
    RowMomentum.cut x (Metric.ball 0 (MovingVacancyGeometry.recoilRadius j))
      (QG.Canonical.LateRanges.lateBlock C j v) = QG.Canonical.LateRanges.lateBlock C j v := by
  refine QG.Scalar.Microscopic.momentumCut_of_subset Metric.isClosed_closedBall.measurableSet
    Metric.isOpen_ball.measurableSet ?_
    (QG.Scalar.Microscopic.lateBlock_momentumCut C j Metric.isClosed_closedBall.measurableSet hPut v)
  intro q hq
  apply MovingVacancyGeometry.closedMomentum_subset_ball j
  change ‖q‖ ≤ r j / 50
  simpa only [Metric.mem_closedBall, dist_zero_right] using hq

section Installed

variable {n : ℕ} {G : FixedCompression.Inputs p x n} (AB : BindingChainAssembly.Inputs G)
  (hf : f.binding = BindingChainAssembly.unitary AB)
  (hInstalled : x.J = f.finalMap)
  (hUnmoved : ∀ v, f.occupied (G.fixed v) = G.fixed v ∧ f.finalMap (G.fixed v) = f.stopped (G.fixed v))
  (support : BindingCompletionGraph.ExactBinSupport G AB.head)
  (physical : RapidInstalledKineticGraph x G.fixed (FixedCompression.spectrum G)
    (unitaryOp f.binding) ((f.placement.trans f.regular).trans f.particle))

private abbrev installedAssignment : Body.Assignment f p :=
  FixedCompression.assignment G
    (BindingChainAssembly.completion AB hf hUnmoved
      (BindingInstallation.rapid AB hf hInstalled hUnmoved support physical))

variable {D : MovingCompletion.Data x.H} {Q : ℕ → Op x.H}
  (AM : MovingInstallation.Inputs
    (M := installedAssignment AB hf hInstalled hUnmoved support physical) (Q := Q) D)
  {D₀ second : ℕ → Op x.H}
  (hD : ∀ j v, (EmissionBanks.depthPatch x (false, j) 0).reads (D₀ j v))
  (hY : ∀ j v, (EmissionBanks.depthPatch x (true, j) 0).reads (f.emission (second j v)))

/-- The frozen compatibility on the actual binding, moving and emission
witnesses. Its only separation premise on the heads is the binding identity. -/
theorem compatible (hBindingLate : ∀ j v, f.binding (Q j v) = Q j v) :
    Compatible (M := installedAssignment AB hf hInstalled hUnmoved support physical)
      (Q := Q) (D₀ := D₀) (A := second)
      (BindingInstallation.assigned AB hf hInstalled hUnmoved support physical)
      (MovingInstallation.moving AM) (EmissionBanks.laterVacancies x f D₀ second hD hY) := by
  constructor
  · intro m d key
    exact MovingVacancyBanks.firstApart x AM.oldStrip AM.lateStrip AM.lower m d key
  · intro i m d key
    exact MovingVacancyBanks.assignedApart x AM.oldStrip AM.lateStrip AM.lower i m d key
  · exact hBindingLate
  · intro m d side j
    exact EmissionBanks.firstApart x m d (side, j)
  · intro i m d side j
    exact EmissionBanks.assignedApart x i m d (side, j)
  · intro key side j
    exact moving_emission_apart x AM.oldStrip AM.lateStrip AM.lower key (side, j)

end Installed

end QG.Scalar.Binding.MovingCompatibility
