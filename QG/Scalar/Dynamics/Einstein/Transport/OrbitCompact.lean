import QG.Scalar.Fields.Peierls.WaitRankCutoff
import QG.Scalar.Geometry.Flow.ScaleLimit
import QG.Scalar.Integration.Experiments.RegisteredCommonChart
import QG.Scalar.Dynamics.Einstein.Fluctuations.FittedCentre

/-! Compactness of the exact marked phases and a common limit with the fitted centres. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Witness QG.Approximation
open QG.Scalar.Fields QG.Scalar.Fields.ReadingOrbit QG.Scalar.Fields.WaitRankCutoff
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false

variable {c : Constants} {C : Chart c} {e : Canonical.Evolution C} {U : Set History}

private theorem marked_states_eq (e : Canonical.Evolution C) (U : Set History) :
    insert (0 : Amp) {z | ∃ d ∈ U, ∃ h, Mark d h ∧ Canonical.follow e h = z} =
      insert 0 (reachedStates e U) := by
  have hDates (T : ℝ) : (fun s : ℝ => s * T) '' Icc 0 1 = uIcc 0 T := by
    simpa only [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1), zero_mul, one_mul] using
      image_mul_const_uIcc T (0 : ℝ) 1
  ext z
  simp only [mem_insert_iff, mem_ofPred_eq]
  constructor
  · rintro (rfl | ⟨d, hd, h, hm, rfl⟩)
    · exact Or.inl rfl
    rcases hm with rfl | ⟨i, hi, s, hs, rfl⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨d, hd, i, hi, s * waitTime d i, ?_, (follow_prefixAt e hi s).symm⟩
      rw [← hDates]
      exact mem_image_of_mem _ hs
  · rintro (rfl | ⟨d, hd, i, hi, t, ht, rfl⟩)
    · exact Or.inl rfl
    · rw [← hDates] at ht
      obtain ⟨s, hs, rfl⟩ := ht
      exact Or.inr ⟨d, hd, prefixAt d i s, Or.inr ⟨i, hi, s, hs, rfl⟩, follow_prefixAt e hi s⟩

/-- The empty mark and all signed wait marks have compact order-two coordinates. -/
theorem isCompact_marked_coordinates (he : OrbitStability e) (hU : Canonical.GoodFamily e U) :
    IsCompact (Canonical.BH.RegularFlow.coordinates 2 ''
      insert (0 : Amp) {z | ∃ d ∈ U, ∃ h, Mark d h ∧ Canonical.follow e h = z}) := by
  rw [marked_states_eq, image_insert_eq]
  exact (isCompact_reachedStates he hU).insert _

/-- The compact exact orbit supplies a smooth common limit for a sequence of marks
and any fitted centres whose order-six errors tend to zero. -/
theorem fitted_mark_subseq (he : OrbitStability e) (hU : Canonical.GoodFamily e U)
    {L : ℕ → ℝ} {d h : ℕ → History} {y : ℕ → Amp} (hd : ∀ n, d n ∈ U)
    (hk : ∀ n, Mark (d n) (h n)) (hy : FittedCentre c L y)
    (hClose : Tendsto (fun n => xNorm 6 (y n - Canonical.follow e (h n))) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (z : Amp), StrictMono φ ∧ SmoothEnergy z ∧ xNorm 6 z ≤ e.bound * e.small ∧
      Tendsto (fun n => xNorm 2 (Canonical.follow e (h (φ n)) - z)) atTop (𝓝 0) ∧
      Tendsto (fun n => xNorm 2 (y (φ n) - z)) atTop (𝓝 0) := by
  let a := fun n => Canonical.follow e (h n)
  have hSmooth (n : ℕ) : SmoothEnergy (a n) := (mark_bound e hU (hd n) (hk n)).1
  obtain ⟨_, ⟨z, hz, rfl⟩, φ, hφ, hCoords⟩ :=
    (isCompact_marked_coordinates he hU).tendsto_subseq (x := fun n => Canonical.BH.RegularFlow.coordinates 2 (a n))
      (fun n => mem_image_of_mem _ (mem_insert_of_mem _ ⟨d n, hd n, h n, hk n, rfl⟩))
  have hzBound : SmoothEnergy z ∧ xNorm 6 z ≤ e.bound * e.small := by
    rcases mem_insert_iff.mp hz with rfl | ⟨d₀, hd₀, h₀, hm₀, rfl⟩
    · refine ⟨x_zero, ?_⟩
      rw [xNorm_zero]
      exact mul_nonneg (zero_le_one.trans e.positive.2.2.2.1) e.positive.2.1.le
    · exact mark_bound e hU hd₀ hm₀
  have hExact := xNorm_sub_tendsto_of_coordinates (hzBound.1 2)
    (Eventually.of_forall fun n => hSmooth (φ n) 2) hCoords
  have hDiff (n : ℕ) : X 6 (y n - a n) := x_sub (hy.smooth n 6) (hSmooth n 6)
  have hNear : Tendsto (fun n => xNorm 2 (y (φ n) - a (φ n))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hClose.comp hφ.tendsto_atTop) (fun _ => xNorm_nonneg _ _)
      (fun n => (lower_X (by decide : 2 ≤ 6) (hDiff (φ n))).2)
  have hSum : Tendsto (fun n => xNorm 2 (y (φ n) - a (φ n)) + xNorm 2 (a (φ n) - z))
      atTop (𝓝 0) := by
    simpa only [add_zero] using hNear.add hExact
  refine ⟨φ, z, hφ, hzBound.1, hzBound.2, hExact, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum
    (fun _ => xNorm_nonneg _ _) (fun n => ?_)
  simpa only [sub_add_sub_cancel] using xNorm_add_le (x_sub (hy.smooth (φ n) 2) (hSmooth (φ n) 2))
    (x_sub (hSmooth (φ n) 2) (hzBound.1 2))

variable {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)
    {P : WeightedAxes} {m : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws P m) (o : OperatingData completedHilbert)

/-- The registered background uses the radius and gradient of the selected branch. -/
theorem registered_orbit_stability : OrbitStability (D.background F p o) :=
  OrbitStability.ofHamiltonian (D.background F p o) D.A.toHamiltonianBranch D.radius.le D.gradient

/-- Fitted marks of the registered background share a smooth order-two limit
after strict extraction, with the registered order-six bound. -/
theorem registered_fitted_mark_subseq {U : Set History}
    (hU : Canonical.GoodFamily (D.background F p o) U) {L : ℕ → ℝ} {d h : ℕ → History}
    {y : ℕ → Amp} (hd : ∀ n, d n ∈ U) (hk : ∀ n, Mark (d n) (h n))
    (hy : FittedCentre c L y)
    (hClose : Tendsto (fun n => xNorm 6 (y n - Canonical.follow (D.background F p o) (h n)))
      atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (z : Amp), StrictMono φ ∧ SmoothEnergy z ∧
      xNorm 6 z ≤ D.e.bound * D.e.small ∧
      Tendsto (fun n => xNorm 2 (Canonical.follow (D.background F p o) (h (φ n)) - z))
        atTop (𝓝 0) ∧ Tendsto (fun n => xNorm 2 (y (φ n) - z)) atTop (𝓝 0) :=
  fitted_mark_subseq (registered_orbit_stability D F p o) hU hd hk hy hClose

end QG.Scalar.Dynamics.Einstein
