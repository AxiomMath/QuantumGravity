import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexFramePatch

/-! A finite Cartesian-pole cover of the normalized cubical ring. -/

noncomputable section

open Filter Set Metric
open scoped Topology ContDiff InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel

open private wickVertexFramePole_smooth from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexFrame

set_option maxHeartbeats 1000000

private theorem wickVertexFramePole_axis_entry (k : Space3) (i j : Axis) :
    wickVertexFramePole (EuclideanSpace.single i 1) k j =
      (if j = i then 1 else 0) - (k i / ‖k‖^2) * k j := by
  simp [wickVertexFramePole, EuclideanSpace.inner_single_right, EuclideanSpace.single, eq_comm]

private theorem wickVertexFramePole_exists_axis (k : Space3) :
    ∃ i : Axis, wickVertexFramePole (EuclideanSpace.single i 1) k ≠ 0 := by
  by_cases hk : k (0 : Axis) = 0
  · refine ⟨0, ?_⟩
    intro h
    have he := congrArg (fun v : Space3 => v (0 : Axis)) h
    change wickVertexFramePole (EuclideanSpace.single 0 1) k 0 = 0 at he
    rw [wickVertexFramePole_axis_entry] at he
    simp [hk] at he
  · refine ⟨1, ?_⟩
    intro h
    have he₀ := congrArg (fun v : Space3 => v (0 : Axis)) h
    have he₁ := congrArg (fun v : Space3 => v (1 : Axis)) h
    change wickVertexFramePole (EuclideanSpace.single 1 1) k 0 = 0 at he₀
    change wickVertexFramePole (EuclideanSpace.single 1 1) k 1 = 0 at he₁
    rw [wickVertexFramePole_axis_entry] at he₀ he₁
    have hterm : k (1 : Axis) / ‖k‖^2 = 0 := by
      have hprod : (k (1 : Axis) / ‖k‖^2) * k (0 : Axis) = 0 := by
        simpa only [ite_eq_right (by decide : (0 : Axis) ≠ 1), zero_sub, neg_eq_zero] using he₀
      exact (mul_eq_zero.mp hprod).resolve_right hk
    simp [hterm] at he₁

/-- A normalized nonzero momentum is in the core of a smooth patch whose
pole is a Cartesian axis and whose enlarged support stays transverse. -/
theorem wickVertexFramePatch_at (k : Space3) (hk : k ≠ 0) :
    ∃ P : WickVertexFramePatch, P.center = k ∧
      (∃ i : Axis, P.pole = EuclideanSpace.single i 1) ∧ k ∈ ball P.center P.bump.rIn := by
  obtain ⟨i, hi⟩ := wickVertexFramePole_exists_axis k
  let w : Space3 := EuclideanSpace.single i 1
  have hU : ∀ᶠ z in 𝓝 k, z ≠ 0 ∧ wickVertexFramePole w z ≠ 0 :=
    (eventually_ne_nhds hk).and ((wickVertexFramePole_smooth w hk).continuousAt.eventually_ne hi)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  let B : ContDiffBump k :=
    { rIn := r / 4
      rOut := r / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let P : WickVertexFramePatch :=
    { center := k
      pole := w
      bump := B
      transverse := fun y hy => hball (closedBall_subset_ball (half_lt_self hr) hy) }
  exact ⟨P, rfl, ⟨i, rfl⟩, mem_ball_self B.rIn_pos⟩

/-- A single finite patch family works on the normalized compact ring. Positive
dilations give the patches on all its physical dyadic copies. -/
theorem wickVertexFramePatch_finiteCover {K : Set Space3} (hK : IsCompact K) (h₀ : 0 ∉ K) :
    ∃ T : Finset WickVertexFramePatch,
      (∀ P ∈ T, ∃ i : Axis, P.pole = EuclideanSpace.single i 1) ∧
      ∀ k ∈ K, ∃ P ∈ T, k ∈ ball P.center P.bump.rIn := by
  classical
  have hLoc (k : K) := wickVertexFramePatch_at k.1 (by
    intro heq
    exact h₀ (heq ▸ k.2))
  choose P _ hPole hCore using hLoc
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover
    (fun k : K => ball (P k).center (P k).bump.rIn) (fun _ => isOpen_ball)
    (fun k hk => mem_iUnion.mpr ⟨⟨k, hk⟩, hCore ⟨k, hk⟩⟩)
  refine ⟨T.image P, ?_, ?_⟩
  · intro Q hQ
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hQ
    exact hPole k
  · intro k hk
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hT hk)
    obtain ⟨hjt, hmem⟩ := mem_iUnion.mp hj
    exact ⟨P j, Finset.mem_image_of_mem P hjt, hmem⟩

/-- The normalized maximum-norm ring `1 ≤ ‖k‖∞ ≤ 2` fixes the patch
family independently of the physical shell and the three dyadic leg scales. -/
theorem wickVertexFramePatch_cubicalRing :
    ∃ T : Finset WickVertexFramePatch,
      (∀ P ∈ T, ∃ i : Axis, P.pole = EuclideanSpace.single i 1) ∧
      ∀ k : Space3, 1 ≤ ‖k.ofLp‖ → ‖k.ofLp‖ ≤ 2 →
        ∃ P ∈ T, k ∈ ball P.center P.bump.rIn := by
  let K₀ : Set (Fin 3 → ℝ) := {x | 1 ≤ ‖x‖} ∩ closedBall 0 2
  have hK₀ : IsCompact K₀ :=
    (isCompact_closedBall 0 2).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter isClosed_closedBall) inter_subset_right
  let K : Set Space3 := (WithLp.toLp 2 : (Fin 3 → ℝ) → Space3) '' K₀
  have hK : IsCompact K := hK₀.image (PiLp.continuous_toLp 2 (fun _ : Axis => ℝ))
  have h₀ : 0 ∉ K := by
    rintro ⟨x, hx, heq⟩
    have h := congrArg (WithLp.ofLp : Space3 → Fin 3 → ℝ) heq
    change x = 0 at h
    exact (by norm_num : ¬ (1 : ℝ) ≤ ‖(0 : Fin 3 → ℝ)‖) (h ▸ hx.1)
  obtain ⟨T, hPole, hT⟩ := wickVertexFramePatch_finiteCover hK h₀
  refine ⟨T, hPole, ?_⟩
  intro k h₁ h₂
  exact hT k ⟨k.ofLp, ⟨h₁, by simpa [mem_closedBall, dist_zero_right] using h₂⟩, rfl⟩

end QG.Scalar.Fields
