import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalParityFillingInstall

/-! Mount the physical parity fillings directly on the original mesh and setting. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open scoped Classical Topology InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open QG.Scalar.Microscopic.PhysicalFillingOpening (HighLevel)
open QG.Scalar.Microscopic.PhysicalStationaryLevelFilling (Level)
open QG.Scalar.Microscopic.PhysicalInstalledParityFilling (MountedLevel eventually_cross_restore)
open BodyPlacement (Filling nearestScale)

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096

/-- On every sufficiently late aperture, compress and mount the supplied
high levels with one common tail for all meshes and all high indices. -/
theorem eventually_mount_raw_mesh {c : Constants} (x : Realized c) {b : Radius}
    (p : Body.Calibration b) {τ rate rate' count ext : ℝ} {bound : ℕ → ℝ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1/2048) (hRate : 0 < rate) (hGap : rate' < rate)
    (hBound : ∀ n, 0 ≤ bound n) :
    ∀ᶠ j : ℕ in atTop, ∀ (s : IdleLaw.Setting), s.1 = j → s.2.1 ∈ Aperture.massRange j →
      ∀ (d : Mesh s), d.rate ≤ rate' →
      ∀ (L : ∀ i : HighLevel s,
        Level (x := x) p (mass s i.1) τ rate count ext bound (dimension d i.1))
        {Cpar : ℝ}, max 2 (count + 3) ≤ Cpar →
      ∃ V : ∀ i : HighLevel s, MountedLevel (x := x) p (mass s i.1) τ rate' count ext
          (fun n => Real.sqrt 2 * bound n) (dimension d i.1),
        (∀ i, MountedLevel.FromCompression (L i) (V i)) ∧
        (∀ i k, Filling x p (mass s i.1) τ Cpar ((V i).vector k)) ∧
        (∀ i k, x.θ.boundary.symmetry.sign ((V i).vector k) = (V i).vector k) ∧
        (∀ i k k', ⟪(V i).vector k, (V i).vector k'⟫_ℂ = if k = k' then 1 else 0) ∧
        (∀ (i i' : HighLevel s) (k : Fin (dimension d i.1)) (k' : Fin (dimension d i'.1)),
          (i,k.val) ≠ (i',k'.val) → ∀ X Y : Space3,
            ⟪restore x 0 X ((V i).vector k), restore x 0 Y ((V i').vector k')⟫_ℂ = 0) := by
  have hτ₈ : τ ≤ 1/8 := hτ'.trans (by norm_num)
  obtain ⟨m₀, h₀⟩ := QG.Scalar.Microscopic.PhysicalFillingParityRank.exists_mesh_mass_floor
    (x := x) (p := p) (τ := τ) (count := count) (ext := ext) hRate hGap hBound
  obtain ⟨m₁, h₁⟩ := eventually_atTop.mp (QG.Scalar.Microscopic.PhysicalDoubleMarkerMount.eventually_inputs
    (x := x) (p := p) (rate := rate') (count := count) (ext := ext)
    (bound := fun n => Real.sqrt 2 * bound n) hτ hτ₈)
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9/10)).comp hr
  filter_upwards [ht.eventually_ge_atTop (max m₀ m₁),
    eventually_cross_restore (x := x) p hτ.le hτ'] with j hj hCross s hs hRange d hMesh L Cpar hCpar
  have hThreshold : max m₀ m₁ ≤ threshold s := by
    simpa only [Function.comp_apply, threshold, hs] using hj
  have hOne : 1 ≤ threshold s := by
    have hr₁ : 1 ≤ r s.1 := by unfold r; exact one_le_pow₀ (by norm_num)
    exact Real.one_le_rpow hr₁ (by norm_num)
  have available (i : HighLevel s) :
      ∃ V : MountedLevel (x := x) p (mass s i.1) τ rate' count ext
          (fun n => Real.sqrt 2 * bound n) (dimension d i.1),
        MountedLevel.FromCompression (L i) V := by
    have hMass := hThreshold.trans i.2.le
    obtain ⟨C, hm, hRank, hDim, _⟩ := h₀ d i.1 ((le_max_left _ _).trans hMass) hMesh (L i)
    obtain ⟨R, ⟨S⟩⟩ := h₁ (mass s i.1) ((le_max_right _ _).trans hMass)
      (C.toLevel hm hMesh hRank hDim hBound).input
    exact ⟨MountedLevel.ofCompression C hm hMesh hRank hDim hBound R S,
      C, hm, hMesh, hRank, hDim, hBound, R, S, rfl⟩
  let V (i : HighLevel s) := Classical.choose (available i)
  refine ⟨V, fun i => Classical.choose_spec (available i), ?_,
    fun i => (V i).fixed, fun i => (V i).gram, ?_⟩
  · intro i k
    have ha : 1 ≤ nearestScale (mass s i.1) := by
      rw [← (V i).compressed.input.scale_eq]
      exact one_le_pow₀ (by exact_mod_cast (V i).compressed.input.bands.pos)
    exact (V i).filling hCpar (hOne.trans i.2.le) ha hτ hτ₈ k
  · intro i i' k k' hne X Y
    by_cases he : i = i'
    · subst i'
      exact (V i).restore_inner_eq_zero (fun hk => hne (by rw [hk])) X Y
    · exact hCross s hs hRange i i' he (V i) (V i') k k' X Y

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
