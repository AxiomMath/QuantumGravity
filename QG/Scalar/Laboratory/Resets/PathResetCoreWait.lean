import QG.Scalar.Laboratory.Resets.PathResetCompactResidual
import QG.Scalar.Laboratory.Resets.PathResetLoadedBlank

/-! Extending the applied comparison on fixed coherent vectors to the moving
reset residual, in the exact noiseless load chart. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Paths Boson Recognition Witness Records
open private pair_total_of_total from QG.Scalar.Laboratory.Paths.PathCoordinateJoin
open private total_of_surjective from QG.Scalar.Laboratory.Resets.PathResetJoinedCarrier
open private resetFieldUnitary_trans from QG.Scalar.Laboratory.Resets.PathResetSandwich

/-- The exact load after mapping out of the comoving cut. -/
def pathResetLoadChart {c : Constants} {x : Realized c} (S : Sectors x.H)
    (w : Field x) (l : Layout) (r L : ℝ) (i : Path) : Unitary x.H x.H :=
  ((S.scaling L).trans x.J).trans (load w l r L 0 i)

/-- The actual signed wait transported into the cut and through the exact
noiseless load for this path. -/
def pathResetComovingWait {c : Constants} {x : Realized c} (S : Sectors x.H)
    (w : Field x) (l : Layout) (r L : ℝ) (i : Path) (τ : ℝ) : Unitary x.H x.H :=
  let P := pathResetLoadChart S w l r L i
  (P.trans (x.wait (τ / L))).trans P.symm

set_option maxHeartbeats 700000 in
/-- For the exact noiseless physical load, uniform applied comparison on each
fixed annular coherent vector implies the same uniform comparison on every
norm-convergent family in the original joint carrier. -/
theorem pathReset_shortWait_of_core {c : Constants} {x : Realized c} {Y : Hilbert}
    (S : Sectors x.H) (w : Field x) (l : Layout) (r T : ℝ)
    (J : Split x.H pathMemory Y) (L : ℕ → ℝ) (z : ℕ → Y.E) {y : Y.E}
    (hz : Tendsto z atTop (𝓝 y))
    (hCore : ∀ a : Label, BoundedLabel c.hbar a → ∀ ε > (0 : ℝ),
      ∀ᶠ j in atTop, ∀ (i : Path) (τ : ℝ), |τ| ≤ T →
        ‖pathResetComovingWait S w l r (L j) i τ (S.expVec (amplitude c.hbar a)) -
          forward c.hbar τ (energy x l r i) • S.expVec (amplitude c.hbar a)‖ < ε) :
    ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ (i : Path) (τ : ℝ), |τ| ≤ T →
      let v := pathResetFieldUnitary J (pathResetLoadChart S w l r (L j) i) (z j)
      ‖pathResetFieldUnitary J (x.wait (τ / L j)) v -
        forward c.hbar τ (energy x l r i) • v‖ < ε := by
  let P := ℕ × (Path × ℝ)
  let allowed : Set (Path × ℝ) := {p | |p.2| ≤ T}
  let F : Filter P := atTop ×ˢ 𝓟 allowed
  let U (p : P) := pathResetComovingWait S w l r (L p.1) p.2.1 p.2.2
  let phase (p : P) := forward c.hbar p.2.2 (energy x l r p.2.1)
  let D (p : P) : Op Y :=
    (1 / 2 : ℂ) • (unitaryOp (pathResetFieldUnitary J (U p)) - phase p • 1)
  have hApply (p : P) (v : Y.E) :
      D p v = (1 / 2 : ℂ) • (pathResetFieldUnitary J (U p) v - phase p • v) := rfl
  have hNorm (p : P) (v : Y.E) : ‖D p v‖ ≤ ‖v‖ := by
    rw [hApply, norm_smul]
    calc
      _ ≤ ‖(1 / 2 : ℂ)‖ *
          (‖pathResetFieldUnitary J (U p) v‖ + ‖phase p • v‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
      _ = _ := by
        rw [LinearIsometryEquiv.norm_map, norm_smul, show ‖phase p‖ = 1 from forwardNorm _ _ _,
          one_mul]
        norm_num
        ring
  let e (a : {a : Label // BoundedLabel c.hbar a}) := S.expVec (amplitude c.hbar a.1)
  have hTotal : Total e := by
    apply (totalSpan _).mpr
    have he : Set.range e = (fun a => S.expVec (amplitude c.hbar a)) '' {a | BoundedLabel c.hbar a} := by
      ext v
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨a.1, a.2, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨⟨a, ha⟩, rfl⟩
    rw [he]
    exact S.annular_dense c.quantum
  have hJoined := pair_total_of_total J hTotal
    (total_of_surjective (E := pathMemory) Function.surjective_id)
  have hFixed (v : Y.E) : Tendsto (fun p => D p v) F (𝓝 0) := by
    apply contractionsOnTotal hJoined D 0 hNorm (fun v => by simpa only [zero_apply, norm_zero] using norm_nonneg v) _ v
    rintro ⟨a, b⟩
    have he : Tendsto (fun p => U p (e a) - phase p • e a) F (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      change ∀ᶠ p in atTop ×ˢ 𝓟 allowed, dist (U p (e a) - phase p • e a) 0 < ε
      apply eventually_prod_principal_iff.mpr
      filter_upwards [hCore a.1 a.2 ε hε] with j hj p hp
      rw [dist_zero_right]
      exact hj p.1 p.2 hp
    have hb := ((pairWith J b).continuous.tendsto 0).comp he
    have hHalf := hb.const_smul (1 / 2 : ℂ)
    simp only [Function.comp_def, map_zero, smul_zero, zero_apply] at hHalf ⊢
    refine hHalf.congr fun p => ?_
    rw [hApply, pathResetFieldUnitary, QG.Scalar.Integration.splitUnitary_pair]
    change (1 / 2 : ℂ) • pairWith J b (U p (e a) - phase p • e a) =
      (1 / 2 : ℂ) • (pairWith J b (U p (e a)) - phase p • pairWith J b (e a))
    rw [map_sub, map_smul]
  intro ε hε
  have hSmall := Metric.tendsto_nhds.mp (hFixed y) (ε / 4) (by positivity)
  have hUniform : ∀ᶠ j in atTop, ∀ (i : Path) (τ : ℝ), |τ| ≤ T →
      ‖D (j, i, τ) y‖ < ε / 4 := by
    change ∀ᶠ p in atTop ×ˢ 𝓟 allowed, dist (D p y) 0 < ε / 4 at hSmall
    rw [eventually_prod_principal_iff] at hSmall
    filter_upwards [hSmall] with j hj i τ hτ
    simpa only [dist_zero_right] using hj (i, τ) hτ
  filter_upwards [hUniform, Metric.tendsto_nhds.mp hz (ε / 4) (by positivity)] with j hj hzj
  intro i τ hτ
  let p : P := (j, i, τ)
  let V := pathResetFieldUnitary J (pathResetLoadChart S w l r (L j) i)
  have hDiff : ‖D p (z j)‖ < ε / 2 := by
    calc
      _ = ‖D p (z j - y) + D p y‖ := by rw [← map_add, sub_add_cancel]
      _ ≤ ‖D p (z j - y)‖ + ‖D p y‖ := norm_add_le _ _
      _ ≤ ‖z j - y‖ + ‖D p y‖ := add_le_add (hNorm p _) le_rfl
      _ < _ := by
        rw [dist_eq_norm] at hzj
        linarith [hj i τ hτ]
  have hCancel :
      (U p).trans (pathResetLoadChart S w l r (L j) i) =
        (pathResetLoadChart S w l r (L j) i).trans (x.wait (τ / L j)) := by
    ext a
    change pathResetLoadChart S w l r (L j) i
      ((pathResetLoadChart S w l r (L j) i).symm
        (x.wait (τ / L j) (pathResetLoadChart S w l r (L j) i a))) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  have hPhysical :
      V (pathResetFieldUnitary J (U p) (z j)) =
        pathResetFieldUnitary J (x.wait (τ / L j)) (V (z j)) := by
    change pathResetFieldUnitary J (pathResetLoadChart S w l r (L j) i) _ = _
    rw [← LinearIsometryEquiv.trans_apply, ← resetFieldUnitary_trans, hCancel,
      resetFieldUnitary_trans, LinearIsometryEquiv.trans_apply]
  rw [hApply, norm_smul] at hDiff
  have hHalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [hHalf] at hDiff
  change ‖pathResetFieldUnitary J (x.wait (τ / L j)) (V (z j)) -
    phase p • V (z j)‖ < ε
  rw [← hPhysical, ← map_smul, ← map_sub, LinearIsometryEquiv.norm_map]
  linarith

end QG.Scalar.Laboratory
