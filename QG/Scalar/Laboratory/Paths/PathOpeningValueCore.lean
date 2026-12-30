import QG.Scalar.Laboratory.Paths.PathKickCore
import QG.Scalar.Laboratory.Paths.PathOpeningDiagonal

/-! The controlled opening value supplies the comoving wait on the coherent core. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Boson Recognition
open private phase_graph_bound phase_wait from QG.Scalar.Laboratory.Paths.PathResidual
open private cis_dist_le from QG.Scalar.Fields.Reconstruction.ReadingTransfer

variable {c : Constants} {x : Realized c}

/-- Each path has one fitted energy converging to the target energy. Its
centred generator is bounded on every controlled annular family. -/
def PathControlledValue (w : Field x) (S : Sectors x.H) (l : Layout) (r : ℝ) : Prop :=
  ∀ i : Path, ∃ E : ℝ → ℝ, Tendsto E atTop (𝓝 (energy x l r i)) ∧
    ∀ v : ℝ → x.H.E, (∀ L, v L ∈ S.annularSpan c.hbar) →
      (∀ j : ℕ, ∀ᶠ L : ℝ in atTop, (S.jointEnergy c.hbar 1).graphBound j (v L) 1) →
      ∀ᶠ L : ℝ in atTop, let u := pathResetLoadChart S w l r L i (v L)
        ∃ z, Graph x.D.energy.operator u z ∧ ‖z - (L * E L) • u‖ ≤ Real.sqrt (Real.sqrt L)

/-- A fixed finite-order graph bound from the controlled value suffices
for each coherent vector, uniformly in the signed wait and over the four paths. -/
theorem pathReset_comovingWait_core_of_value {w : Field x} {S : Sectors x.H}
    {l : Layout} {r : ℝ} (value : PathControlledValue w S l r)
    (T : ℝ) (sizes : ℕ → ℝ) (hgrow : Tendsto sizes atTop atTop) :
    ∀ a : Label, BoundedLabel c.hbar a → ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ (i : Path) (σ : ℝ), |σ| ≤ T →
        ‖pathResetComovingWait S w l r (sizes n) i σ (S.expVec (amplitude c.hbar a)) -
          forward c.hbar σ (energy x l r i) • S.expVec (amplitude c.hbar a)‖ < ε := by
  intro a ha ε hε
  let v := S.expVec (amplitude c.hbar a)
  let M := max 0 T / c.hbar
  have hv : v ∈ S.annularSpan c.hbar := Submodule.subset_span ⟨a, ha, rfl⟩
  have hTail : Tendsto (fun L : ℝ => L ^ (-(3 / 4) : ℝ)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)
  refine hgrow.eventually (p := fun L => ∀ (i : Path) (σ : ℝ), |σ| ≤ T →
    ‖pathResetComovingWait S w l r L i σ v - forward c.hbar σ (energy x l r i) • v‖ < ε) ?_
  apply Filter.eventually_all.mpr
  intro i
  let U (L : ℝ) := pathResetLoadChart S w l r L i
  obtain ⟨E, hE, hControlled⟩ := value i
  obtain ⟨m, hGraph⟩ := pathOpening_annular_of_controlled S c.quantum x.D.energy U
    (fun L => L * E L) hControlled
  let A := (S.jointEnergy c.hbar 1).power m
  have hDomain : v ∈ A.domain :=
    (S.joint_power_core c.quantum zero_le_one (Nat.cast_nonneg m)).1 hv
  let y := A ⟨v, hDomain⟩
  have hy : Graph A v y := ⟨hDomain, rfl⟩
  let loss (L : ℝ) := M * (L ^ (-(3 / 4) : ℝ) * ‖y‖ + |E L - energy x l r i| * ‖v‖)
  have hLoss : Tendsto loss atTop (𝓝 0) := by
    have hDiff := (hE.sub_const (energy x l r i)).abs
    simpa only [loss, sub_self, abs_zero, zero_mul, add_zero, mul_zero] using
      (((hTail.mul_const ‖y‖).add (hDiff.mul_const ‖v‖)).const_mul M)
  filter_upwards [hGraph, hLoss.eventually_lt_const hε, eventually_gt_atTop (0 : ℝ)]
    with L hLGraph hBudget hL
  intro σ hσ
  obtain ⟨z, hz, hzNorm⟩ := hLGraph v hv y hy
  let t := -(σ / L) / c.hbar
  have ht : t * (L * E L) = (-σ / c.hbar) * E L := by
    dsimp only [t]
    field_simp [hL.ne']
  have htAbs : |t| = (|σ| / c.hbar) / L := by
    dsimp only [t]
    rw [abs_div, abs_neg, abs_div, abs_of_pos hL, abs_of_pos c.quantum]
    ring
  have hRatio : Real.sqrt (Real.sqrt L) / L = L ^ (-(3 / 4) : ℝ) := by
    calc
      _ = L ^ ((1 / 2 : ℝ) * (1 / 2 : ℝ)) / L ^ (1 : ℝ) := by
        rw [Real.rpow_one, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow L, ← Real.rpow_mul hL.le]
      _ = _ := by rw [← Real.rpow_sub hL]; norm_num
  have hPhase := phase_graph_bound x.D.energy hz t (L * E L)
  rw [ht, ← phase_wait] at hPhase
  have hWait : ‖x.wait (σ / L) (U L v) - forward c.hbar σ (E L) • U L v‖ ≤
      (|σ| / c.hbar) * (L ^ (-(3 / 4) : ℝ) * ‖y‖) := by
    rw [Realized.wait, x.D.wait, forwardWave]
    calc
      _ ≤ |t| * ‖z - (L * E L) • U L v‖ := hPhase
      _ ≤ |t| * (Real.sqrt (Real.sqrt L) * ‖y‖) :=
        mul_le_mul_of_nonneg_left hzNorm (abs_nonneg _)
      _ = _ := by rw [htAbs, ← hRatio]; ring
  have hConjugation :
      ‖pathResetComovingWait S w l r L i σ v - forward c.hbar σ (E L) • v‖ =
        ‖x.wait (σ / L) (U L v) - forward c.hbar σ (E L) • U L v‖ := by
    change ‖(U L).symm (x.wait (σ / L) (U L v)) - forward c.hbar σ (E L) • v‖ = _
    rw [← (U L).norm_map, map_sub, map_smul, (U L).apply_symm_apply]
  have hScalar : ‖forward c.hbar σ (E L) • v - forward c.hbar σ (energy x l r i) • v‖ ≤
      (|σ| / c.hbar) * (|E L - energy x l r i| * ‖v‖) := by
    rw [← sub_smul, norm_smul, phase_wait, phase_wait]
    calc
      _ ≤ ‖(-σ / c.hbar) * E L - (-σ / c.hbar) * energy x l r i‖ * ‖v‖ :=
        mul_le_mul_of_nonneg_right (cis_dist_le _ _) (norm_nonneg _)
      _ = _ := by
        rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_div, abs_neg, abs_of_pos c.quantum,
          mul_assoc]
  have hWindow : |σ| / c.hbar ≤ M :=
    div_le_div_of_nonneg_right (hσ.trans (le_max_right _ _)) c.quantum.le
  change ‖pathResetComovingWait S w l r L i σ v - forward c.hbar σ (energy x l r i) • v‖ < ε
  calc
    _ ≤ ‖pathResetComovingWait S w l r L i σ v - forward c.hbar σ (E L) • v‖ +
        ‖forward c.hbar σ (E L) • v - forward c.hbar σ (energy x l r i) • v‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (|σ| / c.hbar) * (L ^ (-(3 / 4) : ℝ) * ‖y‖ + |E L - energy x l r i| * ‖v‖) := by
      rw [hConjugation, mul_add]
      exact add_le_add hWait hScalar
    _ ≤ loss L := mul_le_mul_of_nonneg_right hWindow (by positivity)
    _ < ε := hBudget

end QG.Scalar.Laboratory
