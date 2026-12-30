import QG.Scalar.BlackHoles.Records.Histories.Mesh
import QG.Scalar.Measurements.NullFaces.Flux.SeedLowEnergyRead
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedPhysicalPolarRead

/-! Uniform closed-radius regularity for the literal low affine reads. -/

noncomputable section

open Filter Set QG.ScalarModel QG.Scalar.Laboratory QG.Scalar.Records
open QG.ScalarModel.Null (Completion Seed Param Duo ModeIndex Harmonics)
open QG.Canonical.Null (Strict rawEven φu φr c₁)
open scoped BigOperators ContDiff Topology

namespace QG.Scalar.Fields

open private seedPhysicalAffineRead_eval from QG.Scalar.Measurements.NullFaces.MasterFields.SeedPhysicalPolarRead

set_option autoImplicit false

/-- The non-odd monopole and dipole reads have smooth representatives on the closed
radius interval, with a common degree-weighted bound through order six. -/
theorem flight_low_modes {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {τ b B : ℝ} {χ : Test} {θ : Param}
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    Strict D B true → ∀ (H : Harmonics) (h v : Source) (Y : ModeIndex → ℝ → Duo),
      (∀ j, j.type ≠ .odd → ∀ r ∈ Icc 0 D.rim, ∀ m : ℕ, ContDiffAt ℝ m (Y j) r) →
      (∀ j, j.type ≠ .odd → j.degree < 2 → ∀ r ∈ Ioc 0 D.rim, Y j =ᶠ[𝓝 r] rawEven D H v j) →
      ∃ C ≥ (0:ℝ), ∀ j, j.type ≠ .odd → j.degree < 2 → ∃ f : ℝ → ℝ,
        EqOn f (fun r => seedPhysicalAffineRead D H h v Y j (D.affine r)) (Ioc 0 D.rim) ∧
        ∀ r ∈ Icc 0 D.rim, ContDiffAt ℝ 6 f r ∧
          ∀ m : ℕ, m ≤ 6 → |iteratedDeriv m f r| ≤ C / ((j.degree:ℝ)+1)^9 := by
  classical
  intro D hStrict H h v Y hY hAgree
  obtain ⟨U, hUs, hUne, hUW⟩ := P.lowEnergy_pivots hχ hz hStrict
  obtain ⟨_, _, hMon⟩ := seedLowEnergy_factoredRead P.rim_pos 1
    (fun r hr m => (hUs r hr m).1) (fun r hr => (hUne r hr).1)
  obtain ⟨A₁, hA₁, hInner⟩ := seedLowEnergy_factoredRead P.rim_pos 2
    (fun r hr m => (hUs r hr m).2.1) (fun r hr => (hUne r hr).2.1)
  obtain ⟨_, _, hOuter⟩ := seedLowEnergy_factoredRead P.rim_pos 3
    (fun r hr m => (hUs r hr m).2.2) (fun r hr => (hUne r hr).2.2)
  have hRep (j : ModeIndex) (hj : j.type ≠ .odd) (hdeg : j.degree < 2) :
      ∃ f : ℝ → ℝ,
        EqOn f (fun r => seedPhysicalAffineRead D H h v Y j (D.affine r)) (Ioc 0 D.rim) ∧
        ∀ r ∈ Icc 0 D.rim, ∀ m : ℕ, ContDiffAt ℝ m f r := by
    let Z (r : ℝ) := Y j r 1 / Real.sqrt c.hbar
    let y (r : ℝ) := rawEven D H v j r 1 / Real.sqrt c.hbar
    have hEq : EqOn y Z (Ioc 0 D.rim) := fun r hr =>
      congrArg (fun u : Duo => u 1 / Real.sqrt c.hbar)
        (hAgree j hj hdeg r hr).eq_of_nhds.symm
    have hZ (r : ℝ) (hr : r ∈ Icc 0 D.rim) (m : ℕ) : ContDiffAt ℝ m Z r :=
      ((contDiffAt_pi.mp (hY j hj r hr m)) 1).div_const _
    have hZderiv : ContinuousOn (deriv Z) (Icc 0 D.rim) := by
      intro r hr
      have hF := (hZ r hr 1).fderiv_right (m := 0) (by norm_num)
      exact (hF.clm_apply contDiffAt_const).continuousAt.continuousWithinAt
    obtain ⟨L, hL, hZd⟩ := seedEvenEnergy_compact_bound isCompact_Icc hZderiv
    have hL₀ := zero_le_one.trans hL
    have hHigh : ¬ 2 ≤ j.degree := Nat.not_le_of_lt hdeg
    by_cases hm : j.degree = 0
    · have hWeight : EqOn (fun r => r * φu D r) (fun r => r^1 * φu D r)
          (Ioc 0 D.rim) := fun r _ => by simp
      obtain ⟨f, _, hfEq, hf, _⟩ := hMon hL₀ hWeight hEq hZ hZd
      refine ⟨f, ?_, hf⟩
      intro r hr
      change f r = seedPhysicalAffineRead D H h v Y j (D.affine r)
      rw [seedPhysicalAffineRead_eval D H h v Y j hr, ite_eq_right hj,
        ite_eq_right hHigh, ite_eq_left hm]
      exact (hfEq hr).symm
    · have hWeight : EqOn (c₁ D) (fun r => r^2 * φr D r) (Ioc 0 D.rim) := fun _ _ => rfl
      obtain ⟨g, _, hgEq, hg, hgd⟩ := hInner hL₀ hWeight hEq hZ hZd
      obtain ⟨f, _, hfEq, hf, _⟩ := hOuter
        (mul_nonneg (zero_le_one.trans hA₁) hL₀) hUW hgEq hg hgd
      refine ⟨f, ?_, hf⟩
      intro r hr
      change f r = seedPhysicalAffineRead D H h v Y j (D.affine r)
      rw [seedPhysicalAffineRead_eval D H h v Y j hr, ite_eq_right hj,
        ite_eq_right hHigh, ite_eq_right hm]
      exact (hfEq hr).symm
  -- Compactness bounds each derivative on the closed radius interval.
  -- Sum the degree-weighted bounds over the finite set of eligible modes and orders.
  let modes := (degreeLines 1).filter fun j => j.type ≠ .odd
  have hModes (j : ↥modes) := Finset.mem_filter.mp j.property
  choose f hfEq hf using fun j : ↥modes =>
    hRep j.val (hModes j).2 (Nat.lt_succ_of_le ((mem_degreeLines 1 j.val).mp (hModes j).1))
  have hBounds (q : ↥modes × Fin 7) :
      ∃ L : ℝ, 1 ≤ L ∧ ∀ r ∈ Icc 0 D.rim, |iteratedDeriv (q.2 : ℕ) (f q.1) r| ≤ L := by
    have hCont : ContinuousOn (iteratedFDeriv ℝ (q.2 : ℕ) (f q.1)) (Icc 0 D.rim) :=
      fun r hr => ((hf q.1 r hr q.2).continuousAt_iteratedFDeriv le_rfl).continuousWithinAt
    obtain ⟨L, hL, hBound⟩ := seedEvenEnergy_compact_bound isCompact_Icc hCont
    refine ⟨L, hL, fun r hr => ?_⟩
    rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hBound r hr
  choose L hL hBound using hBounds
  let W (j : ModeIndex) : ℝ := ((j.degree : ℝ) + 1)^9
  have hW (j : ModeIndex) : 0 < W j := by dsimp [W]; positivity
  let C := ∑ q : ↥modes × Fin 7, L q * W q.1.val
  have hTerm (q : ↥modes × Fin 7) : 0 ≤ L q * W q.1.val :=
    mul_nonneg (zero_le_one.trans (hL q)) (hW _).le
  refine ⟨C, Finset.sum_nonneg (fun q _ => hTerm q), ?_⟩
  intro j hj hdeg
  let i : ↥modes := ⟨j, Finset.mem_filter.mpr
    ⟨(mem_degreeLines 1 j).mpr (Nat.le_of_lt_succ hdeg), hj⟩⟩
  refine ⟨f i, hfEq i, fun r hr => ⟨hf i r hr 6, fun m hm => ?_⟩⟩
  let q : ↥modes × Fin 7 := (i, ⟨m, Nat.lt_succ_of_le hm⟩)
  have hq : L q * W j ≤ C :=
    Finset.single_le_sum (fun k _ => hTerm k) (Finset.mem_univ q)
  exact (le_div_iff₀ (hW j)).mpr
    ((mul_le_mul_of_nonneg_right (hBound q r hr) (hW j).le).trans hq)

end QG.Scalar.Fields
