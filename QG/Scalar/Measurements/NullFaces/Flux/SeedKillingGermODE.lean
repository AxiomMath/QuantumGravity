import QG.Scalar.Measurements.NullFaces.Flux.SeedKillingJet
import Mathlib.Analysis.ODE.Gronwall

/-! Zero initial data for the lowered Killing jet propagate on a vertical segment. -/

noncomputable section

open Filter Set QG.ScalarModel
open QG.Scalar.Geometry.ADM (d4_smooth_at)
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private seedKillingConnectionAction seedKilling_connectionAction_d4 seedKilling_lower_second
  from QG.Scalar.Measurements.NullFaces.Flux.SeedKillingJet

set_option autoImplicit false
set_option maxHeartbeats 1600000

private abbrev KillingFirstJet := (Index → ℝ) × (Index → Index → ℝ)

private def seedKillingFirstJet (Y : Index → Function4) (p : Four) : KillingFirstJet :=
  ((fun i => Y i p),(fun i j => d4 (Y i) j p))

private def seedKillingVerticalJet (Y : Index → Function4) (p : Four) : KillingFirstJet :=
  ((fun i => d4 (Y i) 0 p),(fun i j => d4 (d4 (Y i) j) 0 p))

private theorem seedKilling_vertical_derivative {F : Function4} {t s : ℝ} {z : Space3}
    (hF : DifferentiableAt ℝ F (s*t,z)) :
    HasDerivAt (fun r : ℝ => F (r*t,z)) (t * d4 F 0 (s*t,z)) s := by
  have hLine : HasDerivAt (fun r : ℝ => (r*t,z)) (t • unit4 0) s := by
    simpa only [unit4, Fin.cases_zero, Prod.smul_mk, smul_eq_mul, mul_one, smul_zero, one_mul, id_eq] using
      (((hasDerivAt_id s).mul_const t).prodMk (hasDerivAt_const s z))
  simpa only [Function.comp_def, map_smul, smul_eq_mul, d4] using
    hF.hasFDerivAt.comp_hasDerivAt s hLine

private theorem seedKilling_jet_component_norm (J : KillingFirstJet) :
    (∀ i, ‖J.1 i‖ ≤ ‖J‖) ∧ (∀ i j, ‖J.2 i j‖ ≤ ‖J‖) :=
  ⟨fun i => (norm_le_pi_norm J.1 i).trans (norm_fst_le J),
    fun i j => (norm_le_pi_norm (J.2 i) j).trans ((norm_le_pi_norm J.2 i).trans (norm_snd_le J))⟩

private theorem seedKilling_verticalJet_bound {g : Metric4} {Y : Index → Function4}
    {p : Four} {B : ℝ} (hB : 1 ≤ B)
    (hΓ : ∀ a i j, ContDiffAt ℝ 1 (fun q => connection g q a i j) p)
    (hY : ∀ i, ContDiffAt ℝ 2 (Y i) p)
    (hEq : ∀ i j, ∀ᶠ q in 𝓝 p,
      d4 (Y i) j q + d4 (Y j) i q = 2 * seedKillingConnectionAction g Y i j q)
    (hBounds : ∀ a i j, |connection g p a i j| ≤ B ∧
      ∀ k, |d4 (fun q => connection g q a i j) k p| ≤ B) :
    ‖seedKillingVerticalJet Y p‖ ≤ (24*B) * ‖seedKillingFirstJet Y p‖ := by
  let J := seedKillingFirstJet Y p
  have hJ : 0 ≤ ‖J‖ := norm_nonneg _
  obtain ⟨hValue,hFirst⟩ := seedKilling_jet_component_norm J
  have hJ₁ (i : Index) : |Y i p| ≤ ‖J‖ := by rw [← Real.norm_eq_abs]; exact hValue i
  have hJ₂ (i j : Index) : |d4 (Y i) j p| ≤ ‖J‖ := by rw [← Real.norm_eq_abs]; exact hFirst i j
  have hA (i j k : Index) : |d4 (seedKillingConnectionAction g Y i j) k p| ≤ (8*B)*‖J‖ := by
    rw [seedKilling_connectionAction_d4 hΓ hY]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Index, (B*‖J‖ + B*‖J‖) := Finset.sum_le_sum fun a _ => by
        have h₁ : |d4 (fun q => connection g q a i j) k p * Y a p| ≤ B*‖J‖ := by
          rw [abs_mul]
          exact mul_le_mul ((hBounds a i j).2 k) (hJ₁ a) (abs_nonneg _) (by linarith)
        have h₂ : |connection g p a i j * d4 (Y a) k p| ≤ B*‖J‖ := by
          rw [abs_mul]
          exact mul_le_mul (hBounds a i j).1 (hJ₂ a k) (abs_nonneg _) (by linarith)
        exact (abs_add_le _ _).trans (add_le_add h₁ h₂)
      _ = _ := by simp; ring
  have hSec (i j : Index) : |d4 (d4 (Y i) j) 0 p| ≤ (24*B)*‖J‖ := by
    rw [seedKilling_lower_second hΓ hY hEq]
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add (hA i j 0) (hA i 0 j))) (hA j 0 i)).trans_eq ?_)
    ring
  have hZ : 0 ≤ (24*B)*‖J‖ := mul_nonneg (by linarith) hJ
  change ‖((fun i => d4 (Y i) 0 p),(fun i j => d4 (d4 (Y i) j) 0 p))‖ ≤ (24*B)*‖J‖
  rw [Prod.norm_def,max_le_iff]
  refine ⟨(pi_norm_le_iff_of_nonneg hZ).mpr fun i => ?_,
    (pi_norm_le_iff_of_nonneg hZ).mpr fun i => (pi_norm_le_iff_of_nonneg hZ).mpr fun j => ?_⟩
  · rw [Real.norm_eq_abs]
    exact (hJ₂ i 0).trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 24*B by linarith) hJ)
  · simpa only [Real.norm_eq_abs] using hSec i j

private theorem seedKilling_vertical_zero {g : Metric4} {Y : Index → Function4}
    {t : ℝ} {z : Space3} {B : ℝ} (hB : 1 ≤ B)
    (hΓ : ∀ s ∈ Icc (0:ℝ) 1, ∀ a i j,
      ContDiffAt ℝ 1 (fun q => connection g q a i j) (s*t,z))
    (hY : ∀ s ∈ Icc (0:ℝ) 1, ∀ i, ContDiffAt ℝ 2 (Y i) (s*t,z))
    (hEq : ∀ s ∈ Icc (0:ℝ) 1, ∀ i j, ∀ᶠ q in 𝓝 ((s*t,z) : Four),
      d4 (Y i) j q + d4 (Y j) i q = 2 * seedKillingConnectionAction g Y i j q)
    (hBounds : ∀ s ∈ Icc (0:ℝ) 1, ∀ a i j,
      |connection g (s*t,z) a i j| ≤ B ∧
      ∀ k, |d4 (fun q => connection g q a i j) k (s*t,z)| ≤ B)
    (hInit : seedKillingFirstJet Y (0,z) = 0) :
    ∀ i, Y i (t,z) = 0 := by
  let F (s : ℝ) := seedKillingFirstJet Y (s*t,z)
  let F' (s : ℝ) := t • seedKillingVerticalJet Y (s*t,z)
  have hDer (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : HasDerivAt F (F' s) s := by
    have h₁ : HasDerivAt (fun v : ℝ => fun i => Y i (v*t,z))
        (fun i => t * d4 (Y i) 0 (s*t,z)) s :=
      hasDerivAt_pi.mpr fun i =>
        seedKilling_vertical_derivative ((hY s hs i).differentiableAt (by norm_num))
    have h₂ : HasDerivAt (fun v : ℝ => fun i j => d4 (Y i) j (v*t,z))
        (fun i j => t * d4 (d4 (Y i) j) 0 (s*t,z)) s :=
      hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j =>
        seedKilling_vertical_derivative (d4_smooth_at (hY s hs i) j).differentiableAt_one
    exact h₁.prodMk h₂
  have hCont : ContinuousOn F (Icc 0 1) := fun s hs => (hDer s hs).continuousAt.continuousWithinAt
  have h0 : F 0 = 0 := by simpa only [F,zero_mul] using hInit
  have hBound (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1) : ‖F' s‖ ≤ (|t| * (24*B)) * ‖F s‖ := by
    have hs' := Ico_subset_Icc_self hs
    simp only [F',norm_smul,Real.norm_eq_abs]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (seedKilling_verticalJet_bound hB (hΓ s hs') (hY s hs') (hEq s hs') (hBounds s hs'))
      (abs_nonneg t)
  have he := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hCont
    (fun s hs => (hDer s (Ico_subset_Icc_self hs)).hasDerivWithinAt) h0 hBound
    (1:ℝ) ⟨zero_le_one,le_rfl⟩
  intro i
  exact congrFun (congrArg Prod.fst (show seedKillingFirstJet Y (t,z) = 0 by
    simpa only [F,one_mul] using he)) i

end QG.Scalar.Measurements.Stations
