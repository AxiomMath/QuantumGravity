import QG.Scalar.Fields.Newton.Profiles.NewtonGlobalEnergy
import QG.Scalar.Fields.Newton.Profiles.NewtonGlobalExclusion
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadShellPlane
import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadUncut

/-! Grid support through the masked dated shell and under restriction
to the visible legs. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Canonical.RadialDelay
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open private intervalTest intervalTest_measurable intervalTest_fixed
  from QG.Scalar.Fields.Newton.Profiles.NewtonGlobalExclusion
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private radialDyad_one_le from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

/-- Each interval charge can increase by the contribution of at most
two legs above the raw lower radius. -/
theorem broad_grid_dated
    {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W}
    (Y : NewtonRows Z visible Ec δ a) (hδ : 0 < δ) (ha : 0 < a) :
    ∀ᶠ j : ℕ in atTop, ∀ {l t : ℝ}, 0 < l →
      ∀ (I : Finset (Set ℝ)), (∀ V ∈ I, MeasurableSet V) →
        ∀ n (v : completedHilbert.E), finiteCount (base c) n v →
          (∀ m, ∀ᵐ k ∂volume, completedSectors.wave m v k ≠ 0 →
            ∀ V ∈ I, (∑ i, V.indicator id (legEnergy c (l • k i))) ≤ t) →
          ∀ i, r j^(2/3 : ℝ) ≤ r (Z.window.d+i) → ∀ {D : ℝ}, 0 ≤ D →
            let S := Z.window.datedShell completedSectors (Y.U D) i
            ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m (S (Y.mask j i v)) k ≠ 0 →
              ∀ V ∈ I, (∑ a, V.indicator id (legEnergy c (l • k a))) ≤
                t + 2*(6*c.hbar*l/c.mass) := by
  filter_upwards [broad_mask_uncut Y hδ ha] with j hUncut
  intro l t hl I hI n v hv hGrid i hi D hD S
  let u := Y.mask j i v
  let M := 6*c.hbar*l/c.mass
  have hMass := mass_pos c
  have hQuantum := c.quantum
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hEq : S u = broadReference cube Z.window hD i u :=
    DFunLike.congr_fun (hUncut i hi hD) v
  have hCount : finiteCount (base c) n u := (Y.masks j i).count hv
  have hGridIn (m : ℕ) : ∀ᵐ k ∂volume, completedSectors.wave m u k ≠ 0 →
      ∀ V ∈ I, (∑ i, intervalTest c l V (k i)) ≤ t := by
    filter_upwards [Y.profiles j i m v, hGrid m] with k hk hvk hne
    apply hvk
    intro hz
    exact hne (hk.trans (by rw [hz, smul_zero]))
  let Test (V : ↥I) := sharpAdditiveObservable (intervalTest c l V.val)
    (intervalTest_measurable c l (hI V.val V.property))
  have hLeg (k : Space3) : legEnergy c (l • k) = c.hbar * (l * ‖k‖) / c.mass := by
    rw [legEnergy, norm_smul, Real.norm_of_nonneg hl.le]
  have hTest (V : ↥I) :
      ((Test V).spectral completedSectors).P (Iic (t+2*M)) (S u) = S u := by
    have hIn : ((Test V).spectral completedSectors).P (Iic t) u = u := by
      apply (intervalTest_fixed _ _ _).mpr
      intro m
      exact (hGridIn m).mono fun _ hk hne => hk hne V.val V.property
    rw [hEq]
    refine broad_shell_plane cube Z.window hD i (Test V) (intervalTest c l V.val)
      (fun _ _ => rfl) ?_ ?_ M ?_ t n u hCount hIn
    · intro k k' hkk'
      simp only [intervalTest, hLeg, hkk']
    · intro k
      by_cases hk : legEnergy c (l • k) ∈ V.val
      · rw [intervalTest, indicator_of_mem hk, id_eq, hLeg]
        positivity
      · rw [intervalTest, indicator_of_notMem hk]
    · intro k hk
      have hk' : ‖k‖ ≤ 6 := hk.trans (div_le_self (by norm_num) (radialDyad_one_le _))
      by_cases hMem : legEnergy c (l • k) ∈ V.val
      · rw [intervalTest, indicator_of_mem hMem, id_eq, hLeg]
        calc
          _ ≤ c.hbar * (l * 6) / c.mass := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk' hl.le) hQuantum.le) hMass.le
          _ = M := by dsimp only [M]; ring
      · rw [intervalTest, indicator_of_notMem hMem]
        exact hM
  intro m
  have hAll := ae_all_iff.mpr fun V : ↥I => (intervalTest_fixed _ _ _).mp (hTest V) m
  filter_upwards [hAll] with k hk hne V hV
  exact hk ⟨V, hV⟩ hne

/-- Restricting each interval charge to visible legs can only decrease it. -/
theorem broad_grid_exterior (c : Constants) {l u : ℝ} (_hl : 0 < l)
    (I : Finset (Set ℝ)) {m : ℕ} (k : Shell m)
    (hGrid : ∀ V ∈ I, (∑ i, V.indicator id (legEnergy c (l • k i))) ≤ u) :
    ∀ V ∈ I, (∑ i, if (l^2)⁻¹ ≤ c.hbar*‖k i‖ then
      V.indicator id (legEnergy c (l • k i)) else 0) ≤ u := by
  intro V hV
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hGrid V hV)
  by_cases h : (l^2)⁻¹ ≤ c.hbar*‖k i‖
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    by_cases hMem : legEnergy c (l • k i) ∈ V
    · rw [indicator_of_mem hMem, id_eq]
      exact Canonical.CellRegion.legEnergy_nonneg c _
    · rw [indicator_of_notMem hMem]

end QG.Scalar.Dynamics.Radiation
