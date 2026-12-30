import QG.Scalar.Fields.Newton.Profiles.NewtonColourFamily
import QG.Scalar.Fields.Newton.Profiles.NewtonColourSpectatorEnergy
import QG.Scalar.Laboratory.Newton.Localizers.NewtonRaySpectators

/-! Spectral tests for the common hidden rows with a total input count cut. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Scattering
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The common hidden rows preserve visible energy and every frequency ceiling
above the hidden cut, including the total input count projection in each row. -/
theorem newton_ray_spectral_rows (c : Constants) :
    ∀ᶠ visible : ℕ in atTop, ∀ {N : ℕ} {C : WickVertexCubeFamily N} {R : WickShellRamp}
      {ρ : ℝ → ℝ} {w : SplittingWindows N c} {U}, NewtonColourWindows C R ρ w U →
      ∀ (b : Bool) {K : ℕ → ℕ → Op completedHilbert},
      (∀ j, NewtonColourAt w U (fun _ => 1) (newtonHiddenKeep w.d b j) (fun n => K n j)) →
      NewtonRaySpectators c visible K := by
  have hGrow : Tendsto (fun j : ℕ => r j ^ 12) atTop atTop := by
    simpa only [r, ← pow_mul, Nat.mul_comm] using
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < (2 : ℝ) ^ 12)
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp (hGrow.eventually_gt_atTop (6 * c.length))
  filter_upwards [eventually_ge_atTop j₀] with visible hVisible
  intro N C R ρ w U hU b K row j hj n
  let cut := (r j ^ 4)⁻¹
  let s (i : ℕ) := (2 : ℝ)^(w.d+i)
  let ℓ (i : ℕ) := wickVertexDyadicStageLength (w.J i)
  have hLength : 0 ≤ c.length := Real.sqrt_nonneg _
  have hs (i : ℕ) : 0 < s i := by dsimp only [s]; positivity
  have hℓ (i : ℕ) : 1 ≤ ℓ i :=
    (wickVertexDyadic_stagePrice (one_le_pow₀ (by norm_num))
      (w.stage i).1 (w.stage i).2).1
  have hAnn (i : ℕ) (hi : newtonHiddenKeep w.d b j i) (k : Space3)
      (hk : ‖k‖ ∈ Icc (1 / (24 * s i * ℓ i)) (6 / s i)) : frequency c k < cut := by
    have hr : 0 < r j := by unfold r; positivity
    have hScale : 6 * c.length * r j ^ 4 < s i := calc
      _ < r j ^ 12 * r j ^ 4 := mul_lt_mul_of_pos_right (hj₀ j (hVisible.trans hj)) (pow_pos hr 4)
      _ = r j ^ 16 := by rw [← pow_add]
      _ < s i := hi.2
    have hUpper : c.length * (6 / s i) < cut := by
      dsimp only [cut]
      rw [← mul_div_assoc, inv_eq_one_div, div_lt_div_iff₀ (hs i) (pow_pos hr 4), one_mul,
        mul_comm c.length 6]
      exact hScale
    exact (mul_le_mul_of_nonneg_left hk.2 hLength).trans_lt hUpper
  have hCommute (E : ShellObservable ℝ) {A : Set ℝ} (hA : MeasurableSet A)
      (hShell : ∀ i, newtonHiddenKeep w.d b j i → ∀ D ≥ (0 : ℝ),
        Commute (w.datedShell completedSectors (U D) i) ((E.spectral completedSectors).P A)) :
      Commute (K n j) ((E.spectral completedSectors).P A) := by
    let P := (E.spectral completedSectors).P A
    let Q : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
    have hQ : Commute Q P :=
      shell_commute completedSectors ShellObservable.number E measurableSet_Iic hA
    let En : Spectrum completedHilbert := (base c).F.energy
    let T (D : ℝ) := En.P (Iic D) * K n j * En.P (Iic D)
    have hT (D : ℝ) (hD : 0 ≤ D) : Commute (T D) P := by
      let f (i : ℕ) := if newtonHiddenKeep w.d b j i then
        (1 : Op completedHilbert) * w.datedShell completedSectors (U D) i * 1 * Q else 0
      have hSum : HasSum f (T D) := (row j).window D hD n
      have hTerm (i : ℕ) : Commute (f i) P := by
        by_cases hi : newtonHiddenKeep w.d b j i
        · simpa only [f, ite_eq_left hi, one_mul, mul_one] using (hShell i hi D hD).mul_left hQ
        · change f i * P = P * f i
          simp only [f, ite_eq_right hi, zero_mul, mul_zero]
      change T D * P = P * T D
      exact ((hSum.mul_right P).congr_fun (fun i => (hTerm i).eq.symm)).unique (hSum.mul_left P)
    change K n j * P = P * K n j
    apply ContinuousLinearMap.ext
    intro v
    change K n j (P v) = P (K n j v)
    apply tendsto_nhds_unique ((row j).strong n (P v))
    exact ((P.continuous.tendsto _).comp ((row j).strong n v)).congr fun i =>
      (DFunLike.congr_fun (hT i (Nat.cast_nonneg i)).eq v).symm
  constructor
  · intro A hA
    apply hCommute (rareReturn_outerVisibleObservable c cut) hA
    intro i hi D hD
    exact newton_colour_spectator_energy C c R ρ (hs i) (hℓ i) (w.I i) (w.meets i)
      completedSectors (w.cap i) (w.F i) D (w.C₁/s i) (w.C₂/(s i)^2) (U D i)
      (hU D hD i) cut (hAnn i hi) hA
  · intro a ha v hv
    let weight (k : Space3) := if a < frequency c k then (1:ℝ) else 0
    have hWeight : Measurable weight := measurable_const.ite
      (measurableSet_lt measurable_const (measurable_const.mul continuous_norm.measurable)) measurable_const
    let E := sharpAdditiveObservable weight hWeight
    let P := (E.spectral completedSectors).P (Iio (1:ℝ))
    have hCount : Commute (K n j) P := by
      apply hCommute E measurableSet_Iio
      intro i hi D hD
      exact QG.Scalar.Dynamics.Radiation.colour_projectedShell_additive_event C c R ρ (hs i) (hℓ i)
        (w.I i) (w.meets i) completedSectors (w.cap i) (w.F i) D (w.C₁/s i) (w.C₂/(s i)^2)
        (U D i) (hU D hD i) hWeight
        (fun k hk => ite_eq_right (not_lt_of_ge ((hAnn i hi k hk).le.trans ha)))
        (fun k l h => congrArg (fun z : ℝ => if a < c.length*z then 1 else 0) h) measurableSet_Iio
    have hZero (m : ℕ) (u : Shell m) : E.value m u ∈ Iio (1:ℝ) ↔
        ∀ k, frequency c (u k) ≤ a := by
      constructor
      · intro h k
        apply le_of_not_gt
        intro hk
        have hSum := Finset.single_le_sum (f := fun l : Fin m => weight (u l))
          (fun l _ => by dsimp only [weight]; split <;> norm_num) (Finset.mem_univ k)
        change (if a < frequency c (u k) then (1:ℝ) else 0) ≤ E.value m u at hSum
        rw [ite_eq_left hk] at hSum
        exact (show E.value m u < 1 from h).not_ge hSum
      · intro h
        have hSum : E.value m u = 0 := by
          change (∑ k : Fin m, if a < frequency c (u k) then (1:ℝ) else 0) = 0
          exact Finset.sum_eq_zero fun k _ => ite_eq_right (not_lt_of_ge (h k))
        exact hSum.trans_lt zero_lt_one
    have hFix : P v = v := by
      apply completedSectors.ext
      intro m
      filter_upwards [E.spectral_event completedSectors (Iio (1:ℝ)) measurableSet_Iio m v, hv m]
        with u hWave hSupport
      refine hWave.trans ?_
      by_cases h : completedSectors.wave m v u = 0
      · rw [h, ite_self]
      · exact ite_eq_left ((hZero m u).2 (hSupport h))
    have hOut : P (K n j v) = K n j v :=
      (DFunLike.congr_fun hCount.eq v).symm.trans (congrArg (K n j) hFix)
    intro m
    filter_upwards [E.spectral_event completedSectors (Iio (1:ℝ)) measurableSet_Iio m (K n j v)]
      with u hWave hne
    apply (hZero m u).1
    by_contra h
    rw [show (E.spectral completedSectors).P (Iio (1:ℝ)) (K n j v) = K n j v from hOut,
      ite_eq_right h] at hWave
    exact hne hWave

end QG.Scalar.Laboratory
