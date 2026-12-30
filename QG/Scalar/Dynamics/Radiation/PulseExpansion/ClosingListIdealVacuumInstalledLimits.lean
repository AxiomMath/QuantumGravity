import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealVacuumOrbit
import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickMovingInstalled
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Vacuum fixation and strong limits of the signed forcing integral. -/

noncomputable section

open Filter MeasureTheory NormedSpace Set
open scoped ContDiff InnerProductSpace Interval Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields QG.Spectral
open private idealVacuumOrbit_continuous
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealVacuumOrbit

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {H : Hilbert} {c : Constants} {N : ℕ}

local instance idealVacuumInstalledRat : NormedAlgebra ℚ (Op H) :=
  NormedAlgebra.restrictScalars ℚ ℂ _

theorem idealVacuumInstalled_prefix_kills (P : WickVertexCubeFamily N)
    (R : WickShellRamp) {ρ : ℝ → ℝ} (w : SplittingWindows N c) (S : Sectors H)
    (U : Fin 2 → ℕ → ℕ → Op H)
    (hRows : ∀ i k n u v, ⟪u, U i k n v⟫_ℂ = wickVertexDyadic_windowForm P c R ρ
      ((2 : ℝ)^(w.d+n)) (wickVertexDyadicStageLength (w.J n)) (w.I n) S (w.cap n)
      (w.F n) ((2*w.C₁+1)*((k : ℝ)+1)) u v) (i : Fin 2) (M k : ℕ) :
    idealColourFinitePrefix w S U i M k S.vac = 0 := by
  let r (n : ℕ) := (2 : ℝ)^(w.d+n)
  let ℓ (n : ℕ) := wickVertexDyadicStageLength (w.J n)
  let D := (2*w.C₁+1)*((k : ℝ)+1)
  have hZero (n : ℕ) : wickVertexDyadic_projectedShell S c.hbar (w.C₁/r n) (w.C₂/(r n)^2)
        (U i k n + (U i k n).adjoint) S.vac = 0 := by
    have hℓ : 1 ≤ ℓ n :=
      (wickVertexDyadic_stagePrice (one_le_pow₀ (by norm_num)) (w.stage n).1 (w.stage n).2).1
    let ann := {k : Space3 | ‖k‖ ∈ Icc (1/(24*r n*ℓ n)) (6/r n)}
    let M := relativeEntry_countBandNumber ann (measurableSet_Icc.preimage continuous_norm.measurable)
    let Q := (M.spectral S).P (Iio 1)
    have hFix : Q S.vac = S.vac := by
      apply S.ext
      intro j
      by_cases hj : j = 0
      · subst j
        filter_upwards [M.spectral_event S (Iio 1) measurableSet_Iio 0 S.vac] with a ha
        change S.wave 0 (Q S.vac) a = _ at ha
        have hN : M.value 0 a ∈ Iio (1 : ℝ) := by
          change (∑ j : Fin 0, if a j ∈ ann then (1 : ℝ) else 0) < 1
          simp
        rwa [ite_eq_left hN] at ha
      · filter_upwards [M.spectral_event S (Iio 1) measurableSet_Iio j S.vac,
          vacuum_positive (S.fock c.hbar) hj] with a ha hv
        change S.wave j (Q S.vac) a = _ at ha
        change S.wave j S.vac a = 0 at hv
        simpa only [hv, ite_self] using ha
    have h := (wickVertexDyadic_projectedShell_annulusVacuum P c R ρ
      (show 0 < r n by dsimp only [r]; positivity) hℓ (w.I n) (w.meets n)
      S (w.cap n) (w.F n) (w.bounded n) (w.cutoff n) D
      (w.C₁/r n) (w.C₂/(r n)^2) (U i k n) (hRows i k n)).1
    have h' := DFunLike.congr_fun h S.vac
    rwa [ContinuousLinearMap.comp_apply, hFix, zero_apply] at h'
  simp only [idealColourFinitePrefix, sum_apply]
  exact Finset.sum_eq_zero fun n _ => hZero n

private theorem idealVacuumInstalled_exp_fixes (S : Sectors H) {A : Op H}
    (hA : A S.vac = 0) (s : ℝ) : exp (((s : ℂ) * Complex.I) • A) S.vac = S.vac := by
  let Q : Op H := InnerProductSpace.rankOne ℂ S.vac S.vac
  let X : Op H := ((s : ℂ)*Complex.I) • A
  have hQ : Q S.vac = S.vac := by
    dsimp only [Q]
    rw [InnerProductSpace.rankOne_apply, S.vac_unit, one_smul]
  have hX : X S.vac = 0 := by simp only [X, smul_apply, hA, smul_zero]
  have hS : SemiconjBy Q 0 X := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [mul_apply_eq_comp, zero_apply, map_zero, Q, InnerProductSpace.rankOne_apply,
      map_smul, hX, smul_zero]
  have hE := DFunLike.congr_fun hS.exp_right.eq S.vac
  simpa only [exp_zero, mul_apply_eq_comp, one_apply_eq_self, hQ] using hE.symm

theorem idealVacuumInstalled_group_fixes (S : Sectors H) (w : SplittingWindows N c)
    (U : Fin 2 → ℕ → ℕ → Op H) (i : Fin 2) (M k : ℕ)
    (hA : idealColourFinitePrefix w S U i M k S.vac = 0) (s : ℝ) :
    idealColourFiniteGroup w S U i M k s S.vac = S.vac := by
  rw [idealColourFiniteGroup_apply]
  exact idealVacuumInstalled_exp_fixes S hA _

theorem idealVacuumInstalled_fixes (S : Sectors H) (w : SplittingWindows N c)
    (U : Fin 2 → ℕ → ℕ → Op H) (W : Fin 2 → ℕ → ℝ → Unitary H H)
    (V : Fin 2 → ℝ → Unitary H H)
    (hKill : ∀ i M k, idealColourFinitePrefix w S U i M k S.vac = 0)
    (hWindow : ∀ i M (s : ℝ) (u : H.E), Tendsto
      (fun k => exp (((s : ℂ) * Complex.I) • idealColourFinitePrefix w S U i M k) u)
      atTop (𝓝 (W i M s u)))
    (hColour : ∀ i (u : H.E), TendstoUniformly
      (fun M s => W i M (-s/c.hbar) u) (fun s => V i s u) atTop)
    (i : Fin 2) (s : ℝ) : V i s S.vac = S.vac := by
  apply tendsto_nhds_unique ((hColour i S.vac).tendsto_at s)
  apply tendsto_const_nhds.congr
  intro M
  apply tendsto_nhds_unique _ (hWindow i M (-s/c.hbar) S.vac)
  exact tendsto_const_nhds.congr fun k => (idealVacuumInstalled_exp_fixes S (hKill i M k) _).symm

theorem idealVacuumInstalled_orbit_limit {U : ℕ → ℝ → Unitary H H} {V : ℝ → Unitary H H}
    (κ : ℝ) (f : H.E) (t : ℝ)
    (hMeas : ∀ n, AEStronglyMeasurable (fun s => U n s f) volume)
    (hLim : ∀ s, Tendsto (fun n => U n s f) atTop (𝓝 (V s f))) :
    Tendsto (fun n => idealVacuumOrbit (U n) κ f t) atTop (𝓝 (idealVacuumOrbit V κ f t)) := by
  apply Tendsto.const_smul
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖)
    (Eventually.of_forall fun n => (hMeas n).restrict) ?_
    (continuous_const.intervalIntegrable 0 t) ?_
  · exact Eventually.of_forall fun n => ae_of_all _ fun s _ => ((U n s).norm_map f).le
  · exact ae_of_all _ fun s _ => hLim s

theorem idealVacuumInstalled_orbit_limits (S : Sectors H) (w : SplittingWindows N c)
    (U : Fin 2 → ℕ → ℕ → Op H) (W : Fin 2 → ℕ → ℝ → Unitary H H)
    (V : Fin 2 → ℝ → Unitary H H)
    (hWindow : ∀ i M (s : ℝ) (u : H.E), Tendsto
      (fun k => exp (((s : ℂ) * Complex.I) • idealColourFinitePrefix w S U i M k) u)
      atTop (𝓝 (W i M s u)))
    (hColour : ∀ i (u : H.E), TendstoUniformly
      (fun M s => W i M (-s/c.hbar) u) (fun s => V i s u) atTop)
    (i : Fin 2) (f : H.E) (t : ℝ) :
    (∀ M, Tendsto (fun k => idealVacuumOrbit (idealColourFiniteGroup w S U i M k) (-1/c.hbar) f t)
      atTop (𝓝 (idealVacuumOrbit (fun s => W i M (-s/c.hbar)) (-1/c.hbar) f t))) ∧
    Tendsto (fun M => idealVacuumOrbit (fun s => W i M (-s/c.hbar)) (-1/c.hbar) f t)
      atTop (𝓝 (idealVacuumOrbit (V i) (-1/c.hbar) f t)) := by
  have hGroup (M k : ℕ) (s : ℝ) (v : H.E) : idealColourFiniteGroup w S U i M k s v =
      exp ((((-1/c.hbar*s : ℝ) : ℂ) * Complex.I) • idealColourFinitePrefix w S U i M k) v := by
    rw [idealColourFiniteGroup_apply, show -1/c.hbar*s = -s/c.hbar by ring]
  have hMeas (M k : ℕ) : AEStronglyMeasurable (fun s => idealColourFiniteGroup w S U i M k s f)
      volume := (idealVacuumOrbit_continuous (idealColourFinitePrefix_selfAdjoint w S U i M k)
        (hGroup M k) f).aestronglyMeasurable
  have hLim (M : ℕ) (s : ℝ) : Tendsto (fun k => idealColourFiniteGroup w S U i M k s f)
      atTop (𝓝 (W i M (-s/c.hbar) f)) := by
    simpa only [idealColourFiniteGroup_apply] using hWindow i M (-s/c.hbar) f
  refine ⟨fun M => idealVacuumInstalled_orbit_limit _ f t (hMeas M) (hLim M), ?_⟩
  exact idealVacuumInstalled_orbit_limit _ f t
    (fun M => aestronglyMeasurable_of_tendsto_ae atTop (hMeas M) (ae_of_all _ (hLim M)))
    ((hColour i f).tendsto_at)

end QG.Scalar.Dynamics.Radiation
