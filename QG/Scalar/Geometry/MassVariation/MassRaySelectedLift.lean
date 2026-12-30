import QG.Scalar.Geometry.MassVariation.MassRayWeakUniqueness

/-! Identify the finite-order strong ray with the selected continuation
on their actual normalized covariance germ. -/

noncomputable section
open Filter Set Metric
open scoped Topology InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Approximation QG.Canonical QG.Canonical.BH.Calibration

set_option maxHeartbeats 650000
set_option synthInstance.maxSize 2048

@[reducible] local instance : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)

@[reducible] local instance : InnerProductSpace ℝ WeakAuxiliary :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : AuxiliarySlot => ScalarCompletion 0)

/-- Representation of all eight physical auxiliary fields at one ray date. -/
def RepresentsStrongAuxiliary (u : AuxiliarySlot → ScalarCompletion 6) (a : Aux) : Prop :=
  ∀ q x, dirichletValue 4 (u q) x = auxiliarySlot a q x

/-- A finite-order stationary solution and its comparison with the
actual selected solve at the same input. The secant condition uses the
fixed entrance Hessian and only the direction joining the two solutions. -/
structure StrongStationaryRaySecant (y w : Amp) (solve : Amp → Aux)
    (T : WeakAuxiliary ≃L[ℝ] WeakAuxiliary) (C : ℝ) where
  values : ℝ → AuxiliarySlot → ScalarCompletion 6
  smooth : ContDiffAt ℝ 4 values 0
  physical : ℝ → Aux
  stationary : ∀ᶠ t in 𝓝 0, Energy.Stationary units (y + t • w) 0 (physical t)
  represents : ∀ᶠ t in 𝓝 0, RepresentsStrongAuxiliary (values t) (physical t)
  tolerance : ℝ
  contraction : C * tolerance < 1
  controls : ∀ᶠ t in 𝓝 0, ∀ u : AuxiliarySlot → ScalarCompletion 6,
    RepresentsStrongAuxiliary u (solve (y + t • w)) →
      ControlsStationarySecant units (y + t • w) (solve (y + t • w)) (physical t)
        T.toContinuousLinearMap
        (weakAuxiliaryOfStrong (values t) - weakAuxiliaryOfStrong u) tolerance

/-- Identify the strong lift with the selected wide branch. The selected
slot representatives come from the order-six chart itself. -/
theorem onBranch_dirichlet_lift_germ_of_weak_secant {y w : Amp} {a : Aux} {d C : ℝ}
    {B : ℕ → ℝ} {solve : Amp → Aux} (hbranch : Canonical.BH.onBranch y a 6 d B solve)
    (hd : 0 < d) (hy : SmoothEnergy y) (hw : SmoothEnergy w) (hn : xNorm 6 w ≤ 1)
    (T : WeakAuxiliary ≃L[ℝ] WeakAuxiliary) (hInv : ∀ z, ‖T.symm z‖ ≤ C * ‖z‖)
    (hC : 0 ≤ C) (S : StrongStationaryRaySecant y w solve T C) :
    ∃ Z : ℝ → AuxiliarySlot → ScalarCompletion 6, ContDiffAt ℝ 4 Z 0 ∧
      ∀ᶠ t in 𝓝 0, RepresentsStrongAuxiliary (Z t) (solve (y + t • w)) := by
  let I := ball (0 : ℝ) d
  have hnear (t : ℝ) (ht : t ∈ I) : xNorm 6 (y + t • w - y) < d := by
    rw [add_comm y, add_sub_cancel_right, xNorm_smul t (hw 6)]
    have ht' : |t| < d := by simpa only [I, mem_ball, Real.dist_eq, sub_zero] using ht
    exact (mul_le_mul_of_nonneg_left hn (abs_nonneg t)).trans_lt (by simpa only [mul_one] using ht')
  choose u _hweak hu using fun q =>
    onBranch_weakly_continuous_auxiliary_ray hbranch hy hw hn hnear q
  refine ⟨S.values, S.smooth, ?_⟩
  filter_upwards [ball_mem_nhds (0 : ℝ) hd, S.stationary, S.represents, S.controls]
    with t ht hstat hrep hcontrol
  let v : AuxiliarySlot → ScalarCompletion 6 := fun q => u q t
  let b := S.physical t
  let a := solve (y + t • w)
  have hv : RepresentsStrongAuxiliary v a := fun q x => hu q t ht x
  have hyw : SmoothEnergy (y + t • w) := fun m => x_add (hy m) (x_smul t (hw m))
  have ha : Energy.Stationary units (y + t • w) 0 a := (hbranch.2 _ hyw (hnear t ht)).1
  have hΔ := weak_stationary_secant_unique ha hstat hyw T hInv hC S.contraction _ (hcontrol v hv)
  have he : b = a :=
    auxiliary_eq_of_weakAuxiliaryOfStrong_eq hrep hv (sub_eq_zero.mp hΔ)
  change RepresentsStrongAuxiliary (S.values t) a
  rw [← he]
  exact hrep

/-- The weak secant criterion for the strong solution supplies the
actual mass Hessian on each original finite covariance direction. -/
theorem continuation_finite_covariance_hessians_of_weak_secant
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    {p : Composite.Prior} (D : ∀ a n, Difference p n (A.tangent a p.date))
    (hstrong : ∀ a ∈ K, ∀ n, ∀ i : Fin (D a n).size,
      let w := toEnergy units (normalizedCovariance ((D a n).dir i))
      ∀ {C : ℝ} (T : WeakAuxiliary ≃L[ℝ] WeakAuxiliary),
        (∀ u v : TestAux, compactAux u → compactAux v →
          ⟪T (includeWeakAux u), includeWeakAux v⟫_ℝ =
            auxiliaryHessian (Energy.action units (A.y a) 0) (A.a a) (testAux u) (testAux v)) →
        (∀ z, ‖T.symm z‖ ≤ C * ‖z‖) →
        Nonempty (StrongStationaryRaySecant (A.y a) w (A.solve a) T C)) :
    ∃ d > (0 : ℝ), ∃ B : ℕ → ℝ, ∀ a ∈ K,
      Canonical.BH.onBranch (A.y a) (A.a a) 6 d B (A.solve a) ∧
      ∀ n, ∀ i : Fin (D a n).size,
        let v := (D a n).dir i
        let F := fun t => Energy.action units (packet (A.y a) v t) 0
          (A.solve a (packet (A.y a) v t))
        ContDiffAt ℝ 2 F 0 ∧
        iteratedDeriv 2 F 0 = ∫ x, deriv (deriv (massRayDensity (A.y a) (A.solve a) v · x)) 0 := by
  obtain ⟨I, _, _, hKI, _, _, _, d, hd, _, _, _, ⟨B, hB⟩, _⟩ := A.moves K hK
  obtain ⟨_, _, C, hC⟩ := A.stationary K hK 6
  apply continuation_finite_covariance_hessians_of_dirichlet_lift_germs A hK D
  intro a ha n i
  let v := normalizedCovariance ((D a n).dir i)
  let w := toEnergy units v
  have hv : SmoothEnergy (toEnergy units ((D a n).dir i)) := ((D a n).regular i).2
  have hw : SmoothEnergy w := normalizedCovariance_smooth hv
  have hn : xNorm 6 w ≤ 1 := normalizedCovariance_xNorm hv
  have hy : SmoothEnergy (A.y a) := (A.lift a).2.1
  have hbranch := hB a (hKI ha)
  have hstat : Energy.Stationary units (A.y a) 0 (A.a a) := by
    rw [← hbranch.1]
    exact (hbranch.2 _ hy (by simpa only [sub_self, xNorm_zero] using hd)).1
  have hbound := (hC a ha).2.2.1
  obtain ⟨T, hT, hinv⟩ := weakAuxiliaryInverse_of_InverseBound hstat hy hbound
  obtain ⟨S⟩ := hstrong a ha n i T hT hinv
  obtain ⟨Z, hZ, hz⟩ := onBranch_dirichlet_lift_germ_of_weak_secant hbranch hd hy hw hn T hinv hbound.1.le S
  exact ⟨Z, hZ, hz.mono fun t ht q x => (ht q x).symm⟩

end QG.Scalar.Geometry.Dirichlet
