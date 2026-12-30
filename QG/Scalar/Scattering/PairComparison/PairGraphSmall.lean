import QG.Scalar.Scattering.PairComparison.PairCompression
import QG.Scalar.Scattering.Collision.Occupation.PairEnergySmallSchur

/-! A quadratic small-energy bound for the auxiliary collision generator
on upper-occupation pieces. -/

noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c}

theorem pairGenerator_core_eq {p : Packets x} {A : CollisionData}
    (g : GeneratorLaw p A false) (hA : A.ratio = ratio)
    (u : collisionCoreSubmodule x) {v : x.H.E} (hv : Graph x.K.operator u v) :
    v = pairLiftCoreOperator p A hA u := by
  apply (dense_collisionCore x).denseRange_val.eq_of_inner_right ℂ
  intro w
  let w' : collisionCoreSubmodule x := ⟨w,w.property⟩
  obtain ⟨n,D,huD,huN⟩ := u.property
  obtain ⟨m,E,hwE,hwN⟩ := w'.property
  have hu := finiteCount_mono (le_max_left n m) huN
  have hw := finiteCount_mono (le_max_right n m) hwN
  exact (g.2.1 (max n m) (max D E) _ _ _
    (boundedEnergy_mono (le_max_left D E) huD) (boundedEnergy_mono (le_max_right D E) hwE)
    hu hw hv).trans
    ((pairLiftCoreOperator_inner p A hA u w').trans
      (collisionCoreElement_eq p _ u w' hu hw)).symm

/-- The group generator on every bounded-occupation piece at small
energy satisfies the same small-energy law for both its original mark
and its signed pair block. The bound includes every spectator. -/
theorem exists_pairGenerator_small_graph_bound {p : Packets x} {A : CollisionData}
    (g : GeneratorLaw p A false) (hA : A.ratio = ratio) :
    ∃ d > (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ D ∈ Ioc (0 : ℝ) d,
      ∀ N u v, boundedEnergy x D u → finiteCount x N u → Graph x.K.operator u v →
        ‖v‖ ≤ C * ((N : ℝ) + 1) * (D^2 * (1 + |Real.log D|)^6) * ‖u‖ := by
  obtain ⟨d, hd, K, hK, hSchur⟩ := exists_pair_energy_normalized_small_schur A c
  obtain ⟨L, hL, hMark⟩ := originalMarkBlock_count_bound_quadratic p A hA
  let H := pairSchurCartesianBound c 1
  have hH : 0 ≤ H := pairSchurCartesianBound_nonneg c zero_le_one
  let J : ℝ := (Fintype.card (Spins 2) : ℝ)^2 * H * K
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  refine ⟨d, hd, J + L, add_nonneg hJ hL, ?_⟩
  intro D hD N u v huD huN hv
  let U := (1 + |Real.log D|)^6
  let W := K * (D * U)
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hU1 : 1 ≤ U := by
    dsimp only [U]
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one
      (le_add_of_nonneg_right (abs_nonneg (Real.log D))) 6
  have hW : 0 ≤ W := by dsimp only [W]; positivity [hD.1]
  let B := pairSchurCartesianBound c W
  have hB : 0 ≤ B := pairSchurCartesianBound_nonneg c hW
  let M := pairKernel A c false
  have hm := measurable_pairKernel A c false
  have hMarg (i j : Spins 2) :
      ShellWeightedMarginalAt p (pairEnergyNormalizedKernel M) D i j B B :=
    pairWeightedMarginalAt_of_fibreSchur p _ i j hW
      (measurable_pairEnergyNormalizedKernel hm i j)
      (fun P hP hPD a => hSchur D hD false i j P hP hPD a)
  have hfix := pair_energy_fixed_spectator_bound p M hm hD.1.le (fun _ _ => B) (fun _ _ => B) hMarg
  rw [pairEnergySchurConstant_uniform hB] at hfix
  let R : ℝ := (Fintype.card (Spins 2) : ℝ)^2 * B
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hfix' : ∀ (Q : BlockLaw), Q 2 2 = M →
      ∀ n (w z : x.H.E), boundedEnergy x (max D 0) w → boundedEnergy x (max D 0) z →
        ‖lifted p Q 2 2 n w z‖ ≤ R * max D 0 * ((n+1 : ℕ) : ℝ) *
          ‖x.F.number.P {((2+n : ℕ) : ℝ)} w‖ * ‖x.F.number.P {((2+n : ℕ) : ℝ)} z‖ := by
    simpa only [max_eq_left hD.1.le] using hfix
  have hpair := pairOnlyBlock_count_bound_at p M D hR hfix'
  have hpair' : CollisionLiftBoundAt p (pairOnlyBlock M) D (J * (D^2 * U)) := by
    have he : R * max D 0 = J * (D^2 * U) := by
      rw [max_eq_left hD.1.le]
      dsimp only [R, B, J, H, W]
      rw [pairSchurCartesianBound_mul c (K * (D * U))]
      ring
    rwa [he] at hpair
  have hmark : CollisionLiftBoundAt p (originalMarkBlock A c) D (L * D^2) := by
    simpa only [max_eq_left hD.1.le] using hMark D
  have hlocal := signed_count_bound_add p A hpair' hmark
  let u' : collisionCoreSubmodule x := ⟨u,N,D,huD,huN⟩
  rw [pairGenerator_core_eq g hA u' hv]
  have hnorm : ‖pairLiftCoreOperator p A hA u'‖ ≤
      (J * (D^2 * U) + L * D^2) * ((N : ℝ) + 1) * ‖u‖ := by
    unfold pairLiftCoreOperator
    exact collisionLiftCoreOperator_norm_le_at _ _ _ (by positivity) hlocal N u' huD huN
  refine hnorm.trans ?_
  have hcoef : J * (D^2 * U) + L * D^2 ≤ (J+L) * (D^2 * U) := by
    rw [add_mul]
    apply add_le_add_right
    rw [← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) hU1
  calc
    _ ≤ (J+L) * (D^2 * U) * ((N : ℝ) + 1) * ‖u‖ := by gcongr
    _ = _ := by ring

end QG.Scalar.Scattering
