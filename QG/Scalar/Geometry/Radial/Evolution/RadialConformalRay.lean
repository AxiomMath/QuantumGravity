import QG.Scalar.Geometry.Radial.Evolution.RadialConformalBranchTail
import QG.Scalar.Geometry.MassVariation.MassRaySelectedGradientLocal

/-! Strong convergence of the physical conformal gradient on selected radial rays. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology ENNReal

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry QG.Canonical QG.Canonical.BH.FractionSymbol Dirichlet
open QG.ScalarModel.BH (units)

open private spatialDerivative_sub_smooth from QG.Geometry.Constraints.SmoothLift

/-- The conformal slot converges strongly in spatial Lebesgue L² along
each selected normalized ray of regular radial solves. The chart
envelope controls the exterior uniformly over the entire ray germ. -/
theorem onBranch_radial_ray_conformal_gradient_tendsto
    {y w : Amp} {a : Aux} {d : ℝ} {B : ℕ → ℝ} {solve : Amp → Aux}
    (hbranch : Canonical.BH.onBranch y a 6 d B solve) (hd : 0 < d)
    (hy : SmoothEnergy y) (hw : SmoothEnergy w) (hn : xNorm 6 w ≤ 1)
    {q : ℝ → Amp} {ψ : ℝ → ℝ → ℝ}
    (hcentre : toEnergy units (q 0) = y ∧ ScalarOnly y ∧ regularSolve (q 0) a (ψ 0))
    (hray : ∀ᶠ t in 𝓝 (0 : ℝ),
      toEnergy units (q t) = y + t • w ∧ ScalarOnly (y + t • w) ∧
      regularSolve (q t) (solve (y + t • w)) (ψ t))
    (i : Axis) :
    Tendsto (fun t : ℝ => lpNorm (partialD ((solve (y + t • w)).1.1 - a.1.1) i) 2 volume)
      (𝓝 0) (𝓝 0) := by
  let I := ball (0 : ℝ) d
  let F (t : ℝ) := (solve (y + t • w)).1.1
  let G (t : ℝ) := partialD (F t) i
  have h₀ : F 0 = a.1.1 := by simp [F, hbranch.1]
  have hreg (t : ℝ) : SmoothEnergy (y + t • w) :=
    fun n => x_add (hy n) (x_smul t (hw n))
  have hsub (t : ℝ) : y + t • w - y = t • w := by abel
  have hnear (t : ℝ) (ht : t ∈ I) : xNorm 6 (y + t • w - y) < d := by
    rw [hsub, xNorm_smul _ (hw 6)]
    have ht' : |t| < d := by simpa [I, mem_ball, Real.dist_eq] using ht
    exact ((mul_le_mul_of_nonneg_left hn (abs_nonneg t)).trans_eq (mul_one _)).trans_lt ht'
  let X := xNorm 2 y + d * xNorm 2 w
  have hX : 0 ≤ X := add_nonneg (xNorm_nonneg _ _) (mul_nonneg hd.le (xNorm_nonneg _ _))
  have hnorm (t : ℝ) (ht : t ∈ I) : xNorm 2 (y + t • w) ≤ X := by
    have ht' : |t| ≤ d := (show |t| < d by simpa [I, mem_ball, Real.dist_eq] using ht).le
    refine (xNorm_add_le (hy 2) (x_smul t (hw 2))).trans ?_
    rw [xNorm_smul _ (hw 2)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ht' (xNorm_nonneg _ _))
  obtain ⟨_,_,C,hC,hTail⟩ := onBranch_radial_conformal_slot_tail B hX
  have ht₀ : (0 : ℝ) ∈ I := mem_ball_self hd
  have hst (t : ℝ) (ht : t ∈ I) := (hbranch.2 _ (hreg t) (hnear t ht)).1
  have hslot (t : ℝ) (ht : t ∈ I) :=
    (hst t ht).regular _ (auxiliarySlot_mem (solve (y+t • w)) (false,none))
  have hEq (t : ℝ) (ht : t ∈ I) : partialD (F t - a.1.1) i = G t - G 0 := by
    rw [← h₀]
    exact spatialDerivative_sub_smooth (hslot t ht).1 (hslot 0 ht₀).1 [i]
  have hLp (t : ℝ) (ht : t ∈ I) : MemLp (G t) 2 volume := (hslot t ht).2.2 i
  have hE (q : Amp) (ψ : ℝ → ℝ) (t : ℝ) (ht : t ∈ I) (R : ℝ) (hR : 0 < R)
      (he : toEnergy units q = y + t • w) (hsc : ScalarOnly (y+t • w))
      (hs : regularSolve q (solve (y+t • w)) ψ) :
      ∫ x in {x : Space3 | R < ‖x‖}, G t x ^ 2 ≤ C / R := by
    have h := (hTail (q := q) (ψ := ψ) hbranch (he.symm ▸ hnear t ht) (he.symm ▸ hnorm t ht)
      (he.symm ▸ hsc) (he.symm ▸ hs)).2 R hR i
    simpa only [he] using h
  apply onBranch_auxiliary_partialD_tendsto_of_tight hbranch hd hy hw hn (false,none) i
  intro η hη
  let R := 4 * C / η + 1
  have hR : 0 < R := by dsimp only [R]; positivity
  let K := closedBall (0 : Space3) R
  have hK : IsCompact K := isCompact_closedBall _ _
  refine ⟨K,hK,?_⟩
  have hKE : Kᶜ = {x : Space3 | R < ‖x‖} := by
    ext x
    simp [K, Metric.mem_closedBall, dist_zero_right]
  have hc := hE (q 0) (ψ 0) 0 ht₀ R hR
    (by simpa only [zero_smul,add_zero] using hcentre.1)
    (by simpa only [zero_smul,add_zero] using hcentre.2.1)
    (by simpa only [zero_smul,add_zero,hbranch.1] using hcentre.2.2)
  filter_upwards [hray, ball_mem_nhds (0 : ℝ) hd] with t ht hI
  have hT := hE (q t) (ψ t) t hI R hR ht.1 ht.2.1 ht.2.2
  change (∫ x in Kᶜ, ‖partialD (F t - a.1.1) i x‖ ^ 2) < η
  rw [hKE, hEq t hI]
  have hI₂ (s : ℝ) (hs : s ∈ I) : Integrable (fun x => G s x ^ 2) :=
    (memLp_two_iff_integrable_sq (hLp s hs).aestronglyMeasurable).mp (hLp s hs)
  have hD := (memLp_two_iff_integrable_sq ((hLp t hI).sub (hLp 0 ht₀)).aestronglyMeasurable).mp
    ((hLp t hI).sub (hLp 0 ht₀))
  have hcomp : Integrable (fun x => 2 * (G t x ^ 2 + G 0 x ^ 2)) :=
    ((hI₂ t hI).add (hI₂ 0 ht₀)).const_mul 2
  simp only [Real.norm_eq_abs, sq_abs]
  calc
    _ ≤ ∫ x in {x : Space3 | R < ‖x‖}, 2 * (G t x ^ 2 + G 0 x ^ 2) := by
      refine integral_mono_ae hD.integrableOn hcomp.integrableOn (.of_forall fun x => ?_)
      simp only [Pi.sub_apply]
      nlinarith only [sq_nonneg (G t x + G 0 x)]
    _ ≤ 4 * C / R := by
      rw [integral_const_mul, integral_add (hI₂ t hI).integrableOn (hI₂ 0 ht₀).integrableOn]
      exact (mul_le_mul_of_nonneg_left (add_le_add hT hc) (by norm_num)).trans_eq (by ring)
    _ < η := by
      apply (div_lt_iff₀ hR).2
      rw [show R = 4 * C / η + 1 by rfl, mul_add, mul_one,
        mul_comm η (4 * C / η), div_mul_cancel₀ _ hη.ne']
      linarith only [hη]

end QG.Scalar.Geometry
