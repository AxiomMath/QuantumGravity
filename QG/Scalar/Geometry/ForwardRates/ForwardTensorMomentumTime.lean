import QG.Scalar.Geometry.ForwardRates.ForwardScalarMomentumTime
import QG.Scalar.Geometry.Dirichlet.MetricTTEquation
import QG.Geometry.Hamiltonian.TTLongitudinal
import QG.Scalar.Geometry.Radial.Evolution.RadialLongitudinalGradient

/-! Signed tensor momentum increments and removal of the longitudinal lift. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow QG.Geometry
open private physical_vectorGradient_mem physical_longitudinalL2 spatialTensorL2_norm_sq
  from QG.Scalar.Geometry.Radial.Evolution.RadialLongitudinalGradient
open private radialLongitudinal_memLp from QG.Scalar.Geometry.Radial.Mesh.RadialMomentumStability
open private spatialDerivative_sub_smooth from QG.Geometry.Constraints.SmoothLift

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

def forwardTensorMomentumRate (f : ℝ → Amp) (solve : Solver) (s : ℝ)
    (i j : Axis) : Function3 :=
  fun x => (Hamiltonian.generator units (Energy.data (f s)) (Energy.potentials (solve s (f s)))
    (1 + (solve s (f s)).2.1) (solve s (f s)).2.2 x).momentum i j

private theorem forward_momentum_joint {I : Set ℝ} (hI : IsOpen I)
    {y f : ℝ → Amp} {d : ℝ} {solve : Solver} (hSlab : slab I y d f solve)
    (i j : Axis) :
    ContDiffOn ℝ 1 (fun p : ℝ × Space3 => spatialMomentum units (f p.1)
      (solve p.1 (f p.1)) p.2 i j) (I ×ˢ univ) := by
  let Y (s : ℝ) := (solve s (f s)).1.2
  have hY (j : Axis) : ContDiffOn ℝ 2 (fun p : ℝ × Space3 => Y p.1 j p.2)
      (I ×ˢ univ) := by
    obtain ⟨i, hi⟩ := coordinateSlot_surjective (false, some j)
    simpa only [← auxiliarySlot_coordinateSlot, hi, auxiliarySlot, Y, Nat.cast_ofNat] using
      (hSlab.1 2).2.1 i.val
  have hD (i j : Axis) : ContDiffOn ℝ 1
      (fun p : ℝ × Space3 => partialD (Y p.1 j) i p.2) (I ×ˢ univ) := by
    have hY' : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1)
        (fun p : ℝ × Space3 => Y p.1 j p.2) (I ×ˢ univ) := by
      convert hY j using 1; norm_num
    simpa only [Nat.cast_one] using contDiffOn_partialD_of_joint hI (n := 1) hY' i
  have hV : ContDiffOn ℝ 1 (fun p : ℝ × Space3 => velocity (f p.1) (tt i j) p.2)
      (I ×ˢ univ) := by simpa using ((hSlab.1 1).2.2 (tt i j)).2
  simp only [spatialMomentum, Matrix.of_apply]
  exact (((hV.div_const units.kappa).add (hD j i)).add (hD i j)).sub
    (contDiffOn_const.mul (ContDiffOn.sum (s := Finset.univ) fun k _ => hD k k))

/-- Integrate the momentum density row and project its increment in the
fixed physical tensor L² space. The homogeneous Dirichlet gradients of
the canonical auxiliary representatives lie in the longitudinal domain. -/
theorem radial_forward_slab_tensor_momentum_increment
    {I K : Set ℝ} (hI : IsOpen I) (hK : Convex ℝ K) (hKI : K ⊆ I)
    {y f : ℝ → Amp} {d : ℝ} {solve : Solver} (hSlab : slab I y d f solve)
    {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ s ∈ K, ∀ i j, MemLp (forwardTensorMomentumRate f solve s i j) 2 volume ∧
      lpNorm (forwardTensorMomentumRate f solve s i j) 2 volume ≤ C)
    {t u : ℝ} (ht : t ∈ K) (hu : u ∈ K) (i j : Axis) :
    MemLp (velocity (f u - f t) (tt i j)) 2 volume ∧
      lpNorm (velocity (f u - f t) (tt i j)) 2 volume ≤ units.kappa * (3 * C) * |u-t| := by
  let a (s : ℝ) := solve s (f s)
  let M (s : ℝ) := spatialMomentum units (f s) (a s)
  let D : Metric3 := fun x => M u x - M t x
  have hInc (i j : Axis) : MemLp (fun x => D x i j) 2 volume ∧
      lpNorm (fun x => D x i j) 2 volume ≤ C * |u-t| := by
    exact radial_slab_l2_increment_of_rate hI hK hKI
      (F := fun s x => M s x i j) (D := fun s => forwardTensorMomentumRate f solve s i j)
      (forward_momentum_joint hI hSlab i j)
      (fun s hs x => by
        simpa only [M, a, forwardTensorMomentumRate, Energy.momentum_data] using
          (((hSlab.2 s hs).2.2.2 x).1.1 i j).2)
      hC (fun s hs => hBound s hs i j) ht hu
  let U := spatialTensorL2 D (fun i j => (hInc i j).1)
  have hMu := (hSlab.2 u (hKI hu)).1.1
  have hMt := (hSlab.2 t (hKI ht)).1.1
  let w := f u - f t
  have hw : SmoothEnergy w := fun m => x_sub (hMu m) (hMt m)
  let F : Metric3 := fun x => Matrix.of fun i j => units.kappa⁻¹ * velocity w (tt i j) x
  have hF : SpatialTT F := velocity_spatialTT hw units.kappa⁻¹
  let V := spatialTensorL2 F hF.squareIntegrable
  have hV : WeakTT V := spatialTensorL2_weakTT hF
  let Y (s : ℝ) : Vector3 := (a s).1.2
  let ΔY : Vector3 := Y u - Y t
  have hYreg (s : ℝ) (hs : s ∈ I) (j : Axis) :=
    (hSlab.2 s hs).2.1.regular (Y s j) (auxiliarySlot_mem (a s) (false, some j))
  have hY₆ (s : ℝ) (hs : s ∈ I) (j : Axis) :=
    (hSlab.2 s hs).2.1.dirichlet (Y s j) (auxiliarySlot_mem (a s) (false, some j))
  have hYdiff (i j : Axis) : partialD (ΔY j) i = partialD (Y u j) i - partialD (Y t j) i :=
    spatialDerivative_sub_smooth (hYreg u (hKI hu) j).1 (hYreg t (hKI ht) j).1 [i]
  have hgrad (j i : Axis) : MemLp (partialD (ΔY j) i) 2 volume := by
    rw [hYdiff]
    exact ((hYreg u (hKI hu) j).2.2 i).sub ((hYreg t (hKI ht) j).2.2 i)
  let G := spatialTensorL2 (fun x => Matrix.of fun i j => partialD (ΔY j) i x)
    (fun i j => hgrad j i)
  have hG : G ∈ gradientSpace := physical_vectorGradient_mem ΔY
    (fun j n => ((hYreg u (hKI hu) j).1 n).sub ((hYreg t (hKI ht) j).1 n))
    (fun j => (hY₆ u (hKI hu) j).sub (hY₆ t (hKI ht) j)) hgrad
  have hVel (c : Component) : velocity w c = velocity (f u) c - velocity (f t) c := by
    simpa only [w, sub_eq_add_neg, neg_one_smul] using
      (massRay_freeField_affine (hMu 2) (hMt 2) (-1)).2 c
  have hSplit : U = V + longitudinalL2 G := by
    rw [physical_longitudinalL2 ΔY hgrad]
    apply PiLp.ext
    rintro ⟨i,j⟩
    apply Lp.ext
    refine (spatialTensorL2_ae (fun i j => (hInc i j).1) i j).trans ?_
    have he : (fun x => D x i j) = (fun x => F x i j) + (fun x => radialLongitudinal ΔY x i j) := by
      funext x
      change D x i j = F x i j + radialLongitudinal ΔY x i j
      simp only [D, M, F, spatialMomentum, radialLongitudinal, Matrix.sub_apply, Matrix.of_apply,
        hVel, hYdiff, Pi.sub_apply, Finset.sum_sub_distrib, div_eq_mul_inv, Y]
      ring
    rw [he]
    let L := spatialTensorL2 (radialLongitudinal ΔY) (radialLongitudinal_memLp hgrad)
    change _ =ᵐ[volume] ⇑(V (i,j) + L (i,j))
    exact (((spatialTensorL2_ae hF.squareIntegrable i j).add
      (spatialTensorL2_ae (radialLongitudinal_memLp hgrad) i j))).symm.trans
      (Lp.coeFn_add (V (i,j)) (L (i,j))).symm
  have hProj : spatialTT.starProjection U = V := projectTT_split hV hG hSplit
  have hU : ‖U‖ ≤ 3 * (C * |u-t|) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [spatialTensorL2_norm_sq]
    calc
      _ ≤ ∑ _i : Axis, ∑ _j : Axis, (C * |u-t|) ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          pow_le_pow_left₀ lpNorm_nonneg (hInc i j).2 _
      _ = _ := by simp [Fintype.card_fin]; ring
  have hComponent : ‖V (i,j)‖ ≤ 3 * (C * |u-t|) :=
    (PiLp.norm_apply_le V (i,j)).trans (hProj ▸ (spatialTT.norm_starProjection_apply_le U).trans hU)
  have hScaled : ‖V (i,j)‖ = units.kappa⁻¹ * lpNorm (velocity w (tt i j)) 2 volume := by
    change ‖(hF.squareIntegrable i j).toLp _‖ = _
    rw [Lp.norm_toLp]
    change lpNorm (units.kappa⁻¹ • velocity w (tt i j)) 2 volume = _
    rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (inv_nonneg.mpr (kappa_pos units).le)]
  rw [hScaled] at hComponent
  refine ⟨(radial_velocity_word_l2 (m := 6) [] (by simp) hw (tt i j)).1, ?_⟩
  have hPrice := mul_le_mul_of_nonneg_left hComponent (kappa_pos units).le
  rw [← mul_assoc, mul_inv_cancel₀ (kappa_pos units).ne', one_mul] at hPrice
  exact hPrice.trans_eq (by ring)

end QG.Scalar.Geometry.Dirichlet
