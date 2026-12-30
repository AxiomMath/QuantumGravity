import QG.Scalar.Geometry.Radial.Evolution.RadialCentreSpatialRates
import QG.Scalar.Geometry.Radial.Evolution.RadialCentreFrozenChart
import QG.Scalar.Geometry.MassVariation.MassRayMixed
import QG.Scalar.Geometry.MassVariation.MassRayFreeRates

/-! The free energy speed of the actual radial centre and its consequence
for the lapse and square-root symmetrizer. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow QG.Geometry QG.Geometry.Hamiltonian

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

open private rawRadialProfileSix from QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalNormSix
open private spatialDerivative_sub_smooth from QG.Geometry.Constraints.SmoothLift
open private radialDecayWeight radialDecayWeight_integrable
  from QG.Scalar.Geometry.Radial.Mesh.RadialCompactFourierEuler
open private bracket_ge_one from QG.Scalar.Geometry.Radial.Mesh.RadialCompactFourierTail
open private scalarOnly_tensor_fields from QG.Canonical.RadialFields

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private theorem radial_centre_scalar_joint (A : Canonical.BH.Continuation g J) (q : Bool)
    (n : ℕ) : ContDiff ℝ n (fun p : ℝ × Space3 =>
      if q then position (A.y p.1) sc p.2 else velocity (A.y p.1) sc p.2) := by
  apply contDiff_iff_contDiffAt.mpr
  rintro ⟨t,x⟩
  obtain ⟨I,hI,_,hKI,_,_,_,d,_,ε,hε,_,_,_,_,hMove⟩ := A.moves {t} isCompact_singleton
  have ht : t ∈ I := hKI (mem_singleton _)
  obtain ⟨hCentre,_,_,hSlab,_⟩ := hMove t (mem_singleton _)
  have hNear : admissible (A.y t) ε (A.y t) :=
    ⟨(A.lift t).2.1, by simpa only [sub_self, xNorm_zero] using hε⟩
  let f := fun s => A.flow t s (A.y t)
  have hFlow : slab I A.y d f A.solve := (hSlab _ hNear).2
  have hN := (hI.prod isOpen_univ).mem_nhds (show (t,x) ∈ I ×ˢ (univ : Set Space3) from
    ⟨ht, mem_univ _⟩)
  have he : (fun p : ℝ × Space3 =>
      if q then position (f p.1) sc p.2 else velocity (f p.1) sc p.2) =ᶠ[𝓝 (t,x)]
      (fun p => if q then position (A.y p.1) sc p.2 else velocity (A.y p.1) sc p.2) := by
    filter_upwards [hN] with p hp
    have hd := data_congr (hCentre p.1 hp.1)
    cases q
    · exact congrArg (fun z : Fields => z.pi p.2) hd
    · exact congrArg (fun z : Fields => z.phi p.2) hd
  apply ContDiffAt.congr_of_eventuallyEq _ he.symm
  cases q
  · exact (((hFlow.1 n).2.2 sc).2.contDiffAt hN)
  · exact (((hFlow.1 n).2.2 sc).1.contDiffAt hN)

private theorem radial_spatial_word_joint {F : ℝ × Space3 → ℝ}
    (hF : ∀ n : ℕ, ContDiff ℝ n F) (l : List Axis) (n : ℕ) :
    ContDiff ℝ n (fun p : ℝ × Space3 => spatialDerivative (fun x => F (p.1,x)) l p.2) := by
  induction l generalizing n with
  | nil => exact hF n
  | cons i l ih =>
    have hm := contDiffOn_partialD_of_joint (I := (univ : Set ℝ))
      isOpen_univ (n := n) (F := fun p => spatialDerivative (fun x => F (p.1,x)) l p.2)
      (by simpa only [univ_prod_univ, contDiffOn_univ, ← Nat.cast_succ] using ih (n+1)) i
    simpa only [univ_prod_univ, contDiffOn_univ, spatialDerivative, List.foldr_cons] using hm

private theorem radial_spatial_word_time_derivative {F : ℝ × Space3 → ℝ}
    (hF : ∀ n : ℕ, ContDiff ℝ n F) (l : List Axis) (t : ℝ) (x : Space3) :
    HasDerivAt (fun s => spatialDerivative (fun z => F (s,z)) l x)
      (spatialDerivative (fun z => deriv (fun s => F (s,z)) t) l x) t := by
  induction l generalizing x with
  | nil =>
    exact ((hF 1).differentiable one_ne_zero (t,x)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x)) |>.differentiableAt.hasDerivAt
  | cons i l ih =>
    let G (p : ℝ × Space3) := spatialDerivative (fun z => F (p.1,z)) l p.2
    have hG : ContDiffOn ℝ 2 G (univ ×ˢ univ) := by
      simpa only [univ_prod_univ, contDiffOn_univ, Nat.cast_ofNat, G] using radial_spatial_word_joint hF l 2
    have hd := hasDerivAt_partialD_of_joint_contDiff isOpen_univ hG (mem_univ t) x i
    have he : (fun z => deriv (fun s => G (s,z)) t) =
        spatialDerivative (fun z => deriv (fun s => F (s,z)) t) l :=
      funext fun z => (ih z).deriv
    rw [he] at hd
    exact hd

private theorem radial_decay_weight_memLp : MemLp radialDecayWeight 2 (volume : Measure Space3) := by
  apply (memLp_two_iff_integrable_sq radialDecayWeight_integrable.aestronglyMeasurable).2
  refine radialDecayWeight_integrable.mono'
    (radialDecayWeight_integrable.aestronglyMeasurable.pow 2) (.of_forall fun x => ?_)
  have h₀ : 0 ≤ radialDecayWeight x := by unfold radialDecayWeight ScalarModel.bracket; positivity
  have h₁ : radialDecayWeight x ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (bracket_ge_one x))
  rw [Real.norm_of_nonneg (sq_nonneg _), pow_two]
  exact mul_le_of_le_one_left h₀ h₁

private theorem radial_free_secant_word_bound (A : Canonical.BH.Continuation g J)
    {R : ℝ} :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ Icc (-R) R, ∀ s ∈ Icc (-R) R, ∀ i : RadialEnergySlotSix,
      lpNorm (rawRadialProfileSix (A.y s - A.y t) i) 2 volume ≤ C * |s-t| := by
  obtain ⟨C,hC,hRate⟩ := radial_centre_scalar_rate_spatial_bound A (K := Icc (-R) R) isCompact_Icc 7
  refine ⟨C * lpNorm radialDecayWeight 2 volume, mul_nonneg hC lpNorm_nonneg, fun t ht s hs i => ?_⟩
  have hBound (q : Bool) (l : List Axis) (hl : l.length ≤ 7) (x : Space3) :
      ‖spatialDerivative (fun z => if q then position (A.y s) sc z else velocity (A.y s) sc z) l x -
        spatialDerivative (fun z => if q then position (A.y t) sc z else velocity (A.y t) sc z) l x‖
        ≤ C * |s-t| * radialDecayWeight x := by
    let F (p : ℝ × Space3) := if q then position (A.y p.1) sc p.2 else velocity (A.y p.1) sc p.2
    let r (p : ℝ) := spatialDerivative (fun z => F (p,z)) l x
    have hDer (p : ℝ) : HasDerivAt r
        (spatialDerivative (fun z => deriv (fun a => F (a,z)) p) l x) p :=
      radial_spatial_word_time_derivative (radial_centre_scalar_joint A q) l p x
    have h := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := r) (C := C * radialDecayWeight x)
      (fun p _ => (hDer p).differentiableAt)
      (fun p hp => by rw [(hDer p).deriv]; exact hRate p hp q l hl x) (convex_Icc (-R) R) ht hs
    simpa only [r,F, Real.norm_eq_abs, mul_right_comm C] using h
  have hy (t : ℝ) := (A.lift t).2.1
  have hz : SmoothEnergy (A.y s - A.y t) := fun m => x_sub (hy s m) (hy t m)
  have hScalar : ScalarOnly (A.y s - A.y t) := by
    filter_upwards [(A.lift s).1, (A.lift t).1] with k hs ht a b
    change A.y s k (tt a b) - A.y t k (tt a b) = 0
    rw [hs,ht,sub_zero]
  have hPos (j : Component) : position (A.y s - A.y t) j =
      position (A.y s) j - position (A.y t) j := by
    simpa only [sub_eq_add_neg, neg_one_smul] using
      (massRay_freeField_affine (hy s 2) (hy t 2) (-1)).1 j
  have hVel (j : Component) : velocity (A.y s - A.y t) j =
      velocity (A.y s) j - velocity (A.y t) j := by
    simpa only [sub_eq_add_neg, neg_one_smul] using
      (massRay_freeField_affine (hy s 2) (hy t 2) (-1)).2 j
  have hw (x : Space3) : 0 ≤ radialDecayWeight x := by unfold radialDecayWeight ScalarModel.bracket; positivity
  let M := C * |s-t|
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hp (x : Space3) : ‖rawRadialProfileSix (A.y s - A.y t) i x‖ ≤ M * radialDecayWeight x := by
    rcases i with ⟨⟨⟨n,l⟩,c⟩,j⟩
    have hn : (List.ofFn l).length ≤ 6 := by simp only [List.length_ofFn]; omega
    cases c with
    | inl c =>
      obtain ⟨a,b⟩ := c
      obtain ⟨hP,hV⟩ := scalarOnly_tensor_fields hScalar a b
      cases j with
      | none =>
        change ‖spatialDerivative (velocity (A.y s - A.y t) (tt a b)) (List.ofFn l) x‖ ≤ _
        rw [hV, spatialDerivative_zero]
        simpa only [Pi.zero_apply, norm_zero] using mul_nonneg hM (hw x)
      | some k =>
        change ‖spatialDerivative (partialD (position (A.y s - A.y t) (tt a b)) k)
          (List.ofFn l) x‖ ≤ _
        rw [hP, partialD_zero, spatialDerivative_zero]
        simpa only [Pi.zero_apply, norm_zero] using mul_nonneg hM (hw x)
    | inr c =>
      cases c
      cases j with
      | none =>
        change ‖spatialDerivative (velocity (A.y s - A.y t) sc) (List.ofFn l) x‖ ≤ _
        rw [hVel, spatialDerivative_sub_smooth (velocity_smooth_order (hy s) sc)
          (velocity_smooth_order (hy t) sc), Pi.sub_apply]
        exact hBound false _ (hn.trans (by decide)) x
      | some j =>
        change ‖spatialDerivative (partialD (position (A.y s - A.y t) sc) j) (List.ofFn l) x‖ ≤ _
        rw [show ∀ f : Function3, spatialDerivative (partialD f j) (List.ofFn l) =
            spatialDerivative f (List.ofFn l ++ [j]) from fun f => by
              simp only [spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil],
          hPos, spatialDerivative_sub_smooth (position_smooth_order (hy s) sc)
            (position_smooth_order (hy t) sc), Pi.sub_apply]
        exact hBound true _ (by simp only [List.length_append, List.length_singleton]; omega) x
  have hLp := radial_decay_weight_memLp.const_smul M
  have h := lpNorm_mono_real hLp hp
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hM] at h
  exact h.trans_eq (by dsimp only [M]; ring)

/-- On compact date sets the original scalar free motion has a uniform
local time Lipschitz bound in the order-six Fourier energy norm. -/
theorem radial_centre_free_secants (A : Canonical.BH.Continuation g J) {K : Set ℝ}
    (hK : IsCompact K) :
    ∃ B ≥ (0 : ℝ), ∀ t ∈ K, ∀ᶠ s in 𝓝 t, xNorm 6 (A.y s - A.y t) ≤ B * |s-t| := by
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨C,hC,hBound⟩ := radial_free_secant_word_bound A (R := R+1)
  let D : ℝ := Real.sqrt (10 * Fintype.card RadialEnergySlotSix) * C
  refine ⟨D, by dsimp only [D]; positivity, fun t ht => ?_⟩
  have hti : t ∈ Ioo (-(R+1)) (R+1) := by
    have h : |t| ≤ R := by simpa only [mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hR ht
    exact ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩
  filter_upwards [isOpen_Ioo.mem_nhds hti] with s hs
  have hy : SmoothEnergy (A.y s - A.y t) := fun m => x_sub ((A.lift s).2.1 m) ((A.lift t).2.1 m)
  have hPoint := hBound t (Ioo_subset_Icc_self hti) s (Ioo_subset_Icc_self hs)
  have hUpper : (∑ i : RadialEnergySlotSix, lpNorm (rawRadialProfileSix (A.y s - A.y t) i)
        2 volume ^ 2) ≤ Fintype.card RadialEnergySlotSix * (C * |s-t|)^2 := by
    calc
      _ ≤ ∑ _ : RadialEnergySlotSix, (C * |s-t|)^2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ lpNorm_nonneg (hPoint i) _
      _ = _ := by simp
  have hLower := (radial_raw_energy_six_comparison hy).1.trans hUpper
  have hD₂ : (D * |s-t|)^2 = 10 * (Fintype.card RadialEnergySlotSix *
      (C * |s-t|)^2) := by
    dsimp only [D]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  apply (sq_le_sq₀ (xNorm_nonneg _ _) (by positivity)).mp
  rw [hD₂]
  linarith only [hLower]

/-- The absolute lapse time derivative is bounded on the full physical
space, uniformly on compact sets of continuation dates. -/
theorem radial_centre_lapse_temporal_rate_bound (A : Canonical.BH.Continuation g J) {K : Set ℝ}
    (hK : IsCompact K) :
    ∃ L ≥ (0 : ℝ), ∀ t ∈ K, ∀ x : Space3, |deriv (fun s => (A.a s).2.1 x) t| ≤ L := by
  obtain ⟨B,hB,hFree⟩ := radial_centre_free_secants A hK
  exact radial_centre_lapse_rate_bound_of_free_secants A hK hB hFree

/-- The radial principal weights have uniformly bounded square-root time
derivatives over all physical space at compact continuation dates. -/
theorem radial_centre_sqrt_weight_rate_bound (A : Canonical.BH.Continuation g J) {K : Set ℝ}
    (hK : IsCompact K) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K, ∀ x c j,
      |deriv (fun s => Real.sqrt (radialPrincipalWeight A s x c j)) t| ≤ C := by
  obtain ⟨L,hL,hLapse⟩ := radial_centre_lapse_temporal_rate_bound A hK
  exact radial_centre_sqrt_weight_rate_bound_of_lapse A hK hL hLapse

end QG.Scalar.Geometry.Dirichlet
