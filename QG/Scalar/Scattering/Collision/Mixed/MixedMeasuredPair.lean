import QG.Scalar.Scattering.Collision.Mixed.MixedMeasuredKernel
import QG.Scalar.Scattering.Collision.Mixed.MixedRestColumnPairing

/-! Angular test pairings of the isolated series and the physical Duhamel kernel. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel
open BoundedFibreKernel (columnPair)

open private trialMixedExponentialFibre from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedDeflectionWeight
open private integrable_fixedTotalPhysicalMixedDuhamel_integrand
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalMixedBounds
open private coe_crossingKernelLp norm_sq_L2_eq_integral
  from QG.Scalar.Scattering.Collision.Angular.MixedDeflectionLimit
open private unweightedCrossing_measurable unweightedCrossing_bound
  from QG.Scalar.Scattering.Collision.Mixed.MixedMeasuredKernel

local notation "L²pair" => Lp ℂ 2 (angularPhase.prod angularPhase)

private theorem angularTestTensor_memLp (U V : AngularL2) :
    MemLp (fun z : AngularIndex × AngularIndex => V z.1 * conj (U z.2)) 2
      (angularPhase.prod angularPhase) := by
  refine (memLp_two_iff_integrable_sq_norm
    ((Lp.aestronglyMeasurable V).comp_fst.mul (Lp.aestronglyMeasurable U).comp_snd.star)).mpr ?_
  change Integrable (fun z : AngularIndex × AngularIndex => ‖V z.1 * conj (U z.2)‖ ^ 2)
    (angularPhase.prod angularPhase)
  simpa only [norm_mul, Complex.norm_conj, mul_pow] using
    ((Lp.memLp V).integrable_norm_pow (by decide : 2 ≠ 0)).mul_prod
      ((Lp.memLp U).integrable_norm_pow (by decide : 2 ≠ 0))

private def angularTestTensor (U V : AngularL2) : L²pair :=
  (angularTestTensor_memLp U V).toLp (fun z => V z.1 * conj (U z.2))

private theorem angularTestTensor_ae (U V : AngularL2) :
    ⇑(angularTestTensor U V) =ᵐ[angularPhase.prod angularPhase]
      fun z => V z.1 * conj (U z.2) := MemLp.coeFn_toLp _

private theorem norm_angularTestTensor (U V : AngularL2) :
    ‖angularTestTensor U V‖ = ‖V‖ * ‖U‖ := by
  have hEq := (angularTestTensor_ae U V).mono fun _ h => congrArg (fun w : ℂ => ‖w‖ ^ 2) h
  have hs : ‖angularTestTensor U V‖ ^ 2 = (‖V‖ * ‖U‖) ^ 2 := by
    rw [norm_sq_L2_eq_integral, integral_congr_ae hEq]
    simp only [norm_mul, Complex.norm_conj, mul_pow]
    rw [integral_prod_mul (fun v : AngularIndex => ‖V v‖ ^ 2) (fun u : AngularIndex => ‖U u‖ ^ 2),
      ← norm_sq_L2_eq_integral V, ← norm_sq_L2_eq_integral U]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hs

private theorem angularTestTensor_sub (U V U₀ V₀ : AngularL2) :
    angularTestTensor U V - angularTestTensor U₀ V₀ =
      angularTestTensor (U-U₀) V + angularTestTensor U₀ (V-V₀) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (angularTestTensor U V) (angularTestTensor U₀ V₀),
    Lp.coeFn_add (angularTestTensor (U-U₀) V) (angularTestTensor U₀ (V-V₀)),
    angularTestTensor_ae U V, angularTestTensor_ae U₀ V₀,
    angularTestTensor_ae (U-U₀) V, angularTestTensor_ae U₀ (V-V₀),
    Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_sub U U₀),
    Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_sub V V₀)] with z h₁ h₂ hUV hU₀V₀ hUV₀ hU₀V hU hV
  rw [h₁,h₂,Pi.sub_apply,Pi.add_apply,hUV,hU₀V₀,hUV₀,hU₀V]
  change (U-U₀) z.2 = _ at hU
  change (V-V₀) z.1 = _ at hV
  rw [hU,hV,Pi.sub_apply,Pi.sub_apply,map_sub]
  ring

private theorem continuous_angularTestTensor :
    Continuous (fun p : AngularL2 × AngularL2 => angularTestTensor p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hUpper : ∀ z : AngularL2 × AngularL2,
      ‖angularTestTensor z.1 z.2 - angularTestTensor p.1 p.2‖ ≤
        ‖z.2‖ * ‖z.1-p.1‖ + ‖z.2-p.2‖ * ‖p.1‖ := by
    intro z
    rw [angularTestTensor_sub]
    exact (norm_add_le _ _).trans_eq (by simp only [norm_angularTestTensor])
  have hLim : Tendsto (fun z : AngularL2 × AngularL2 =>
      ‖z.2‖ * ‖z.1-p.1‖ + ‖z.2-p.2‖ * ‖p.1‖) (𝓝 p) (𝓝 0) := by
    have hContinuous : Continuous (fun z : AngularL2 × AngularL2 =>
        ‖z.2‖ * ‖z.1-p.1‖ + ‖z.2-p.2‖ * ‖p.1‖) := by fun_prop
    simpa only [sub_self, norm_zero, mul_zero, zero_mul, add_zero] using hContinuous.tendsto p
  exact squeeze_zero (fun _ => norm_nonneg _) hUpper hLim

/-- Pair an angular product kernel against incident U and outgoing V. -/
def angularL2TestPairing (U V : AngularL2) : L²pair →L[ℂ] ℂ :=
  innerSL ℂ (angularTestTensor U V)

theorem angularL2TestPairing_eq_integral (U V : AngularL2) (K : L²pair) :
    angularL2TestPairing U V K =
      ∫ z, conj (V z.1) * K z * U z.2 ∂angularPhase.prod angularPhase := by
  change ⟪angularTestTensor U V, K⟫_ℂ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [angularTestTensor_ae U V] with z hz
  rw [RCLike.inner_apply', hz]
  change conj (V z.1 * conj (U z.2)) * K z = _
  rw [map_mul, Complex.conj_conj]
  ring

/-- Joint continuity in the angular kernel and both square-integrable tests. -/
theorem continuous_angularL2TestPairing :
    Continuous (fun p : L²pair × (AngularL2 × AngularL2) =>
      angularL2TestPairing p.2.1 p.2.2 p.1) :=
  (continuous_angularTestTensor.comp continuous_snd).inner continuous_fst

theorem angularPair_eq_angularL2TestPairing {T : AngularKernel} (u v : Angular)
    (U V : AngularL2) (K : L²pair)
    (hU : ⇑U =ᵐ[angularPhase] fun a => u a.1 a.2)
    (hV : ⇑V =ᵐ[angularPhase] fun a => v a.1 a.2)
    (hK : ⇑K =ᵐ[angularPhase.prod angularPhase] fun z => T z.1.1 z.2.1 z.1.2 z.2.2) :
    angularPair T u v = angularL2TestPairing U V K := by
  let f (z : AngularIndex × AngularIndex) := conj (V z.1) * K z * U z.2
  let g (z : AngularIndex × AngularIndex) :=
    conj (v z.1.1 z.1.2) * T z.1.1 z.2.1 z.1.2 z.2.2 * u z.2.1 z.2.2
  have hfg : f =ᵐ[angularPhase.prod angularPhase] g := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hU,
      Measure.quasiMeasurePreserving_fst.ae hV, hK] with z hu hv hk
    change U z.2 = _ at hu
    change V z.1 = _ at hv
    simp only [f,g,hu,hv,hk]
  have hf : Integrable f (angularPhase.prod angularPhase) := by
    refine (L2.integrable_inner (𝕜 := ℂ) (angularTestTensor U V) K).congr ?_
    filter_upwards [angularTestTensor_ae U V] with z hz
    rw [RCLike.inner_apply', hz]
    change conj (V z.1 * conj (U z.2)) * K z = f z
    simp only [f, map_mul, Complex.conj_conj]
    ring
  rw [angularL2TestPairing_eq_integral, integral_congr_ae hfg]
  exact (angularPhase_pair_integral_of_integrable g (hf.congr hfg)).2.symm

private theorem angularL2TestPairing_unweightedCrossing
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : H →L[ℂ] H) (f g : Lp H 2 angularPhase) (U V : AngularL2) :
    angularL2TestPairing U V
        (crossingKernelLp M f g unweightedCrossing_measurable zero_le_one unweightedCrossing_bound) =
      ⟪columnPair angularPhase f V, M (columnPair angularPhase g U)⟫_ℂ := by
  rw [angularL2TestPairing_eq_integral]
  refine (integral_congr_ae ?_).trans
    (crossing_kernel_pairing M (Lp.memLp f) (Lp.memLp g) (Lp.memLp V) (Lp.memLp U)).symm
  filter_upwards [coe_crossingKernelLp M f g unweightedCrossing_measurable zero_le_one
    unweightedCrossing_bound] with z hz
  rw [hz,one_mul]
  rfl

theorem angularL2TestPairing_fixedTotalUnweightedMixedDuhamel (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0)) (P : futureCone)
    (G : BoundedInteraction.Group (fixedTotalOccupationSumHilbert P P.property)) (U V : AngularL2) :
    angularL2TestPairing U V (fixedTotalUnweightedMixedDuhamel A c β hβ P G) =
      -(∫ s, ⟪columnPair angularPhase (fixedTotalDressedPhysicalMixedColumn A c β hβ P (s.2-1)) V,
        fixedTotalCrossingMiddle P P.property G s
          (columnPair angularPhase (fixedTotalDressedPhysicalMixedColumn A c β hβ P s.1) U)⟫_ℂ
        ∂mixedDuhamelMeasure) := by
  unfold fixedTotalUnweightedMixedDuhamel fixedTotalPhysicalMixedDuhamel mixedRestDuhamelKernel
  rw [map_neg, ← (angularL2TestPairing U V).integral_comp_comm
    (integrable_fixedTotalPhysicalMixedDuhamel_integrand A c β hβ P G
      unweightedCrossing_measurable zero_le_one unweightedCrossing_bound)]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun s => angularL2TestPairing_unweightedCrossing
    (fixedTotalCrossingMiddle P P.property G s)
    (fixedTotalDressedPhysicalMixedColumn A c β hβ P (s.2-1))
    (fixedTotalDressedPhysicalMixedColumn A c β hβ P s.1) U V

/-- The measured angular pairing on the original phase and spin measures. -/
theorem angularPair_fixedTotalMeasuredKernel (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0)) (P : futureCone)
    (G : BoundedInteraction.Group (fixedTotalOccupationSumHilbert P P.property))
    (u v : Angular) (U V : AngularL2)
    (hU : ⇑U =ᵐ[angularPhase] fun a => u a.1 a.2)
    (hV : ⇑V =ᵐ[angularPhase] fun a => v a.1 a.2) :
    angularPair (fixedTotalMeasuredKernel A c β hβ P G) u v =
      angularPair (angularSeries (trialMixedRestAngularKernel A c β P)) u v -
        ∫ s, ⟪columnPair angularPhase (fixedTotalDressedPhysicalMixedColumn A c β hβ P (s.2-1)) V,
          fixedTotalCrossingMiddle P P.property G s
            (columnPair angularPhase (fixedTotalDressedPhysicalMixedColumn A c β hβ P s.1) U)⟫_ℂ
          ∂mixedDuhamelMeasure := by
  let F := trialMixedExponentialFibre A c β hβ P
  have hF : MemLp (Function.uncurry F.value) 2 (angularPhase.prod angularPhase) :=
    (memLp_const F.bound).mono' F.measurable.aestronglyMeasurable
      (ae_of_all _ fun z => F.entry_le z.1 z.2)
  let S := hF.toLp (Function.uncurry F.value)
  let D := fixedTotalUnweightedMixedDuhamel A c β hβ P G
  have hS : ⇑S =ᵐ[angularPhase.prod angularPhase]
      fun z => angularSeries (trialMixedRestAngularKernel A c β P) z.1.1 z.2.1 z.1.2 z.2.2 :=
    hF.coeFn_toLp
  have hSD : ⇑(S+D) =ᵐ[angularPhase.prod angularPhase]
      fun z => fixedTotalMeasuredKernel A c β hβ P G z.1.1 z.2.1 z.1.2 z.2.2 := by
    filter_upwards [Lp.coeFn_add S D,hS] with z h₁ h₂
    rw [h₁,Pi.add_apply,h₂]
    rfl
  rw [angularPair_eq_angularL2TestPairing u v U V (S+D) hU hV hSD,
    angularPair_eq_angularL2TestPairing u v U V S hU hV hS, map_add,
    angularL2TestPairing_fixedTotalUnweightedMixedDuhamel A c β hβ P G U V, sub_eq_add_neg]

end QG.Scalar.Scattering
