import QG.Scalar.Scattering.LateTime.Waves.LateSlice
import QG.Scalar.Scattering.Radial.RadialSpectator
import QG.Scalar.Scattering.LowerClock.LowerClockLiftLinearity

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel

open private append_swap_volume_preserving append_update_left
  from QG.Scalar.Scattering.Radial.RadialSpectator
open private jac_pos_of_legs from QG.Scalar.Scattering.Radial.OccupationRestWaveLp
open private lowerClock_ordered_smul from QG.Scalar.Scattering.LowerClock.LowerClockLiftLinearity

private theorem lateSlice_ordered {r n : ℕ} {u : Sector (r+n)} (hu : Ordered u)
    (j : Spins n) : ∀ᵐ z : Shell n ∂volume, Ordered (lateSlice u z j) := by
  have hLp : ∀ᵐ z : Shell n ∂volume, ∀ i, MemLp (fun q => lateSlice u z j q i) 2 volume := by
    rw [ae_all_iff]
    intro i
    have hp : MemLp (fun z : Shell n × Shell r => lateSlice u z.1 j z.2 i) 2
        ((volume : Measure (Shell n)).prod volume) :=
      (hu.1 (Fin.append i j)).comp_measurePreserving (append_swap_volume_preserving r n)
    have hm := hp.aestronglyMeasurable
    have hI := (memLp_two_iff_integrable_sq_norm hm).mp hp
    filter_upwards [hm.prodMk_left, hI.prod_right_ae] with z hMeas hInt
    exact (memLp_two_iff_integrable_sq_norm hMeas).mpr hInt
  have hScreen := Measure.ae_ae_of_ae_prod
    ((append_swap_volume_preserving r n).quasiMeasurePreserving.ae hu.2)
  filter_upwards [hLp, hScreen] with z hLp hScreen
  refine ⟨hLp, ?_⟩
  filter_upwards [hScreen] with q hq i l
  simpa only [lateSlice, Fin.append_left, append_update_left] using
    hq (Fin.append i j) (Fin.castAdd n l)

private theorem lateSlice_cartesian_ordered {r n : ℕ} (c : Constants) {u : Sector (r+n)}
    (hu : Ordered (cartesian c u)) (j : Spins n) :
    ∀ᵐ z : Shell n ∂volume, Ordered (cartesian c (lateSlice u z j)) := by
  have hScale := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n))
    (inv_ne_zero c.quantum.ne')
  filter_upwards [hScale.ae (lateSlice_ordered hu j), ae_shell_leg_ne_zero n] with z hz hLeg
  have hJ : (jac c z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (jac_pos_of_legs c hLeg).ne'
  have hEq : cartesian c (lateSlice u z j) =
      (jac c z : ℂ) • lateSlice (cartesian c u) (c.hbar⁻¹ • z) j := by
    funext q i
    have hMomentum : c.hbar • Fin.append q (c.hbar⁻¹ • z) = Fin.append (c.hbar • q) z := by
      funext l
      refine Fin.addCases (fun k => ?_) (fun k => ?_) l
      · simp only [Pi.smul_apply, Fin.append_left]
      · simp only [Pi.smul_apply, Fin.append_right, smul_inv_smul₀ c.quantum.ne']
    have hJac : jac c (Fin.append (c.hbar • q) z) = jac c (c.hbar • q) * jac c z := by
      simp only [jac, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
    simp only [lateSlice, Pi.smul_apply, smul_eq_mul, cartesian, hMomentum, hJac, Complex.ofReal_mul]
    rw [← mul_div_assoc, mul_comm (jac c (c.hbar • q) : ℂ) (jac c z : ℂ),
      mul_div_mul_left _ _ hJ]
  rw [hEq]
  exact lowerClock_ordered_smul _ hz

private def lateSlice_inclusion (r n : ℕ) : Shell r →ₗᵢ[ℝ] Shell (r+n) where
  toLinearMap :=
    { toFun := fun q => Fin.append q 0
      map_add' := by
        intro q q'
        funext l
        refine Fin.addCases (fun k => ?_) (fun k => ?_) l <;> simp
      map_smul' := by
        intro a q
        funext l
        refine Fin.addCases (fun k => ?_) (fun k => ?_) l <;> simp }
  norm_map' q := by
    change ‖Fin.append q (0 : Shell n)‖ = ‖q‖
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro l
      refine Fin.addCases (fun k => ?_) (fun k => ?_) l
      · simpa only [Fin.append_left] using norm_le_pi_norm q k
      · simp only [Fin.append_right, Pi.zero_apply, norm_zero, norm_nonneg]
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro k
      simpa only [Fin.append_left] using
        norm_le_pi_norm (Fin.append q (0 : Shell n)) (Fin.castAdd n k)

private theorem lateSlice_affine {r n : ℕ} (q : Shell r) (z : Shell n) :
    Fin.append q z = lateSlice_inclusion r n q + Fin.append (0 : Shell r) z := by
  change Fin.append q z = Fin.append q (0 : Shell n) + Fin.append (0 : Shell r) z
  funext l
  refine Fin.addCases (fun k => ?_) (fun k => ?_) l <;> simp

private theorem lateSlice_contDiff {r n m : ℕ} {u : Sector (r+n)}
    {z : Shell n} {j : Spins n} {i : Spins r}
    (hu : ContDiff ℝ m (fun p => u p (Fin.append i j))) :
    ContDiff ℝ m (fun q => lateSlice u z j q i) := by
  change ContDiff ℝ m ((fun p => u p (Fin.append i j)) ∘ (fun q => Fin.append q z))
  rw [show (fun q => Fin.append q z) = _ from funext (fun q => lateSlice_affine q z)]
  exact hu.comp ((lateSlice_inclusion r n).contDiff.add contDiff_const)

private theorem lateSlice_jet_le {r n m : ℕ} {u : Sector (r+n)}
    (z : Shell n) (j : Spins n) (i : Spins r) (q : Shell r)
    (hu : ContDiff ℝ m (fun p => u p (Fin.append i j))) :
    ‖iteratedFDeriv ℝ m (fun p => lateSlice u z j p i) q‖ ≤
      ‖iteratedFDeriv ℝ m (fun p => u p (Fin.append i j)) (Fin.append q z)‖ := by
  let L := (lateSlice_inclusion r n).toContinuousLinearMap
  let f (p : Shell (r+n)) := u p (Fin.append i j)
  let v := Fin.append (0 : Shell r) z
  let F := fun p => f (p + v)
  have hF : ContDiff ℝ m F := hu.comp (contDiff_id.add contDiff_const)
  have hEq : (fun p => lateSlice u z j p i) = F ∘ L := by
    funext p
    exact congrArg f (lateSlice_affine p z)
  have hDeriv : iteratedFDeriv ℝ m F (L q) = iteratedFDeriv ℝ m f (Fin.append q z) := by
    rw [show F = (fun p => f (p + v)) from rfl, iteratedFDeriv_comp_add_right, lateSlice_affine q z]
    rfl
  rw [hEq, L.iteratedFDeriv_comp_right hF q le_rfl, hDeriv]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (lateSlice_inclusion r n).norm_toContinuousLinearMap_le)

/-- Slices of a smooth packet family form a smooth active family on the
projected support for almost every fixed spectator momentum. -/
theorem late_slice_smooth {c : Constants} {r n : ℕ} {P : Set (Shell (r+n))}
    {F : Set (Sector (r+n))} (hP : IsCompact P) (hF : SmoothPackets c F P) :
    ∃ G : Set (Sector r),
      SmoothPackets c G ((fun q : Shell (r+n) => fun i => q (Fin.castAdd n i)) '' P) ∧
      ∀ u ∈ F, ∀ᵐ z : Shell n ∂volume, ∀ j : Spins n, lateSlice u z j ∈ G := by
  let Q := (fun q : Shell (r+n) => fun i => q (Fin.castAdd n i)) '' P
  let G : Set (Sector r) := {v | ∃ u ∈ F, ∃ (z : Shell n) (j : Spins n),
    v = lateSlice u z j ∧ supported Q v ∧ Ordered (cartesian c v)}
  have hQ : IsCompact Q := hP.image (continuous_pi fun i => continuous_apply (Fin.castAdd n i))
  have hSliceSupport (u : Sector (r+n)) (hu : u ∈ F) (z : Shell n)
      (hz : ∀ᵐ q : Shell r ∂volume, Fin.append q z ∉ P → u (Fin.append q z) = 0)
      (j : Spins n) : ∀ q ∉ Q, lateSlice u z j q = 0 := by
    intro q hq
    funext i
    have hAe : (fun k => lateSlice u z j k i) =ᵐ[(volume : Measure (Shell r)).restrict Qᶜ]
        fun _ => 0 := by
      apply (ae_restrict_iff' hQ.isClosed.isOpen_compl.measurableSet).2
      filter_upwards [hz] with k hk hNot
      have hNotP : Fin.append k z ∉ P := by
        intro hMem
        apply hNot
        refine ⟨Fin.append k z, hMem, ?_⟩
        funext l
        simp only [Fin.append_left]
      exact congrFun (hk hNotP) (Fin.append i j)
    have hCont := (lateSlice_contDiff (z := z) ((hF.1 u hu).2.2 (Fin.append i j) 0)).continuous
    exact Measure.eqOn_open_of_ae_eq hAe hQ.isClosed.isOpen_compl hCont.continuousOn continuousOn_const hq
  refine ⟨G, ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨u, hu, z, j, rfl, hSup, hOrd⟩
    exact ⟨hSup, hOrd, fun i m => lateSlice_contDiff ((hF.1 u hu).2.2 (Fin.append i j) m)⟩
  · intro m
    obtain ⟨B, hB⟩ := hF.2 m
    refine ⟨B, ?_⟩
    rintro _ ⟨u, hu, z, j, rfl, _, _⟩ i q
    exact (lateSlice_jet_le z j i q ((hF.1 u hu).2.2 (Fin.append i j) m)).trans
      (hB u hu (Fin.append i j) (Fin.append q z))
  · intro u hu
    have hSup := Measure.ae_ae_of_ae_prod
      ((append_swap_volume_preserving r n).quasiMeasurePreserving.ae (hF.1 u hu).1.2)
    apply ae_all_iff.mpr
    intro j
    filter_upwards [hSup, lateSlice_ordered (hF.1 u hu).1.1 j,
      lateSlice_cartesian_ordered c (hF.1 u hu).2.1 j] with z hSup hOrd hCart
    exact ⟨u, hu, z, j, rfl, ⟨hOrd, Eventually.of_forall (hSliceSupport u hu z hSup j)⟩, hCart⟩

end QG.Scalar.Scattering
