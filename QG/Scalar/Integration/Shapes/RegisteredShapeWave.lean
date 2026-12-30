import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonCopyShapes
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedCoefficientSynthesis

/-! Square integrability and placement of the original signed slot waves. -/

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.PolygonView
open scoped Classical ComplexConjugate

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open private shape_memLp tensor_memLp from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedCoefficientSynthesis

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

set_option autoImplicit false

variable {s : ScalarModel.BH.IdleLaw.Setting} {μ : Measure Mat3} {shape : Shape41 → Order}
  {A : Chart s μ shape} {p : Packed s}

private theorem slotWave_memLp (M : Shapes A p) (d : Mesh s) (z : Slot)
    (e : PartnerFrame.Signs) (j : Fin p.n) (hk : MemLp (p.key j) 2 volume) :
    MemLp (fun y : ℝ × Shape41 => EmissionRadial.slotWave M d z e j y.1 y.2)
      2 (volume.prod volume) := by
  cases z with
  | resident a n l =>
    change MemLp (fun y : ℝ × Shape41 =>
      ∑ k, ∑ i, waveGram (p.v k i) (p.key j) * p.pulse k y.1 * M.live a e k i y.2)
      2 (volume.prod volume)
    refine memLp_finsetSum Finset.univ fun k _ => memLp_finsetSum Finset.univ fun i _ => ?_
    have hp := (p.middle k).1.1
    have hPulse : MemLp (p.pulse k) 2 volume :=
      (hp.1 0).continuous.memLp_of_hasCompactSupport hp.2.1
    have hLive := M.liveLaw a e k i
    have hShape := shape_memLp (hLive.1 0).continuous hLive.2.2.1
    have h := tensor_memLp (hPulse.const_smul (waveGram (p.v k i) (p.key j))) hShape
    exact h.ae_eq (ae_of_all _ fun y => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  | departed a t =>
    have hSpent := M.spentLaw a e t
    have hShape := shape_memLp (hSpent.1 0).continuous hSpent.2.2.1
    have hPhase : Continuous (clockLeave d t) := by
      unfold clockLeave cis
      fun_prop
    have hRad : MemLp (fun ζ => clockLeave d t ζ * p.key j ζ) 2 volume := by
      apply hk.congr_norm (hPhase.aestronglyMeasurable.mul hk.aestronglyMeasurable)
      exact ae_of_all _ fun ζ => by
        change ‖p.key j ζ‖ = ‖clockLeave d t ζ * p.key j ζ‖
        rw [norm_mul, show ‖clockLeave d t ζ‖ = 1 from Complex.norm_exp_I_mul_ofReal _, one_mul]
    exact (tensor_memLp hRad hShape).ae_eq
      (ae_of_all _ fun y => by simp only [EmissionRadial.slotWave, smul_eq_mul]; ring)

private theorem signed_reverse (M : Shapes A p) (d : Mesh s) (z : Slot)
    (e : PartnerFrame.Signs) (j : Fin p.n) (ζ : ℝ) (y : Shape41) :
    EmissionSpace.signed M d z e j true ζ y =
      conj (EmissionRadial.slotWave M d z (flipSpatial e) j ζ y) := by
  change conj (EmissionRadial.slotWave M d z e j ζ (A.mirror y)) = _
  rw [QG.Scalar.Microscopic.PhysicalPolygonCopyShapes.slotWave_mirror]

/-- The signed slot wave of any packed chart and mesh is square integrable. -/
theorem signed_memLp (M : Shapes A p) (d : Mesh s) (z : Slot)
    (e : PartnerFrame.Signs) (j : Fin p.n) (rev : Bool)
    (hk : MemLp (p.key j) 2 volume) :
    MemLp (fun y : ℝ × Shape41 => EmissionSpace.signed M d z e j rev y.1 y.2)
      2 (volume.prod volume) := by
  cases rev
  · exact slotWave_memLp M d z e j hk
  · have h := slotWave_memLp M d z (flipSpatial e) j hk
    have hc : MemLp
        (fun y : ℝ × Shape41 => conj (EmissionRadial.slotWave M d z (flipSpatial e) j y.1 y.2))
        2 (volume.prod volume) := by
      apply h.congr_norm (Complex.continuous_conj.comp_aestronglyMeasurable h.aestronglyMeasurable)
      exact ae_of_all _ fun _ => (Complex.norm_conj _).symm
    exact hc.ae_eq (ae_of_all _ fun y => (signed_reverse M d z e j y.1 y.2).symm)

private theorem slotWave_fibre (M : Shapes A p) (d : Mesh s) (z : Slot)
    (e : PartnerFrame.Signs) (j : Fin p.n) (ζ : ℝ) (y : Shape41)
    (hk : ζ ∉ Icc (reserve s / 2) (2 * reserve s) → p.key j ζ = 0)
    (hn : EmissionRadial.slotWave M d z e j ζ y ≠ 0) :
    A.armAt y = arm z ∧ A.hasCoordinates y ζ := by
  cases z with
  | resident a n l =>
    obtain ⟨k, i, hp, hs⟩ : ∃ k i, p.pulse k ζ ≠ 0 ∧ M.live a e k i y ≠ 0 := by
      by_contra! h
      apply hn
      unfold EmissionRadial.slotWave Shapes.liveWave
      apply Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun i _ => ?_
      by_cases hp : p.pulse k ζ = 0
      · rw [hp, mul_zero, zero_mul]
      · rw [h k i hp, mul_zero]
    obtain ⟨ha, _, _, hcoords⟩ := (M.liveLaw a e k i).2.2.2.1 y (subset_tsupport _ hs)
    exact ⟨ha, hcoords ζ (subset_tsupport _ hp)⟩
  | departed a t =>
    have hBand : ζ ∈ Icc (reserve s / 2) (2 * reserve s) := by
      by_contra h
      exact hn (by simp only [EmissionRadial.slotWave, hk h, mul_zero, zero_mul])
    have hs : M.spent a e t y ≠ 0 := fun h =>
      hn (by simp only [EmissionRadial.slotWave, h, mul_zero])
    obtain ⟨ha, _, _, hcoords⟩ := (M.spentLaw a e t).2.2.2 y (subset_tsupport _ hs)
    exact ⟨ha, hcoords ζ hBand⟩

/-- Almost everywhere a nonzero signed slot wave lies on its original arm
and has the full chart coordinates at its energy. -/
theorem signed_fibre (M : Shapes A p) (d : Mesh s) (z : Slot)
    (e : PartnerFrame.Signs) (j : Fin p.n) (rev : Bool)
    (hk : ∀ᵐ ζ ∂(volume : Measure ℝ), ζ ∉ Icc (reserve s / 2) (2 * reserve s) →
      p.key j ζ = 0) :
    ∀ᵐ y : ℝ × Shape41 ∂volume.prod volume,
      EmissionSpace.signed M d z e j rev y.1 y.2 ≠ 0 →
        A.armAt y.2 = arm z ∧ A.hasCoordinates y.2 y.1 := by
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := (volume : Measure Shape41))).ae hk]
    with y hy
  intro hn
  cases rev
  · exact slotWave_fibre M d z e j y.1 y.2 hy hn
  · apply slotWave_fibre M d z (flipSpatial e) j y.1 y.2 hy
    rw [signed_reverse] at hn
    exact fun hz => hn (by simp [hz])

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
