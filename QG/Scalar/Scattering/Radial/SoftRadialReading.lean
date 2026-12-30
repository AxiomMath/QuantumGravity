import QG.Scalar.Scattering.Radial.SoftRadialDual
import QG.Scalar.Scattering.Radial.SoftRadialFrom
import QG.Scalar.Scattering.SoftLimits.Packets.SoftEnlargedEntry

/-! Exact rescaling of the physical left-order error. Its support can
exceed the observation band by a full radial step of width one. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Canonical.RadialForms

open private labTimedSector_contraction from QG.Scalar.Scattering.Radial.RadialTimedActiveEntry
open private cis_add_radial from QG.Scalar.Scattering.Radial.RadialScalarWaves
open private physical_eq_of_cartesian_eq from QG.Scalar.Scattering.Radial.RadialMotionActive
open private labTimedSector_rescale from QG.Scalar.Scattering.Radial.FastRadialRescale

variable {c : Constants} {x : Realized c} {a w : ℝ} {v : Sector 3}

/-- Cancel the common free phase in the actual conserved entry, retaining readability. -/
theorem softLab_entry (p : Packets x) {s : ℕ} (hs : 2 ≤ s) {B : KernelRS 2 s}
    {t : ℝ} {u : Sector 2} {y : Sector s} (h : readable p B (labTimedSector t u) y) :
    readable p B u (labTimedSector (-t) y) ∧
      entry p B (labTimedSector t u) y = entry p B u (labTimedSector (-t) y) := by
  have he : labTimedSector t (labTimedSector (-t) y) = y := by
    funext q i
    rw [labTimedSector,labTimedSector,← mul_assoc,cis_add_radial,neg_mul,neg_neg,neg_add_cancel]
    simp [cis]
  have heq : contraction B (labTimedSector t u) y =ᵐ[p.measure 2 s]
      contraction B u (labTimedSector (-t) y) := by
    filter_upwards [(p.coarea 2 s le_rfl hs).1] with q hq
    simpa only [he] using labTimedSector_contraction t B u (labTimedSector (-t) y) q hq.2.2
  exact ⟨Integrable.congr h heq,integral_congr_ae heq⟩

private theorem softZoom_residual (ϑ : Cutoff) (hw : WidthValid (some w)) (ha : 0 < a)
    (hv : Ordered (cartesian c v)) (t : ℝ) (σ : ℂ) (g : Sector 3) :
    softRead (labTimedSector (-t)
      (timedActiveRadialResidual ϑ (some w) t σ (softPacket a v))) (softPacket a g) =
    softRead (labTimedSector (-(a*t))
      (timedActiveRadialResidual ϑ (some w) (a*t) σ (softZoom a v))) (softZoom a g) := by
  have he := physical_eq_of_cartesian_eq (timedActiveRadialResidual_rescale c ϑ hw ha
    (by decide : 2 ≤ 3) (softZoom_ordered c ha hv) t σ)
  rw [softZoom_rescale ha] at he
  rw [← softZoom_read ha,← mul_neg,← labTimedSector_rescale ha]
  apply integral_congr_ae
  filter_upwards [he] with q hq
  simp only [labTimedSector,hq]

/-- After division, the physical PV error pairs a bounded zoomed
residual against the angular image in exactly the same chart. -/
theorem softRadial_reading (p : Packets x) (ϑ : Cutoff) (hw : WidthValid (some w))
    (ha : 0 < a) {B : KernelRS 2 3} {P : Set (Shell 2)} {Q S : Set (Shell 3)}
    (h : ∀ k ∈ S, total (firstTwo k) ∈ futureCone)
    (he : ∀ s : ℝ, |s| ≤ 1 → ∀ k ∈ Q, softRadialImage a s k ∈ S)
    (hB : ∀ i j, Measurable (fun z : Shell 2 × Shell 3 => B z.1 z.2 i j))
    {C M : ℝ} (hC : 0 ≤ C) (hb : SoftAngularBound P S C a (softScaledBlock B a))
    {u : Sector 2} (hu : SoftAngularInput P M u)
    (hv : ∀ k ∉ Q, ∀ j, v k j = 0) (ho : Ordered (cartesian c v))
    (t : ℝ) (σ : ℂ)
    (hi : readable p B (labTimedSector t (rescalePacket a u))
      (timedActiveRadialResidual ϑ (some w) t σ (softPacket a v))) :
    entry p B (labTimedSector t (rescalePacket a u))
      (timedActiveRadialResidual ϑ (some w) t σ (softPacket a v)) / ((a^3 : ℝ) : ℂ) =
      softRead (labTimedSector (-(a*t))
        (timedActiveRadialResidual ϑ (some w) (a*t) σ (softZoom a v)))
        (softZoom a (S.indicator (softAngularImage (softScaledBlock B a) a u))) / 3 := by
  have hw' : 0 < w ∧ w ≤ 1 := hw
  let Y := timedActiveRadialResidual ϑ (some w) t σ (softPacket a v)
  have hy : ∀ᵐ q ∂volume, q ∉ (fun k : Shell 3 => ![a • k 0,a • k 1,a^6 • k 2]) '' S →
      ∀ j, labTimedSector (-t) Y q j = 0 := by
    filter_upwards [ae_shell_massShell c (by decide : 2 ≤ 3)] with q hq hout j
    by_contra hne
    have hj : Y q j ≠ 0 := right_ne_zero_of_mul hne
    obtain ⟨k,hk,s,hs,hq'⟩ :=
      (SoftRadialFrom.residual ϑ hw'.1 t σ _).triple ha hv hq hj
    exact hout ⟨_,he s (hs.trans hw'.2) k hk,hq'.symm⟩
  obtain ⟨hi',he'⟩ := softLab_entry p (by decide) hi
  rw [he',softEnlarged_entry p ha h hB hC hb hu _ hy hi',softZoom_residual ϑ hw ha ho]

end QG.Scalar.Scattering
