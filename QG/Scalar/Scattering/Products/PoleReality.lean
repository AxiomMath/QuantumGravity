import QG.Scalar.Scattering.Products.PoleCompression
import QG.Scalar.Scattering.Products.PoleDirection
import QG.Scalar.Scattering.Products.PoleLocalRelation
import QG.Scalar.Scattering.Products.PoleAxisFix
import QG.Scalar.Scattering.Products.PoleSpinAction
import QG.Scalar.Scattering.SoftLimits.Packets.Dilation

/-! Reality of the pole multiplier. At a Lebesgue point use two proper
half-turns reversing that momentum. The same linear relation between a
pure fibre and its two conjugate images holds for the residue. Both
conjugate pairings are symmetric. This does not require a measurable
choice of axial eigenlines. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate
namespace QG.Scalar.Scattering
open ScalarModel Boson QG.Scalar.Binding BindingInternalRotation BindingSourceRotation
open private spatial_inv from QG.Scalar.BlackHoles.Binding.Vacancies.BindingInternalRotation

private def poleReverse (H : VacancySO3) : Space3 ≃ₗᵢ[ℝ] Space3 :=
  (spatial H).symm.trans (LinearIsometryEquiv.neg ℝ)

private def poleReflected (H : VacancySO3) (g : Amp) : Amp :=
  transformAmp (physicalRotationLorentz H) (realMate g)

private theorem poleReflected_valid (H : VacancySO3) {g : Amp} (hg : Amplitude g) :
    Amplitude (poleReflected H g) :=
  transform_valid _ (mate_valid hg)

private theorem poleReflected_ae (H : VacancySO3) {g : Amp} (hg : Amplitude g) :
    poleReflected H g =ᵐ[volume] fun k => poleAnti (spatial H) (g (poleReverse H k)) := by
  let A := physicalRotationLorentz H
  have hA := physicalRotationLorentz_rest H
  let R := (vacancyLorentzRotation A hA).val
  have hR : R = spatial H := physicalRotationLorentz_spatial H
  filter_upwards [R.symm.measurePreserving.quasiMeasurePreserving.ae (mate_valid hg).2,
    Measure.ae_ne (volume : Measure Space3) 0] with k hkm hk
  funext i
  refine (transformAmp_rest A hA (realMate g) hk hkm i).trans ?_
  change poleAnti R (g (-R.symm k)) i = poleAnti (spatial H) (g (poleReverse H k)) i
  rw [hR]
  rfl

private theorem poleAxis_transport (G : VacancySO3) {k : Space3} (hk : k ≠ 0)
    (hG : k = ‖k‖ • spatial G (axis 2)) {v : Fibre} (hv : Screen k v)
    (hp : v sc = 0 ∨ ∀ i j, v (tt i j) = 0) :
    ∃ a b : ℂ, v = a • poleAnti (spatial (G * poleTurnA * G⁻¹)) v +
      b • poleAnti (spatial (G * poleTurnB * G⁻¹)) v := by
  have h : Screen (spatial G (axis 2)) v :=
    screen_of_smul (norm_ne_zero_iff.mpr hk) (hG ▸ hv : Screen (‖k‖ • spatial G (axis 2)) v)
  let w := poleSpin (spatial G⁻¹) v
  have hw : Screen (axis 2) w := by
    have hw' := poleSpin_screen (spatial G⁻¹) h
    rw [spatial_inv, LinearIsometryEquiv.symm_apply_apply] at hw'
    simpa only [w, spatial_inv] using hw'
  have he : poleSpin (spatial G) w = v := by
    rw [show w = poleSpin (spatial G⁻¹) v from rfl, ← poleSpin_mul, mul_inv_cancel, poleSpin_one]
  obtain ⟨a, b, hw'⟩ := poleAxisFix w hw (poleSpin_pure _ hp)
  have hh := congrArg (poleSpin (spatial G)) hw'
  rw [poleSpin_add, poleSpin_smul, poleSpin_smul, ← poleAnti_conj, ← poleAnti_conj, he] at hh
  exact ⟨a, b, hh⟩

private theorem poleAnti_pairing (A B : VacancySO3) (hA : A⁻¹ = A) (hB : B⁻¹ = B)
    (a b : ℂ) (v w : Fibre)
    (hv : v = a • poleAnti (spatial A) v + b • poleAnti (spatial B) v)
    (hw : w = a • poleAnti (spatial A) w + b • poleAnti (spatial B) w) :
    (∑ i, conj (v i) * w i) = ∑ i, conj (w i) * v i := by
  let F (u t : Fibre) := ∑ i, conj (u i) * t i
  have h (u t : Fibre)
      (ht : t = a • poleAnti (spatial A) t + b • poleAnti (spatial B) t) :
      F u t = a * F u (poleAnti (spatial A) t) + b * F u (poleAnti (spatial B) t) := by
    refine (congrArg (F u) ht).trans ?_
    simp only [F, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  refine (h v w hw).trans (Eq.trans ?_ (h w v hv).symm)
  exact congrArg₂ (· + ·) (congrArg (a * ·) (poleAnti_symmetric A hA v w))
    (congrArg (b * ·) (poleAnti_symmetric B hB v w))

variable {c : Constants} {x : Realized c} {p : Packets x} {D : Amp → x.H.E}
    {z : Amp → Amp} (h : PoleCompression p D z)
include h

private theorem PoleCompression.reflected (H : VacancySO3) {g : Amp} (hg : Amplitude g) :
    z (poleReflected H g) =ᵐ[volume] fun k => poleAnti (spatial H) (z g (poleReverse H k)) := by
  have hm : z (realMate g) =ᵐ[volume] realMate (z g) := h.motion .mate _ hg
  have hr := h.motion (.rotate (physicalRotationLorentz H) (physicalRotationLorentz_rest H))
    _ (mate_valid hg)
  exact hr.trans ((FittedEinsteinShearRotation.transform_congr_ae (physicalRotationLorentz H) hm).trans
    (poleReflected_ae H (h.valid _ hg)))

theorem PoleCompression.real : ∀ g, Amplitude g → (pairAmp g (z g)).im = 0 := by
  apply residue_real_of_pure z h.valid h.linear (h.motion .sign)
  intro g hg hp
  have hpure (k : Space3) : g k sc = 0 ∨ ∀ i j, g k (tt i j) = 0 :=
    hp.imp (fun ha => ha k) (fun hb => hb k)
  have hsymm : pairAmp g (z g) = pairAmp (z g) g := by
    apply integral_congr_ae
    filter_upwards [residue_local_relation z h.valid h.multiplier h.linear h.bound g hg,
      hg.2, Measure.ae_ne (volume : Measure Space3) 0] with k hr hs hk
    obtain ⟨G, hG⟩ := exists_poleDirection k hk
    let A := G * poleTurnA * G⁻¹
    let B := G * poleTurnB * G⁻¹
    have hA : poleReverse A k = k := (poleDirection_conjugate G _ hG poleTurnA_axis).2
    have hB : poleReverse B k = k := (poleDirection_conjugate G _ hG poleTurnB_axis).2
    obtain ⟨a, b, hv⟩ := poleAxis_transport G hk hG hs (hpure k)
    have hw := hr _ _ hA hB _ _ (poleAnti_continuous (spatial A)) (poleAnti_continuous (spatial B))
      _ _ (poleReflected_valid A hg) (poleReflected_valid B hg)
      (poleReflected_ae A hg) (poleReflected_ae B hg) (h.reflected A hg) (h.reflected B hg)
      a b hv
    exact poleAnti_pairing A B (by simp [A, poleTurnA_inv, mul_assoc])
      (by simp [B, poleTurnB_inv, mul_assoc]) a b _ _ hv hw
  have hi := congrArg Complex.im ((pair_conj g (z g)).trans hsymm.symm)
  rw [Complex.conj_im] at hi
  exact eq_zero_of_neg_eq hi

end QG.Scalar.Scattering
