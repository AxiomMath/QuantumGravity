import QG.Scalar.Integration.Shapes.RegisteredShapeRawMomentum
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHighRestTransfer

/-! Fixed Fock support through the original frame transform and signed radial read. -/

noncomputable section

open Filter MeasureTheory
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.Null QG.Canonical
open QG.Canonical.BH.IdleLaw (RecoilTransform)
open scoped Classical

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open QG.Scalar.Microscopic.PhysicalOrderedLowResidual (TotalMomentum)
open QG.Scalar.Microscopic.PhysicalPackedCoefficientSynthesis (keyIntegral)
open private supportedSpace supportProjection supportProjection_eq_self recoil_supported
  from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHighRestTransfer
open private guarded from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedCoefficientSynthesis
open private guardedKey_fixed from QG.Scalar.Integration.Shapes.RegisteredShapeRawMomentum

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096

/-- A fixed Fock support test is preserved by the framewise recoil transform. -/
theorem frameFourier_supported {c : Constants} (x : Realized c) (μ : Measure Mat3)
    [IsProbabilityMeasure μ] (T : RecoilTransform x.H) (U : Signal x μ)
    (test : ∀ n, Shell n → Spins n → Prop)
    (h : ∀ᵐ q ∂μ.prod (volume : Measure Four), BodyPlacement.Supported x (U q) test) :
    ∀ᵐ q ∂μ.prod (volume : Measure Four),
      BodyPlacement.Supported x (frameFourier x μ T U q) test := by
  borelize x.H.E
  let L := supportProjection (x := x) test
  let R := frameFourier x μ T U
  have hR : Measurable (⇑R : Mat3 × Four → x.H.E) := (Lp.stronglyMeasurable R).measurable
  have hMeas : MeasurableSet {q | L (R q) = R q} :=
    measurableSet_eq_fun (L.continuous.measurable.comp hR) hR
  have hFixed : ∀ᵐ q ∂μ.prod (volume : Measure Four), L (R q) = R q := by
    apply (Measure.ae_prod_iff_ae_ae hMeas).mpr
    filter_upwards [Measure.ae_ae_of_ae_prod h, frameFourier_section x μ T U] with g hg hSection
    obtain ⟨u, hu, hFourier⟩ := hSection
    have hInput : ∀ᵐ q : Four ∂volume, BodyPlacement.Supported x (u q) test := by
      filter_upwards [hu, hg] with q hq hSupport
      exact hq.symm ▸ hSupport
    filter_upwards [recoil_supported T u test hInput, hFourier] with q hSupport hq
    exact (supportProjection_eq_self test _).mpr (hq.symm ▸ hSupport)
  exact hFixed.mono fun _ hq => (supportProjection_eq_self test _).mp hq

variable {c : Constants} (x : Realized c) {μ : Measure Mat3} [IsProbabilityMeasure μ]
  {s : QG.ScalarModel.BH.IdleLaw.Setting}

/-- The signed radial read stays in the common closed Fock support of its inputs. -/
theorem signedRecoil_supported (p : Packed s) (keys : ∀ j, MemLp (p.key j) 2 volume)
    (R : PartnerFrame.Signs → Signal x μ) (test : ∀ n, Shell n → Spins n → Prop)
    (h : ∀ a, ∀ᵐ q ∂μ.prod (volume : Measure Four), BodyPlacement.Supported x (R a q) test)
    (e : PartnerFrame.Signs) (j : Fin p.n) :
    ∀ᵐ q ∂μ.prod (volume : Measure Space3),
      BodyPlacement.Supported x (signedRecoil x p keys R e j q) test := by
  let L := supportProjection (x := x) test
  have hFixed (b : Bool) := guardedKey_fixed x (s := s) (fun _ => L) (R (e.1,b))
    ((h (e.1,b)).mono fun _ hq => (supportProjection_eq_self test _).mpr hq)
    ((keys j).restrict _)
  filter_upwards [signedRecoil_ae x p keys R, ae_all_iff.mpr hFixed] with q hFormula hq
  apply (supportProjection_eq_self test _).mp
  change L (signedRecoil x p keys R e j q) = signedRecoil x p keys R e j q
  rw [hFormula e j, map_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [map_smul, hq b]

/-- Allowed rest support and the total momentum bound give the exact
residual enclosure after the original guarded signed read. -/
theorem signedRecoil_frameFourier_residual {b : Radius} (price : Body.Calibration b)
    (initial : ℕ) (partnerPrice τ C : ℝ)
    (p : Packed s) (keys : ∀ j, MemLp (p.key j) 2 volume)
    (T : RecoilTransform x.H) (R : PartnerFrame.Signs → Signal x μ)
    (hRest : ∀ a, ∀ᵐ q ∂μ.prod (volume : Measure Four),
      BodyPlacement.Supported x (R a q)
        (fun _ k σ => EmissionRest.Allowed c price s initial partnerPrice τ C k σ))
    (e : PartnerFrame.Signs) (j : Fin p.n)
    (hMomentum : ∀ᵐ q ∂μ.prod (volume : Measure Space3),
      TotalMomentum x s q.2 (signedRecoil x p keys (fun a => frameFourier x μ T (R a)) e j q)) :
    EmissionSpace.Residual x price s μ initial partnerPrice τ C
      ⇑(signedRecoil x p keys (fun a => frameFourier x μ T (R a)) e j) := by
  let V (a : PartnerFrame.Signs) := frameFourier x μ T (R a)
  let test : ∀ n, Shell n → Spins n → Prop :=
    fun _ k σ => EmissionRest.Allowed c price s initial partnerPrice τ C k σ
  have hFourier (a : PartnerFrame.Signs) :=
    frameFourier_supported x μ T (R a) test (hRest a)
  have hSigned := signedRecoil_supported x p keys V test hFourier e j
  refine ⟨Lp.memLp (signedRecoil x p keys V e j), ?_⟩
  filter_upwards [hMomentum, hSigned, signedRecoil_ae x p keys V] with q hM hS hRead
  by_cases hGuard : ‖q.2‖ ≤ r s.1 ^ (3 / 4 : ℝ)
  · intro n
    filter_upwards [hM n, hS n] with k hMk hSk σ hne
    exact ⟨hGuard, hMk σ hne, hSk σ hne⟩
  · have hZero : signedRecoil x p keys V e j q = 0 := by
      rw [hRead e j]
      simp only [keyIntegral, guarded, hGuard, ite_false, smul_zero, integral_zero, Finset.sum_const_zero]
    change BodyPlacement.Supported x (signedRecoil x p keys V e j q) _
    rw [hZero]
    exact (supportedSpace x _).zero_mem

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
