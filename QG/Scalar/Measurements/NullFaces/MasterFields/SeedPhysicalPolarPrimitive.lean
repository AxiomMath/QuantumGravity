import QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiAmplitudes
import QG.Scalar.Measurements.NullFaces.Charts.SeedPolarMomentumDerivative
import QG.Scalar.Measurements.NullFaces.Charts.FaceSignedChartJet

/-! The triangular momentum primitive, normalized before division by radius. -/

noncomputable section

open Set Filter MeasureTheory Matrix QG.ScalarModel QG.Canonical.Null
open QG.ScalarModel.Null (Completion Param Seed Duo polarA)
open scoped Topology ContDiff Interval Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private extend_radial_interval from QG.Scalar.Measurements.NullFaces.Charts.FaceSignedChartJet
open private seedUpper_sliceSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi

set_option autoImplicit false
set_option maxHeartbeats 1100000

def seedTraceRadiusMean (k : ℕ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  flatFaceRayMean k (fun p => f p.1.2) ((0,r),0)

private theorem seedTraceRadiusMean_smooth {S : Set ℝ} (hS : IsOpen S)
    (hConv : Convex ℝ S) (h₀ : 0 ∈ S) {f : ℝ → ℝ} {m k : ℕ}
    (hf : ContDiffOn ℝ m f S) : ContDiffOn ℝ m (seedTraceRadiusMean k f) S := by
  have hs : ContDiffOn ℝ m (fun p : FlatFaceRayPoint => f p.1.2)
      (seedAxis_region univ S) :=
    hf.comp contDiffOn_fst.snd (fun _ hp => hp.1.2)
  let i (r : ℝ) : FlatFaceRayPoint := ((0,r),0)
  have hi : ContDiffOn ℝ m i S := (contDiffOn_const.prodMk contDiffOn_id).prodMk contDiffOn_const
  exact (seedAxis_mean_smooth isOpen_univ hS hConv h₀ (k := k) hs).comp hi
    (fun _ h => ⟨⟨mem_univ _,h⟩,mem_univ _⟩)

private theorem seedTraceRadiusMean_deriv {S : Set ℝ} (hS : IsOpen S)
    (hConv : Convex ℝ S) (h₀ : 0 ∈ S) {f : ℝ → ℝ} {k : ℕ}
    (hf : ContinuousOn f S) {r : ℝ} (hr : r ∈ S) :
    HasDerivAt (fun s => s^(k+1) * seedTraceRadiusMean k f s) (r^k * f r) r := by
  have hs : ContinuousOn (fun p : FlatFaceRayPoint => f p.1.2) (seedAxis_region univ S) :=
    hf.comp continuous_fst.snd.continuousOn (fun _ hp => hp.1.2)
  simpa only [seedTraceRadiusMean,smul_eq_mul] using
    seedBondi_mean_radial (U := univ) hS hConv h₀ (k := k) hs (u := 0)
      (n := (0 : Space3)) (mem_univ _) hr

private theorem seedTraceRadiusMean_local {f : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    {m k : ℕ} (hf : ∀ s ∈ Icc 0 r, ContDiffAt ℝ m f s) :
    ContDiffAt ℝ m (seedTraceRadiusMean k f) r ∧
    HasDerivAt (fun s => s^(k+1) * seedTraceRadiusMean k f s) (r^k * f r) r := by
  let U : Set ℝ := {s | ContDiffAt ℝ m f s}
  have hU : IsOpen U := isOpen_iff_mem_nhds.mpr fun _ hs =>
    (show ContDiffAt ℝ m f _ from hs).eventually (by simp)
  obtain ⟨I,hI,hConv,hIn,hSub⟩ := extend_radial_interval hr hU hf
  have h₀ : 0 ∈ I := hIn ⟨le_rfl,hr⟩
  have hᵣ : r ∈ I := hIn ⟨hr,le_rfl⟩
  have hF : ContDiffOn ℝ m f I := by
    intro s hs
    have h : ContDiffAt ℝ m f s := hSub hs
    exact h.contDiffWithinAt
  exact ⟨(seedTraceRadiusMean_smooth hI hConv h₀ hF).contDiffAt (hI.mem_nhds hᵣ),
    seedTraceRadiusMean_deriv hI hConv h₀ hF.continuousOn hᵣ⟩

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ}

def seedPolarFirstForce (D : Diamond e b z) (a : ℝ) (Y : ℝ → Duo) (r : ℝ) : ℝ :=
  2 * polarA c a * deriv Y r 0 + a * r * φr D r * deriv Y r 1

def seedPolarFirstCore (D : Diamond e b z) (a : ℝ) (Y : ℝ → Duo) : ℝ → ℝ :=
  seedTraceRadiusMean 1 (seedPolarFirstForce D a Y)

def seedPolarSecondForce (D : Diamond e b z) (a : ℝ) (Y : ℝ → Duo) (r : ℝ) : ℝ :=
  2 * r * φu D r * deriv Y r 1 - D.k (0,r) * seedPolarFirstCore D a Y r

def seedPolarMomentum (D : Diamond e b z) (a : ℝ) (Y : ℝ → Duo) (r : ℝ) : Duo :=
  ![r^2 * seedPolarFirstCore D a Y r, r * seedTraceRadiusMean 0 (seedPolarSecondForce D a Y) r]

private theorem seedPhysicalPolar_rhs (D : Diamond e b z) (a r : ℝ)
    (Y : ℝ → Duo) (hr : r ≠ 0) :
    (2:ℝ) • (polarB D a r).transpose.mulVec (deriv Y r) -
      (polarJ D r).transpose.mulVec (seedPolarMomentum D a Y r) =
    ![r * seedPolarFirstForce D a Y r, seedPolarSecondForce D a Y r] := by
  ext i
  fin_cases i
  · simp [polarB,polarC,polarG,polarJ,
      seedPolarFirstForce]
    ring
  · simp [polarB,polarC,polarG,polarJ,
      seedPolarMomentum,seedPolarSecondForce]
    field_simp [hr]

/-- The first momentum component retains a smooth coefficient after division
by the squared radius. The signed germs of both components extend at the
vertex and at the marked rim. -/
theorem SeedDiamondRawInputs.physicalPolarMomentum
    (P : SeedDiamondRawInputs e z τ b) {χ : Test} {θ : Param}
    (hχ : Completion χ) (hz : Seed c χ θ z) (a : ℝ) (Y : ℝ → Duo)
    (hY : ∀ r ∈ Icc 0 P.rim, ∀ m : ℕ, ContDiffAt ℝ m Y r) :
    let D := P.realize hχ hz
    let N := seedPolarMomentum D a Y
    (∀ r ∈ Icc 0 P.rim, ∀ m : ℕ, ContDiffAt ℝ m (seedPolarFirstCore D a Y) r) ∧
    (∀ r ∈ Icc 0 P.rim, ∀ m : ℕ, ContDiffAt ℝ m N r) ∧
    N 0 = 0 ∧ ContinuousWithinAt N (Ici 0) 0 ∧
    ∀ r ∈ Ioc 0 D.rim,
      HasDerivAt N ((2:ℝ) • (polarB D a r).transpose.mulVec (deriv Y r) -
        (polarJ D r).transpose.mulVec (N r)) r := by
  intro D N
  obtain ⟨hU,hR⟩ := seedUpper_sliceSmooth (P.open_u.prod P.open_s) P.fields.smooth.2.2
  have hRow (r : ℝ) (hr : r ∈ Icc 0 P.rim) : ((0 : ℝ),r) ∈ P.U ×ˢ P.S :=
    ⟨P.zero_u,P.arc hr⟩
  have hφr (r : ℝ) (hr : r ∈ Icc 0 P.rim) (m : ℕ) : ContDiffAt ℝ m (φr D) r :=
    ((contDiffOn_infty.mp hR m).contDiffAt ((P.open_u.prod P.open_s).mem_nhds (hRow r hr))).comp r
      (contDiffAt_const.prodMk contDiffAt_id)
  have hφu (r : ℝ) (hr : r ∈ Icc 0 P.rim) (m : ℕ) : ContDiffAt ℝ m (φu D) r :=
    ((contDiffOn_infty.mp hU m).contDiffAt ((P.open_u.prod P.open_s).mem_nhds (hRow r hr))).comp r
      (contDiffAt_const.prodMk contDiffAt_id)
  have hk (r : ℝ) (hr : r ∈ Icc 0 P.rim) (m : ℕ) :
      ContDiffAt ℝ m (fun r => D.k (0,r)) r :=
    ((contDiffOn_infty.mp P.fields.smooth.1 m).contDiffAt ((P.open_u.prod P.open_s).mem_nhds (hRow r hr))).comp r
      (contDiffAt_const.prodMk contDiffAt_id)
  have hDY (r : ℝ) (hr : r ∈ Icc 0 P.rim) (m : ℕ) (i : Fin 2) :
      ContDiffAt ℝ m (fun r => deriv Y r i) r :=
    contDiffAt_pi.mp (((hY r hr (m+1)).fderiv_right (by norm_cast)).clm_apply contDiffAt_const) i
  have hG (r : ℝ) (hr : r ∈ Icc 0 P.rim) (m : ℕ) :
      ContDiffAt ℝ m (seedPolarFirstForce D a Y) r :=
    (contDiffAt_const.mul (hDY r hr m 0)).add
      (((contDiffAt_const.mul contDiffAt_id).mul (hφr r hr m)).mul (hDY r hr m 1))
  have hFirst (r : ℝ) (hr : r ∈ Icc 0 P.rim) (m : ℕ) :=
    seedTraceRadiusMean_local (k := 1) (m := m) hr.1
      (fun s hs => hG s ⟨hs.1,hs.2.trans hr.2⟩ m)
  have hF (r : ℝ) (hr : r ∈ Icc 0 P.rim) (m : ℕ) :
      ContDiffAt ℝ m (seedPolarSecondForce D a Y) r :=
    (((contDiffAt_const.mul contDiffAt_id).mul (hφu r hr m)).mul (hDY r hr m 1)).sub
      ((hk r hr m).mul (hFirst r hr m).1)
  have hSecond (r : ℝ) (hr : r ∈ Icc 0 P.rim) (m : ℕ) :=
    seedTraceRadiusMean_local (k := 0) (m := m) hr.1
      (fun s hs => hF s ⟨hs.1,hs.2.trans hr.2⟩ m)
  have hN (r : ℝ) (hr : r ∈ Icc 0 P.rim) (m : ℕ) : ContDiffAt ℝ m N r := by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact (contDiffAt_id.pow 2).mul (hFirst r hr m).1
    · exact contDiffAt_id.mul (hSecond r hr m).1
  refine ⟨fun r hr m => (hFirst r hr m).1,hN,by simp [N,seedPolarMomentum],?_ ,?_⟩
  · exact (hN 0 ⟨le_rfl,P.rim_pos.le⟩ 0).continuousAt.continuousWithinAt
  intro r hr
  have hrC : r ∈ Icc 0 P.rim := Ioc_subset_Icc_self hr
  rw [show N r = seedPolarMomentum D a Y r from rfl,seedPhysicalPolar_rhs D a r Y hr.1.ne']
  apply hasDerivAt_pi.mpr
  rw [Fin.forall_fin_two]
  constructor
  · change HasDerivAt (fun s => s^2 * seedPolarFirstCore D a Y s)
      (r * seedPolarFirstForce D a Y r) r
    simpa only [seedPolarFirstCore,show (1 : ℕ)+1 = 2 from rfl,pow_one] using (hFirst r hrC 0).2
  · change HasDerivAt (fun s => s * seedTraceRadiusMean 0 (seedPolarSecondForce D a Y) s)
      (seedPolarSecondForce D a Y r) r
    simpa only [pow_zero,one_mul,Nat.zero_add,pow_one] using (hSecond r hrC 0).2

end QG.Scalar.Laboratory
