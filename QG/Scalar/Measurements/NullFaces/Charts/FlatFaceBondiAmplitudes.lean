import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiRadial
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! The common, angle-dependent flat radial Bondi displacement. -/

noncomputable section

open Filter Set QG.ScalarModel
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open QG.Scalar.Geometry.Gauge (coordinate coordinate_apply)

set_option autoImplicit false
set_option maxHeartbeats 1000000

def flatFaceScreen (n w : Space3) : Space3 := w - ⟪n,w⟫_ℝ • n

def flatFaceRayNull (n : Space3) : Four := (-1,n)

def flatFaceRayScreen (n w : Space3) : Four := (0,flatFaceScreen n w)

def flatFaceAngularD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : FlatFaceRayPoint → E) (p : FlatFaceRayPoint) (i : Axis) : E :=
  fderiv ℝ f p (0,flatFaceScreen p.2 (axis i))

private theorem flatFaceScreen_smooth (w : Space3) {m : ℕ} :
    ContDiff ℝ m (fun n => flatFaceScreen n w) :=
  contDiff_const.sub ((contDiff_id.inner ℝ contDiff_const).smul contDiff_id)

private theorem flatFaceMetricPair_smooth {I : Set ℝ} {m : ℕ}
    {K : FlatFaceRayPoint → Tensor} {v w : FlatFaceRayPoint → Four}
    (hK : ContDiffOn ℝ m K (flatFaceRayRegion I))
    (hv : ContDiffOn ℝ m v (flatFaceRayRegion I))
    (hw : ContDiffOn ℝ m w (flatFaceRayRegion I)) :
    ContDiffOn ℝ m (fun p => metricPair (K p) (v p) (w p)) (flatFaceRayRegion I) := by
  let e : Tensor ≃L[ℝ] (Index → Index → ℝ) :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv.symm
  have hE (i j : Index) : ContDiffOn ℝ m (fun p => K p i j) (flatFaceRayRegion I) :=
    contDiffOn_pi.mp (contDiffOn_pi.mp (e.contDiff.comp_contDiffOn hK) i) j
  have hCoord {f : FlatFaceRayPoint → Four} (hf : ContDiffOn ℝ m f (flatFaceRayRegion I))
      (i : Index) : ContDiffOn ℝ m (fun p => at4 (f p) i) (flatFaceRayRegion I) :=
    by simpa only [Function.comp_def, coordinate_apply] using
      (coordinate i).contDiff.comp_contDiffOn hf
  unfold metricPair
  exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    ((hE i j).mul (hCoord hv i)).mul (hCoord hw j)

theorem flatFaceAngularD_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} (hI : IsOpen I) {m : ℕ} {f : FlatFaceRayPoint → E}
    (hf : ContDiffOn ℝ (m+1 : ℕ) f (flatFaceRayRegion I)) (i : Axis) :
    ContDiffOn ℝ m (fun p => flatFaceAngularD f p i) (flatFaceRayRegion I) :=
  (hf.fderiv_of_isOpen (flatFaceRayRegion_isOpen hI) (by norm_cast)).clm_apply
    (contDiffOn_const.prodMk ((flatFaceScreen_smooth (axis i)).comp contDiff_snd).contDiffOn)

/-- The transverse shift is (r^3) times this normalized primitive. -/
def flatFaceBondiAlphaCore (K : FlatFaceRayPoint → Tensor) : FlatFaceRayPoint → ℝ :=
  flatFaceRayMean 2 fun p => metricPair (K p) (flatFaceRayNull p.2) (flatFaceRayNull p.2)/2

/-- The angular source contains the angular derivative of the transverse
shift, with its (r^3) factor removed, and the mixed metric row. -/
def flatFaceBondiAngularForce (K : FlatFaceRayPoint → Tensor) (p : FlatFaceRayPoint) : Space3 :=
  WithLp.toLp 2 fun i =>
    flatFaceAngularD (flatFaceBondiAlphaCore K) p i -
      metricPair (K p) (flatFaceRayNull p.2) (flatFaceRayScreen p.2 (axis i))

/-- The angular shift is (r^2) times this normalized primitive. -/
def flatFaceBondiAngularCore (K : FlatFaceRayPoint → Tensor) : FlatFaceRayPoint → Space3 :=
  flatFaceRayMean 1 (flatFaceBondiAngularForce K)

def flatFaceRayTrace (K : FlatFaceRayPoint → Tensor) (p : FlatFaceRayPoint) : ℝ :=
  ∑ i : Axis, metricPair (K p) (flatFaceRayScreen p.2 (axis i)) (flatFaceRayScreen p.2 (axis i))

def flatFaceRayDivergence (Y : FlatFaceRayPoint → Space3) (p : FlatFaceRayPoint) : ℝ :=
  ∑ i : Axis, ⟪flatFaceScreen p.2 (axis i),flatFaceAngularD Y p i⟫_ℝ

/-- The area reset is (r^3) times this algebraic expression. -/
def flatFaceBondiBetaCore (K : FlatFaceRayPoint → Tensor) (p : FlatFaceRayPoint) : ℝ :=
  -(flatFaceRayTrace K p+2*flatFaceRayDivergence (flatFaceBondiAngularCore K) p)/4

/-- The ray displacement represented in the regular Cartesian frame,
with its common cubic factor removed. -/
def flatFaceBondiShiftCore (K : FlatFaceRayPoint → Tensor) (p : FlatFaceRayPoint) : Four :=
  (-flatFaceBondiAlphaCore K p-flatFaceBondiBetaCore K p,
    flatFaceBondiBetaCore K p • p.2 + flatFaceBondiAngularCore K p)

private theorem flatFaceBondiAlphaCore_smooth {I : Set ℝ} (hI : IsOpen I) (hc : Convex ℝ I)
    {m : ℕ} {K : FlatFaceRayPoint → Tensor} (hK : ContDiffOn ℝ m K (flatFaceRayRegion I)) :
    ContDiffOn ℝ m (flatFaceBondiAlphaCore K) (flatFaceRayRegion I) := by
  have hn : ContDiffOn ℝ m (fun p : FlatFaceRayPoint => flatFaceRayNull p.2)
      (flatFaceRayRegion I) := contDiffOn_const.prodMk contDiffOn_snd
  exact flatFaceRayMean_smooth hI hc ((flatFaceMetricPair_smooth hK hn hn).div_const 2)

private theorem flatFaceRayScreen_smooth (i : Axis) {m : ℕ} :
    ContDiff ℝ m (fun p : FlatFaceRayPoint => flatFaceRayScreen p.2 (axis i)) :=
  contDiff_const.prodMk ((flatFaceScreen_smooth (axis i)).comp contDiff_snd)

private theorem flatFaceBondiAngularForce_smooth {I : Set ℝ} (hI : IsOpen I) (hc : Convex ℝ I)
    {m : ℕ} {K : FlatFaceRayPoint → Tensor} (hK : ContDiffOn ℝ (m+1 : ℕ) K (flatFaceRayRegion I)) :
    ContDiffOn ℝ m (flatFaceBondiAngularForce K) (flatFaceRayRegion I) := by
  apply (contDiffOn_piLp 2).mpr
  intro i
  exact (flatFaceAngularD_smooth hI (flatFaceBondiAlphaCore_smooth hI hc hK) i).sub
    (flatFaceMetricPair_smooth (hK.of_le (by norm_cast; omega))
      (contDiffOn_const.prodMk contDiffOn_snd) (flatFaceRayScreen_smooth i).contDiffOn)

private theorem flatFaceBondiAngularCore_smooth {I : Set ℝ} (hI : IsOpen I) (hc : Convex ℝ I)
    {m : ℕ} {K : FlatFaceRayPoint → Tensor} (hK : ContDiffOn ℝ (m+1 : ℕ) K (flatFaceRayRegion I)) :
    ContDiffOn ℝ m (flatFaceBondiAngularCore K) (flatFaceRayRegion I) :=
  flatFaceRayMean_smooth hI hc (flatFaceBondiAngularForce_smooth hI hc hK)

theorem flatFaceBondiShiftCore_smooth {I : Set ℝ} (hI : IsOpen I) (hc : Convex ℝ I)
    {m : ℕ} {K : FlatFaceRayPoint → Tensor} (hK : ContDiffOn ℝ (m+2 : ℕ) K (flatFaceRayRegion I)) :
    ContDiffOn ℝ m (flatFaceBondiShiftCore K) (flatFaceRayRegion I) := by
  have hK₀ := hK.of_le (show (m : ℕ∞ω) ≤ (↑(m+2) : ℕ∞ω) by norm_cast; omega)
  have hK₁ := hK.of_le (show (↑(m+1) : ℕ∞ω) ≤ (↑(m+2) : ℕ∞ω) by norm_cast; omega)
  have ha := flatFaceBondiAlphaCore_smooth hI hc hK₀
  have hy := flatFaceBondiAngularCore_smooth hI hc hK₁
  have hy' : ContDiffOn ℝ (m+1 : ℕ) (flatFaceBondiAngularCore K) (flatFaceRayRegion I) :=
    flatFaceBondiAngularCore_smooth hI hc hK
  have ht : ContDiffOn ℝ m (flatFaceRayTrace K) (flatFaceRayRegion I) :=
    ContDiffOn.sum fun i _ => flatFaceMetricPair_smooth hK₀
      (flatFaceRayScreen_smooth i).contDiffOn (flatFaceRayScreen_smooth i).contDiffOn
  have hd : ContDiffOn ℝ m (flatFaceRayDivergence (flatFaceBondiAngularCore K)) (flatFaceRayRegion I) :=
    ContDiffOn.sum fun i _ => ((flatFaceScreen_smooth (axis i)).comp contDiff_snd).contDiffOn.inner ℝ
      (flatFaceAngularD_smooth hI hy' i)
  have hb : ContDiffOn ℝ m (flatFaceBondiBetaCore K) (flatFaceRayRegion I) :=
    (ht.add (contDiffOn_const.mul hd)).neg.div_const 4
  exact (ha.neg.sub hb).prodMk ((hb.smul contDiffOn_snd).add hy)

/-- The actual ray equations after the twice-normalized Cartesian
input (h=r^2 K). The radial derivatives are at fixed axis date and angle. -/
theorem flatFaceBondiAmplitudes_radial {I : Set ℝ} (hI : IsOpen I) (hc : Convex ℝ I)
    {K : FlatFaceRayPoint → Tensor} (hK : ContDiffOn ℝ 1 K (flatFaceRayRegion I))
    {t r : ℝ} {n : Space3} (hp : ((t,r),n) ∈ flatFaceRayRegion I) :
    let p := ((t,r),n)
    HasDerivAt (fun s => s^3 * flatFaceBondiAlphaCore K ((t,s),n))
      (r^2*(metricPair (K p) (flatFaceRayNull n) (flatFaceRayNull n)/2)) r ∧
    HasDerivAt (fun s => s^2 • flatFaceBondiAngularCore K ((t,s),n))
      (r • flatFaceBondiAngularForce K p) r := by
  intro p
  have hn : ContDiffOn ℝ 1 (fun p : FlatFaceRayPoint => flatFaceRayNull p.2)
      (flatFaceRayRegion I) := contDiffOn_const.prodMk contDiffOn_snd
  have hR := flatFaceMetricPair_smooth hK hn hn
  refine ⟨?_,?_⟩
  · simpa only [flatFaceBondiAlphaCore, smul_eq_mul] using
      flatFaceRayMean_radial (k := 2) hI hc (hR.div_const 2).continuousOn hp
  · simpa only [flatFaceBondiAngularCore,pow_one] using
      flatFaceRayMean_radial (k := 1) hI hc
        (flatFaceBondiAngularForce_smooth (m := 0) hI hc hK).continuousOn hp

end QG.Scalar.Laboratory
