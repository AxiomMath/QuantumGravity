import QG.Scalar.Measurements.NullFaces.Charts.SeedDipoleJointTaylor
import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

/-! Smooth radial division of the low-mode moment and its projected field. -/

noncomputable section

open Set Filter MeasureTheory QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The moment `n` has twice the common radial order of `f` and `H`.
The projected field `H - n/f` gains one order by cancellation of their leading
Wronskian terms. Both quotients have smooth extensions across the axis. -/
theorem seedMaster_lowProjection {U I : Set ℝ} (hU : IsOpen U) (hI : IsOpen I)
    (hc : Convex ℝ I) (h0 : 0 ∈ I) (p : ℕ) (hp : 0 < p)
    (A Z f H n : QuotientPoint → ℝ)
    (hA : ContDiffOn ℝ ∞ A (U ×ˢ I)) (hZ : ContDiffOn ℝ ∞ Z (U ×ˢ I))
    (ha : ∀ q ∈ U ×ˢ I, A q ≠ 0)
    (hF : ∀ q ∈ U ×ˢ (I ∩ Ioi 0), f q = q.2^p * A q ∧ H q = q.2^p * Z q)
    (hN : ∀ q ∈ U ×ˢ (I ∩ Ioi 0),
      HasDerivAt (fun r => n (q.1,r)) (2 * f q * radialSliceDeriv H q) q.2)
    (hLim : ∀ u ∈ U, Tendsto (fun r => n (u,r)) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∃ L Y : QuotientPoint → ℝ, ContDiffOn ℝ ∞ L (U ×ˢ I) ∧ ContDiffOn ℝ ∞ Y (U ×ˢ I) ∧
      ∀ q ∈ U ×ˢ (I ∩ Ioi 0), n q = q.2^(2*p) * L q ∧
        H q - n q / f q = q.2^(p+1) * Y q := by
  let C (q : QuotientPoint) := A q * seedFibreDerivative Z q - seedFibreDerivative A q * Z q
  let V (q : QuotientPoint) := q.2^(2*p) * C q
  let scale (a : QuotientPoint × ℝ) := (a.1.1,a.2 * a.1.2)
  let W (a : QuotientPoint × ℝ) := a.2^(2*p) * C (scale a)
  let B (q : QuotientPoint) := ∫ s in (0 : ℝ)..1, W (q,s)
  let L (q : QuotientPoint) := A q * Z q + q.2 * B q
  let Y (q : QuotientPoint) := -B q / A q
  have hOpen := hU.prod hI
  have hC : ContDiffOn ℝ ∞ C (U ×ˢ I) :=
    (hA.mul (seedFibreDerivative_smooth hU hI hZ)).sub
      ((seedFibreDerivative_smooth hU hI hA).mul hZ)
  have hV : ContDiffOn ℝ ∞ V (U ×ˢ I) := (contDiffOn_snd.pow (2*p)).mul hC
  have hScale : ContDiff ℝ ∞ scale := contDiff_fst.fst.prodMk (contDiff_snd.mul contDiff_fst.snd)
  have hB : ContDiffOn ℝ ∞ B (U ×ˢ I) := by
    apply contDiffOn_infty.mpr
    intro m
    refine QG.Scalar.Geometry.Dirichlet.contDiffOn_unitIntegral (n := m) hOpen
      (hOpen.preimage hScale.continuous) (f := W) ?_
      ((contDiffOn_snd.pow (2*p)).mul ((hC.of_le (by simp)).comp
        (hScale.of_le (by simp)).contDiffOn (mapsTo_preimage scale (U ×ˢ I))))
    intro a h
    refine ⟨h.1.1,?_⟩
    simpa [scale,smul_eq_mul] using hc h0 h.1.2
      (sub_nonneg.mpr h.2.2) h.2.1 (sub_add_cancel 1 a.2)
  refine ⟨L,Y,(hA.mul hZ).add (contDiffOn_snd.mul hB),hB.neg.div hA ha,?_⟩
  rintro ⟨u,r⟩ ⟨hu,hr,hr₀⟩
  have hrPos : 0 < r := hr₀
  have hSub : Icc 0 r ⊆ I := hc.ordConnected.out h0 hr
  have hd {F : QuotientPoint → ℝ} (hF : ContDiffOn ℝ ∞ F (U ×ˢ I)) {s : ℝ} (hs : s ∈ I) :
      HasDerivAt (fun t => F (u,t)) (seedFibreDerivative F (u,s)) s :=
    ((hF.contDiffAt (hOpen.mem_nhds (show (u,s) ∈ U ×ˢ I from ⟨hu,hs⟩))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s u).prodMk (hasDerivAt_id' s))
  let N (s : ℝ) := if s = 0 then 0 else n (u,s)
  have hN0 : N 0 = 0 := by simp [N]
  have hNLocal (s : ℝ) (hs : 0 < s) : (fun t => n (u,t)) =ᶠ[𝓝 s] N := by
    have hNear : ∀ᶠ t in 𝓝 s, 0 < t := isOpen_Ioi.mem_nhds hs
    exact hNear.mono fun t ht => by simp [N,ht.ne']
  have hND (s : ℝ) (hs : s ∈ Ioc 0 r) :
      HasDerivAt N (2 * f (u,s) * radialSliceDeriv H (u,s)) s :=
    (hN (u,s) ⟨hu,hSub (Ioc_subset_Icc_self hs),hs.1⟩).congr_of_eventuallyEq (hNLocal s hs.1).symm
  have hNC : ContinuousOn N (Icc 0 r) := by
    intro s hs
    rcases hs.1.eq_or_lt with hs₀ | hs₀
    · subst s
      have hEq : (fun t => n (u,t)) =ᶠ[𝓝[>] (0 : ℝ)] N := by
        have hPos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
        exact hPos.mono fun t ht => by simp [N,ht.ne']
      have hRight : ContinuousWithinAt N (Ioi 0) 0 := by
        change Tendsto N _ (𝓝 (N 0))
        rw [hN0]
        exact (hLim u hu).congr' hEq
      exact (continuousWithinAt_Ioi_iff_Ici.mp hRight).mono Icc_subset_Ici_self
    · exact (hND s ⟨hs₀,hs.2⟩).continuousAt.continuousWithinAt
  let b (s : ℝ) := N s - (s^p * A (u,s)) * (s^p * Z (u,s))
  have hAC : ContinuousOn (fun s => A (u,s)) (Icc 0 r) :=
    hA.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs => ⟨hu,hSub hs⟩)
  have hZC : ContinuousOn (fun s => Z (u,s)) (Icc 0 r) :=
    hZ.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs => ⟨hu,hSub hs⟩)
  have hRadPow : ContinuousOn (fun s : ℝ => s^p) (Icc 0 r) :=
    (continuous_id.pow p).continuousOn
  have hbC : ContinuousOn b (Icc 0 r) := hNC.sub ((hRadPow.mul hAC).mul (hRadPow.mul hZC))
  have hSquare : 2 * p = p + p := by omega
  have hbD (s : ℝ) (hs : s ∈ Ioo 0 r) : HasDerivAt b (V (u,s)) s := by
    have hsi : s ∈ I := hSub (Ioo_subset_Icc_self hs)
    have hNear : ∀ᶠ t in 𝓝 s, t ∈ I ∩ Ioi (0 : ℝ) :=
      (hI.inter isOpen_Ioi).mem_nhds ⟨hsi,hs.1⟩
    have hHeq : (fun t => t^p * Z (u,t)) =ᶠ[𝓝 s] fun t => H (u,t) :=
      hNear.mono fun t ht => (hF (u,t) ⟨hu,ht⟩).2.symm
    have hAd := ((hasDerivAt_id' s).pow p).fun_mul (hd hA hsi)
    have hZd := ((hasDerivAt_id' s).pow p).fun_mul (hd hZ hsi)
    have hHr := (hZd.congr_of_eventuallyEq hHeq.symm).deriv
    change radialSliceDeriv H (u,s) = _ at hHr
    apply ((hND s (Ioo_subset_Ioc_self hs)).fun_sub (hAd.fun_mul hZd)).congr_deriv
    rw [hHr,(hF (u,s) ⟨hu,hsi,hs.1⟩).1]
    simp only [V,C,hSquare,pow_add,Pi.pow_apply]
    ring
  have hVC : ContinuousOn (fun s => V (u,s)) (Icc 0 r) :=
    hV.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs => ⟨hu,hSub hs⟩)
  have hbInt := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hrPos.le hbC hbD
    (hVC.intervalIntegrable_of_Icc hrPos.le)
  have hb0 : b 0 = 0 := by simp [b,N,zero_pow hp.ne']
  have hScaleInt : seedFibreMean V (u,r) = r^(2*p) * B (u,r) := by
    change (∫ s in (0 : ℝ)..1, (s*r)^(2*p) * C (u,s*r)) = _
    simp only [mul_pow]
    simp_rw [show ∀ s : ℝ, s^(2*p) * r^(2*p) * C (u,s*r) =
      r^(2*p) * (s^(2*p) * C (u,s*r)) by intro s; ring]
    rw [intervalIntegral.integral_const_mul]
  have hbEq : n (u,r) - (r^p * A (u,r)) * (r^p * Z (u,r)) = r^(2*p+1) * B (u,r) := by
    have hInt := seedFibreMean_mul_eq_integral V u r
    rw [hScaleInt,hbInt,hb0,sub_zero] at hInt
    have hNr : N r = n (u,r) := by simp [N,hrPos.ne']
    simpa only [pow_succ',b,hNr,mul_assoc] using hInt.symm
  have hAr := ha (u,r) ⟨hu,hr⟩
  have hDen : r^p * A (u,r) ≠ 0 := mul_ne_zero (pow_ne_zero _ hrPos.ne') hAr
  obtain ⟨hFr,hHr⟩ := hF (u,r) ⟨hu,hr,hr₀⟩
  constructor
  · change n (u,r) = r^(2*p) * L (u,r)
    linear_combination (norm := (dsimp only [L]; rw [pow_succ,hSquare,pow_add]; ring)) hbEq
  · change H (u,r) - n (u,r) / f (u,r) = r^(p+1) * Y (u,r)
    rw [hFr,hHr]
    calc
      _ = -(n (u,r) - (r^p * A (u,r)) * (r^p * Z (u,r))) / (r^p * A (u,r)) := by
        field_simp [hDen]
        ring
      _ = _ := by
        rw [hbEq]
        dsimp only [Y]
        rw [pow_succ,show r^(2*p) = r^p * r^p by rw [hSquare,pow_add],pow_succ]
        field_simp [hAr,hrPos.ne']

end QG.Scalar.Laboratory
