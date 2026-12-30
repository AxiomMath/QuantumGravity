import QG.Scalar.Fields.Energy.Traces.PhysicalTraceMeshPhaseMoment
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceEulerProfile
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceMeshComplementMoment

/-! Fixed higher joint moments in the actual installed physical mesh. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open ScalarModel.BH (Schedule r units)
open QG.Scalar.Geometry QG.Scalar.Laboratory
open private retainedIndex from QG.Scalar.Geometry.Radial.Mesh.RadialMeshRetainedWindows
open private installed_window_coefficients from QG.Scalar.Geometry.Radial.Mesh.RadialMeshInstalledMoment
open private gateRatio_pos gateNative_amplitude from QG.Scalar.Fields.Energy.Traces.RegularEnergyGateReferenceMesh

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2048

local instance phaseInstalledMomentSolid : IsFiniteMeasure solid :=
  inferInstanceAs (IsFiniteMeasure (volume : Measure Space3).toSphere)

local instance phaseInstalledMomentPeriod : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- Every fixed order of the original translated mesh jointly in log
frequency and spherical degree has growth (b^{4p+1}). The constant
is uniform in compact dates, compact positive dilation scales and all
translations with norm at most the stage band. -/
theorem physicalTrace_compact_installed_native_higher_moment (A : Continuation g J)
    {I : Set ℝ} (hI : IsCompact I) {H : ℝ} (hH : 1 ≤ H) (p : ℕ) :
    ∃ C ≥ (0 : ℝ), PhysicalTraceCompactWindowMoments A I H C p (4*p+1) := by
  obtain ⟨F, D, hZero, hDiff, hBound, hNative⟩ := continuation_compact_native_mesh_radial_log_jets A hI
  let U := I ×ˢ Icc H⁻¹ H
  let c (L : ℝ) := Real.sqrt (2 * Real.log 2) * L ^ 2 / Real.sqrt units.hbar
  let κ := Real.sqrt (2 * Real.log 2) * H ^ 2 / Real.sqrt units.hbar
  let F' (a : ℝ × ℝ) (u : ℝ) := c a.2 • F a.1 u
  let D' (a : ℝ × ℝ) (n : ℕ) (u : ℝ) := c a.2 • D a.1 a.2 n u
  have hc₀ (L : ℝ) : 0 ≤ c L := by dsimp [c]; positivity
  have hc {L : ℝ} (hL : L ∈ Icc H⁻¹ H) : c L ≤ κ := by
    have hL₀ : 0 < L := gateRatio_pos hH hL
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL₀.le hL.2 2) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
  have hz : ∀ t ∈ U, ∀ u, D' t 0 u = F' t (t.2 * radialMeshRadius u) := by
    intro t ht u
    dsimp only [D', F']
    rw [hZero t.1 ht.1 t.2 (gateRatio_pos hH ht.2)]
  have hd : ∀ t ∈ U, ∀ n u, HasDerivAt (D' t n) (D' t (n+1) u) u := by
    intro t ht n u
    exact (hDiff t.1 ht.1 t.2 (gateRatio_pos hH ht.2) n u).const_smul (c t.2)
  have hB : ∀ n, ∃ B ≥ (0 : ℝ), ∀ t ∈ U, ∀ u, ‖D' t n u‖ ≤ B := by
    intro n
    obtain ⟨B, hB, hBJet⟩ := hBound n
    have hκ : 0 ≤ κ := hc₀ H
    refine ⟨κ * B, mul_nonneg hκ hB, fun t ht u => ?_⟩
    dsimp only [D']
    rw [norm_smul, Real.norm_of_nonneg (hc₀ _)]
    exact mul_le_mul (hc ht.2)
      (hBJet t.1 ht.1 t.2 (gateRatio_pos hH ht.2) u)
      (norm_nonneg _) hκ
  obtain ⟨C, hC, hMom⟩ :=
    physicalTrace_placedWindow_fixed_moment (I := U) (F := F') (L := Prod.snd) (D := D') hz hd hB p
  let K := (2 : ℝ) ^ (2*p)
  let Q := Real.sqrt (C*K^2*8)
  refine ⟨Q, Real.sqrt_nonneg _, fun s j t ht R hRatio a ha => ?_⟩
  let b := s.band j
  let L := R / r j
  let z := native R j (A.y t)
  let W := nativeRadialMeshWindows s j
  let : Fact (0 < W.period) := ⟨W.period_pos⟩
  have hL : 0 < L := gateRatio_pos hH hRatio
  have hAmp : Amplitude z := gateNative_amplitude A t R j hL
  have hb : 1 ≤ b := by
    have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
    linarith [s.aperture j, Real.log_nonneg hr]
  have hS : 1 ≤ 2*b^2 := by nlinarith [one_le_pow₀ hb (n := 2)]
  have hPair : (t,L) ∈ U := ⟨ht, hRatio⟩
  have hNative' : ∀ᵐ k ∂(volume : Measure Space3), z k sc =
      ((Real.sqrt (2 * Real.log 2))⁻¹ * (Real.sqrt ‖k‖)⁻¹) • F' (t,L) (L * ‖k‖) := by
    filter_upwards [hNative t ht R j hL] with k hk
    change z k sc = _ at hk
    rw [hk]
    change (L^2 / Real.sqrt units.hbar * (Real.sqrt ‖k‖)⁻¹) • F t (L * ‖k‖) =
      ((Real.sqrt (2 * Real.log 2))⁻¹ * (Real.sqrt ‖k‖)⁻¹) • c L • F t (L * ‖k‖)
    rw [smul_smul]
    congr 1
    have hp : 0 < 2 * Real.log 2 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
    dsimp only [c]
    field_simp [(Real.sqrt_pos.mpr hp).ne']
  let M := physicalTrace_nativeWindowMoment s j p (DS.translate a z)
  have hLocal (i : Fin W.count) : Summable (M i) ∧
      ∑' q, M i q ≤ C * (nativeRadialMeshWindowRadius s j i * (2*b^2)^(2*p))^2 := by
    let m := (retainedIndex s j i).val
    obtain ⟨n, hLeft, hWindow, hRadius⟩ := nativeRadialMeshWindow_unwrap s j i
    have heq : n = m := by
      have hl : W.left i = (m : ℝ) / 2 - 1 := rfl
      rw [hl] at hLeft
      exact_mod_cast (show (n : ℝ) = m by linarith)
    subst n
    have hUpper : logMeshWindowRadius m ≤ 2*b := by
      apply hRadius
      rw [show (m : ℝ)/2 + 3/8 - (m : ℝ)/2 = 3/8 by ring]
      norm_num
    have hScale : logMeshWindowRadius m * ‖a‖ ≤ 2*b^2 := by
      calc
        _ ≤ (2*b)*b := mul_le_mul hUpper ha (norm_nonneg _) (by positivity)
        _ = _ := by ring
    obtain ⟨hP, hSum, hWindowBound⟩ := hMom (t,L) hPair m a (2*b^2) hS hScale
    have he (q : RadialMeshIndex) := installed_window_coefficients i m hLeft hWindow hAmp a L
      (F' (t,L)) hNative' hP q
    have hM : M i = fun q =>
        (logAngularOrder Prod.fst (fun q : RadialMeshIndex => q.2.1) q : ℝ)^(2*p) *
          ‖(radialMeshProductBasis 2).repr (hP.toLp _) q‖^2 := by
      funext q
      exact congrArg (fun w : ℂ =>
        (logAngularOrder Prod.fst (fun q : RadialMeshIndex => q.2.1) q : ℝ)^(2*p) * ‖w‖^2) (he q)
    rw [hM]
    exact ⟨hSum, hWindowBound⟩
  refine ⟨fun i => (hLocal i).1, ?_⟩
  change Real.sqrt (∑ i, ∑' q, M i q) ≤ Q * b ^ (4*p+1)
  have hPow : (2*b^2)^(2*p) = K * b^(4*p) := by
    rw [mul_pow, ← pow_mul, show 2 * (2*p) = 4*p by omega]
  have hSum : (∑ i, ∑' q, M i q) ≤ (C*K^2*8) * (b^(4*p+1))^2 := by
    calc
      _ ≤ ∑ i, C * (nativeRadialMeshWindowRadius s j i * (2*b^2)^(2*p))^2 :=
        Finset.sum_le_sum (fun i _ => (hLocal i).2)
      _ = (C * (K*b^(4*p))^2) * ∑ i, nativeRadialMeshWindowRadius s j i ^ 2 := by
        rw [hPow, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ (C * (K*b^(4*p))^2) * (8*b^2) :=
        mul_le_mul_of_nonneg_left (nativeRadialMeshWindowRadius_sum_sq s j) (mul_nonneg hC (sq_nonneg _))
      _ = _ := by rw [pow_succ b (4*p)]; ring
  calc
    _ ≤ Real.sqrt ((C*K^2*8) * (b^(4*p+1))^2) := Real.sqrt_le_sqrt hSum
    _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- The actual high-band complement has every fixed inverse bandwidth
order in the physical Fourier energy norm on compact reference families. -/
theorem physicalTrace_compact_native_complement_all_orders (A : Continuation g J)
    {I : Set ℝ} (hI : IsCompact I) {H : ℝ} (hH : 1 ≤ H) (m q : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ s : Schedule, ∀ᶠ j in atTop, ∀ t ∈ I, ∀ R : ℝ,
      R / r j ∈ Icc H⁻¹ H → ∀ a : Space3, ‖a‖ ≤ s.band j →
        let z := DS.translate a (native R j (A.y t))
        let e := registeredTrace_highBand (s.band j) z - nativeRadialPhysicalProject s j z
        X m (toEnergy units e) ∧ xNorm m (toEnergy units e) ≤ C / s.band j ^ q := by
  obtain ⟨C, hC, hMom⟩ := physicalTrace_compact_installed_native_higher_moment A hI hH (m + q + 2)
  exact physicalTrace_compact_native_complement_of_moment A hI hH m q (by omega) hC hMom

end QG.Scalar.Fields
