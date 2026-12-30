import QG.Scalar.Fields.Newton.Angular.HighAngularChart
import QG.Scalar.Fields.Newton.Angular.HighAngularGeometry
import QG.Scalar.Fields.Newton.Angular.HighAngularPolynomial
import QG.Scalar.Fields.Newton.Angular.HighAngularRead
import QG.Scalar.Fields.Newton.Angular.HighAngularSymbol
import QG.Scalar.Laboratory.Newton.Flow.NewtonMassIncrements
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhaseDilationPair

/-! Stagewise estimate for the angular correction. The constant is
chosen after the width and the saturation polynomial, before the
tolerance, design, laboratory scale and incident data. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology Polynomial

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering QG.Scalar.Laboratory Geometry.Dirichlet Canonical.CellRegion Canonical.RadialDelay
open private edgeTaper_measurable edgeTaper_zero from QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators
open private weakHilbert weakNorm weakNorm_nonneg weakNorm_physical
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private zero_jets from QG.Scalar.Laboratory.Newton.Flow.NewtonKernelZero

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

private abbrev E := ↥freeSpace
private abbrev P := ℝ × (Fin 3 → ℝ)

private theorem angular_chart_bound {u : ℝ} (hu : 0 < u) (hu₁ : u ≤ 1)
    {x : E} (hx : weakNorm x ≤ 1)
    {T : P →L[ℝ] E} (hT : ∀ z, ‖z‖ ≤ 12 → weakNorm (T z - z.1 • x) ≤ 36 * u ^ 5)
    (z : P) (hz : ‖z‖ ≤ 12) : weakNorm (T z) ≤ 48 := by
  have h₁ := (norm_fst_le z).trans hz
  have h₂ := (hT z hz).trans
    (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ hu.le hu₁))
  calc
    _ = ‖weakHilbert (T z - z.1 • x) + z.1 • weakHilbert x‖ := by
      rw [map_sub,map_smul,sub_add_cancel]
      rfl
    _ ≤ 36 + 12 := (norm_add_le _ _).trans (add_le_add h₂ (by
      rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hx).trans h₁))
    _ = _ := by norm_num

/-- The fixed-stage weak C³ price tends to zero, uniformly in the
dyad and the laboratory scale up to a prescribed ratio. -/
theorem high_angular_stage (c : Constants) {a S : ℝ} (ha : 0 < a) (hS : 0 < S)
    (F : Profiles) {j : ℕ} (hj : 3 ≤ j)
    (hLambda : ∀ w, F.lambda j w ^ 2 ≤ theta F j w ^ 2)
    {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (β : ℝ) (p : ℝ[X]) (hp : p.eval 0 = 0) :
    let Z := newtonEdgeOperators c F j hj (q := 1) le_rfl ℓ (zero_lt_one.trans_le hℓ)
    ∃ C > (0:ℝ), ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ {M : UpperMesh} (d : Design c M)
      (i : ℕ), d.windows.stage (scale i) = j →
      ∀ {L : ℝ} (hL : 0 < L), L / scale i ≤ S →
      ∀ (n : ℕ) (x : E), weakNorm x ≤ 1 →
        let U := newtonPhaseDilation (div_pos hL (show 0 < scale i by unfold scale; positivity))
        let g := fun z => highAngularTerm a (u^10) (fun k => highPhaseActivation d F i hL k z)
          (p.eval (trialEinsteinCenterMass Z c n β (U z)))
        ∀ k ≤ 3, ∀ v : Fin k → E, (∀ l, weakNorm (v l) ≤ 1) →
          |iteratedFDeriv ℝ k g x v| ≤ C*u := by
  intro Z
  have hm : 0 < c.mass := planck_pos c
  have hsqrt := Real.sqrt_pos.mpr hS
  obtain ⟨A,hA,D,hD,hGeometry⟩ := high_angular_geometry c β Z
    (edgeTaper_measurable c F j) (fun k => trialThetaAtLowerEdge_range F j 1 (omega c 1 k))
    (edgeTaper_zero c F j hj le_rfl) (fun k => trialPrimeThetaAtLowerEdge_range j 1 (omega c 1 k))
    hsqrt (show 0 < c.mass * (a/8) by positivity) (show 0 < c.mass^2 * 4 by positivity)
    (show 0 < Real.sqrt S * 36 by positivity)
  obtain ⟨K,hK,hPoly⟩ := high_angular_polynomial P p hp hA
  obtain ⟨G,hG,hGamma⟩ := high_angular_gamma P (show 0 < D / c.mass^2 by positivity)
  obtain ⟨B,hB,hMask⟩ := high_directional_mask P c ha (show 0 < S * 48^2 by positivity) 3
  let C := (2:ℝ)^3 * ((2:ℝ)^3 * B * G) * K
  have hC : 0 < C := by dsimp only [C]; positivity
  let m := fun n => trialEinsteinCenterMass Z c n β
  have hInc : NewtonIncrements 6 m :=
    newton_mass_increments c F j hj (q := 1) le_rfl ℓ (zero_lt_one.trans_le hℓ) hℓ β
  refine ⟨C,hC,?_⟩
  filter_upwards [hGeometry,self_mem_nhdsWithin,
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with u hGeo hu hu₁
  have hu' : 0 < u := hu
  intro M d i hStage L hL hRatio n x hx U g
  have hj' : 3 ≤ d.windows.stage (scale i) := hStage.symm ▸ hj
  have hr : 0 < scale i := by unfold scale; positivity
  have hs : 0 < L / scale i := div_pos hL hr
  let f := fun z k => highPhaseActivation d F i hL k z
  let q := fun z => highAngularDefect (f z)
  have hRead (z : E) {y : Amp} (hy : X 2 y) (hEq : trialStrongPoint hy = U z) :
      let y' := weightAmp (fun k => trialThetaAtLowerEdge F j 1 (omega c 1 k)) y
      f z 1 ≤ f z 2 ∧ c.mass * f z 2 = normAmp y' ^ 2 ∧
        c.mass^2 * q z = normAmp y' ^ 4 - ‖flux y'‖ ^ 2 := by
    have h := high_angular_read d F i hj' (by rw [hStage]; exact hLambda) hL z hy hEq
    simpa only [hStage, f, q, highAngularDefect] using h
  have hSmooth : ContDiff ℝ ∞ g := by
    have hPoly : ContDiff ℝ ∞ p.eval := by simpa using p.contDiff_aeval (𝕜 := ℝ) ∞
    have hMass : ContDiff ℝ ∞ (m n) := AnalyticOnNhd.contDiff (fun z _ => hInc.analyticAt n z)
    exact high_angular_symbol_smooth ha _ d F i hL (hPoly.comp (hMass.comp U.contDiff))
  by_cases hActive : a/8 ≤ f x 1 ∧ q x ≤ 4*u^10
  swap
  · have hz : g =ᶠ[𝓝 x] fun _ => 0 := high_angular_symbol_zero ha (pow_pos hu' 10)
      d F i hL (fun z => p.eval (m n (U z))) x hActive
    intro k hk v _
    have hZero := (zero_jets (k := 3) hSmooth hz).bound k hk
    rw [norm_le_zero_iff.mp hZero]
    simp only [zero_apply, abs_zero]
    exact (mul_pos hC hu').le
  obtain ⟨y,hy,hyx⟩ := freeSpace_realize (U x).property
  have he : trialStrongPoint hy = U x := Subtype.ext hyx
  obtain ⟨hLower,hValue,hDefect⟩ := hRead x hy he
  have hY : normAmp y ≤ Real.sqrt S := by
    rw [← weakNorm_physical hy,he,newtonPhaseDilation_weakNorm]
    exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) hx).trans (Real.sqrt_le_sqrt hRatio)
  have hRun {w : Amp} (hw : X 2 w) {r : ℝ} (hr : |r| ≤ 12)
      (hNear : weakNorm (trialStrongPoint hw - r • trialStrongPoint hy) ≤ Real.sqrt S * 36 * u^5) :=
    hGeo hy hY
      ((mul_le_mul_of_nonneg_left (hActive.1.trans hLower) hm.le).trans_eq hValue)
      (hDefect.symm.trans_le ((mul_le_mul_of_nonneg_left hActive.2 (sq_nonneg c.mass)).trans_eq
        (mul_assoc _ _ _).symm)) hw hr hNear
  apply high_angular_chart hSmooth hu' hu₁.le hC.le
  intro T _ hT
  have hTube (z : P) (hz : ‖z‖ ≤ 12) :
      |q (T z)| ≤ D / c.mass^2 * u^10 ∧ ∀ l, |m l (U (T z))| ≤ A*u^16 := by
    obtain ⟨w,hw,hwz⟩ := freeSpace_realize (U (T z)).property
    have he' : trialStrongPoint hw = U (T z) := Subtype.ext hwz
    have hNear : weakNorm (trialStrongPoint hw - z.1 • trialStrongPoint hy) ≤
        Real.sqrt S * 36 * u^5 := by
      rw [he',he,← map_smul,← map_sub,newtonPhaseDilation_weakNorm,mul_assoc]
      exact mul_le_mul (Real.sqrt_le_sqrt hRatio) (hT z hz) (weakNorm_nonneg _) (Real.sqrt_nonneg _)
    obtain ⟨hD',hM⟩ := hRun hw (by simpa only [Real.norm_eq_abs] using (norm_fst_le z).trans hz)
      hNear
    rw [← (hRead _ hw he').2.2, abs_mul,abs_of_nonneg (sq_nonneg c.mass)] at hD'
    refine ⟨?_,fun l => ?_⟩
    · rw [div_mul_eq_mul_div]
      exact (le_div_iff₀' (pow_pos hm 2)).mpr hD'
    · rw [← he']
      exact hM l
  have hUnit : ‖((1,0) : P)‖ ≤ 1 := by simp [Prod.norm_def]
  have hMask' := (hMask d F i hL T (angular_chart_bound hu' hu₁.le hx hT)
    (mul_le_mul_of_nonneg_right hRatio (sq_nonneg _)) _ hUnit).value
  have hGamma' := hGamma d F i hL (pow_pos hu' 10) T (fun z hz => (hTube z hz).1) _ hUnit
  have hPoly' := hPoly hInc (U.comp T) hu' hu₁.le
    (fun l z hz => (hTube z hz).2 l) n _ hUnit
  exact ((hMask'.mul hGamma').mul hPoly').mono (by dsimp only [C]; ring_nf; exact le_rfl)

end QG.Scalar.Fields
