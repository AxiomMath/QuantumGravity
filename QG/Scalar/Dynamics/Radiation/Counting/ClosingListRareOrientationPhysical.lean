import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareOrientation
import QG.Scalar.Fields.Returns.Closing.RareReturnChartTail
import QG.Scalar.Fields.Returns.Closing.RareReturnComplementGraph
import QG.Scalar.Fields.Returns.Closing.RareReturnPhysicalGapDerivative
import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareExpansion

/-! Removing the quadratic final displacement in the signed physical comparison. -/

noncomputable section

open Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields
open private closingList_movingIsometry_derivative from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareOrientation
open private coherent_vacuum_distance from QG.Scalar.Fields.Returns.Closing.RareReturnChartTail
open private assigned_spectral_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnComplementGraph
open private vacuum_inner_of_empty_sector from QG.Scalar.Fields.Returns.Closing.RareReturnPhysicalGapDerivative
open private fieldMap_preserves_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnKickPower
open private fieldLine_zero from QG.Scalar.Fields.Returns.Closing.RareReturnWord

set_option autoImplicit false

private theorem closingList_quadraticDisplacement_derivative {H : Hilbert}
    (S : Sectors H) {g : ℝ → Amp} {V : ℝ → H.E} {v : H.E} {C : ℝ}
    (hV₀ : V 0 = S.vac) (hV : HasDerivAt V v 0)
    (hg : ∀ᶠ t in 𝓝[≠] (0 : ℝ), Amplitude (g t) ∧ normAmp (g t) ≤ C * t ^ 2) :
    let D (t : ℝ) := S.displacement (if t = 0 then 0 else g t)
    HasDerivAt (fun t => D t (V t)) v 0 := by
  classical
  let G (t : ℝ) := if t = 0 then 0 else g t
  let D (t : ℝ) := S.displacement (G t)
  change HasDerivAt (fun t => D t (V t)) v 0
  have hG : ∀ᶠ t in 𝓝 (0 : ℝ), Amplitude (G t) ∧ normAmp (G t) ≤ C * t ^ 2 := by
    rw [← nhdsNE_sup_pure, eventually_sup]
    refine ⟨?_, ?_⟩
    · filter_upwards [hg, self_mem_nhdsWithin] with t ht ht₀
      have hne : t ≠ 0 := ht₀
      simpa only [G, ite_eq_right hne] using ht
    · simp [G, zero_amplitude]
  have hD₀ : D 0 = LinearIsometryEquiv.refl ℂ H.E := by
    ext u
    simp [D, G, S.displacement_zero]
  have hQuad : ContinuousAt (fun t : ℝ => C * t ^ 2) 0 := by fun_prop
  have hNorm : Tendsto (fun t => normAmp (G t)) (𝓝 (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun t => Real.sqrt_nonneg _)
      (hG.mono fun _ ht => ht.2) ?_
    simpa using hQuad.tendsto
  have hStrong : ContinuousAt (fun t => D t v) 0 := by
    have hL2 : L2Limit (𝓝 (0 : ℝ)) G 0 :=
      ⟨zero_amplitude, hG.mono fun _ ht => ht.1, by simpa only [sub_zero] using hNorm⟩
    simpa [ContinuousAt, D, G, S.displacement_zero] using ordinary_strong S hL2 v
  have hVac : HasDerivAt (fun t => D t S.vac) 0 0 := by
    have hBound : (fun t => D t S.vac - S.vac) =O[𝓝 (0 : ℝ)] (fun t => t ^ 2) := by
      refine Asymptotics.IsBigO.of_bound C ?_
      filter_upwards [hG] with t ht
      rw [Real.norm_of_nonneg (sq_nonneg t)]
      exact (coherent_vacuum_distance S ht.1).trans ht.2
    have hSmall : (fun t => D t S.vac - S.vac) =o[𝓝 (0 : ℝ)] (fun t => t) :=
      hBound.trans_isLittleO (by
        simpa only [pow_one] using
          (Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (by decide : 1 < 2)))
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simpa [hD₀] using hSmall
  exact closingList_movingIsometry_derivative hV₀ hV hD₀ hVac hStrong

variable {c : Constants} {x : Realized c}

/-- At fixed scale the exact closing pulse starts at the vacuum and its
Stone derivative has zero vacuum component. -/
theorem closingList_rareOrientation_spectral_derivative {f : Factors x}
    (hAssigned : Assigned x f) (w : Field x) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z)) {L : ℝ} (hL : 0 < L) :
    let d := closingPulse c T z hz
    let W (t : ℝ) := closingSpectralRun w d L t x.F.o
    W 0 = S.vac ∧ HasDerivAt W (rareReturn_exitDerivative w d L) 0 ∧
      ⟪S.vac, rareReturn_exitDerivative w d L⟫_ℂ = 0 := by
  intro d W
  let D := (x.F.scaling L).symm
  let U := x.J.trans x.energyMap
  let V := U.trans D
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  have hF₀ : x.F.o = S.vac := by rw [hF]; rfl
  have ho : x.o = S.vac := x.Q.vacuum.trans hF₀
  have hEnergy := assigned_spectral_vacuum hAssigned
  have hD : D S.vac = S.vac := by
    apply (x.F.scaling L).injective
    change x.F.scaling L ((x.F.scaling L).symm S.vac) = _
    rw [LinearIsometryEquiv.apply_symm_apply, hF]
    exact (S.scaling_vac hL).symm
  have hV : V S.vac = S.vac := by
    change D (x.energyMap (x.J S.vac)) = S.vac
    have hJ : x.J S.vac = x.o := by
      simpa only [ho] using fieldMap_preserves_vacuum hAssigned
    rw [hJ, hEnergy, hF₀, hD]
  have hW (t : ℝ) : W t = D (x.energyMap (exitRun w d L t x.o)) :=
    closingSpectralRun_vacuum w d hEnergy hL t
  refine ⟨?_, ?_, ?_⟩
  · have hg₁ := line_valid (dilate_valid hL hz.1) L
    have hg₂ := line_valid (dilate_valid hL (amplitude_neg (freeFlight_valid T hz.1))) L
    have hWait : x.wait (L * T) x.o = x.o := x.D.S.stationary _
    rw [hW, show d = closingPulse c T z hz from rfl, closingPulse_exit_apply, mul_comm L (0 : ℝ),
      ← smul_smul, fieldLine_zero w hg₂, ← smul_smul, fieldLine_zero w hg₁, hWait,
      hEnergy, hF₀, hD]
  · obtain ⟨_, _, _, _, hDiff⟩ :=
      rareReturn_twoKick_derivative_of_assigned hAssigned w A S B hx z hz T hL
    have hRaw : HasDerivAt (fun t => D (x.energyMap (exitRun w d L t x.o)))
        (rareReturn_exitDerivative w d L) 0 := by
      change HasDerivAt (fun t => D (x.energyMap (exitRun w d L t x.o))) _ 0 at hDiff
      change HasDerivAt (fun t => D (x.energyMap (exitRun w d L t x.o)))
        (deriv (fun t => D (x.energyMap (exitRun w d L t x.o))) 0) 0
      rwa [hDiff.deriv]
    exact hRaw.congr_of_eventuallyEq (Eventually.of_forall hW)
  · have hFree : translations x.F.charge c.hbar (-T, 0) S.vac = S.vac := by
      rw [hF]
      exact vacuum_character (S.fock c.hbar) (-T, 0)
    obtain ⟨a₁, a₂, q₁, q₂, _, ha₁, _, ha₂, _, hq₁, _, hq₂, hColumns⟩ :=
      rareReturn_exitDerivative_opening_columns hAssigned w A S B hx z hz T hL
    change rareReturn_exitDerivative w d L =
      x.F.free T (V (a₁ + _ • q₁)) + V (a₂ + _ • q₂) at hColumns
    have hMove (J : Unitary x.H x.H) (hJ : J S.vac = S.vac) (y : x.H.E) :
        ⟪S.vac, J y⟫_ℂ = ⟪S.vac, y⟫_ℂ := by
      conv_lhs => rw [← hJ, J.inner_map_map]
    rw [hColumns, ← translations_time x.F, inner_add_right, hMove _ hFree,
      hMove V hV, hMove V hV]
    simp only [inner_add_right, inner_smul_right,
      vacuum_inner_of_empty_sector S c.hbar (ha₁ 0 (by decide)),
      vacuum_inner_of_empty_sector S c.hbar (ha₂ 0 (by decide)),
      vacuum_inner_of_empty_sector S c.hbar (hq₁ 0 (by decide)),
      vacuum_inner_of_empty_sector S c.hbar (hq₂ 0 (by decide)), mul_zero, add_zero]

/-- A quadratic final displacement does not affect the signed comparison of
the ideal tangent with the derivative of the literal spectral closing pulse. -/
theorem closingList_rareOrientation_of_physical_comparison {f : Factors x}
    (hAssigned : Assigned x f) (w : Field x) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z)) {L : ℝ} (hL : 0 < L)
    (P : Unitary x.H x.H) (hP : P S.vac = S.vac)
    {V : ℝ → x.H.E} {v : x.H.E} (hV₀ : V 0 = S.vac) (hV : HasDerivAt V v 0)
    (hv : ⟪S.vac, v⟫_ℂ = 0) {g : ℝ → Amp} {q : ℝ → ℂ} {C K : ℝ}
    (hg : ∀ᶠ t in 𝓝[≠] (0 : ℝ), Amplitude (g t) ∧ normAmp (g t) ≤ C * t ^ 2)
    (hClose : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      ‖q t • closingSpectralRun w (closingPulse c T z hz) L t x.F.o -
        P (S.displacement (g t) (V t))‖ ≤ K * |t|) :
    ‖P v - rareReturn_exitDerivative w (closingPulse c T z hz) L‖ ≤ K := by
  classical
  obtain ⟨hW₀, hW, hw⟩ :=
    closingList_rareOrientation_spectral_derivative hAssigned w A S B hx T z hz hL
  let D (t : ℝ) := S.displacement (if t = 0 then 0 else g t)
  let U (t : ℝ) := P (D t (V t))
  have hD : HasDerivAt (fun t => D t (V t)) v 0 :=
    closingList_quadraticDisplacement_derivative S hV₀ hV hg
  have hU : HasDerivAt U (P v) 0 := Cutoffs.fixedDerivative (unitaryOp P) hD
  have hU₀ : U 0 = S.vac := by simp [U, D, hV₀, S.displacement_zero, hP]
  have hOrth : ⟪S.vac, P v⟫_ℂ = 0 := by rw [← hP, P.inner_map_map, hv]
  have hCompare : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      ‖q t • closingSpectralRun w (closingPulse c T z hz) L t x.F.o - U t‖ ≤ K * |t| := by
    filter_upwards [hClose, self_mem_nhdsWithin] with t ht ht₀
    have hne : t ≠ 0 := ht₀
    simpa only [U, D, ite_eq_right hne] using ht
  have hBound := closingList_rareOrientation_derivative
    (A := fun _ => LinearIsometryEquiv.refl ℂ x.H.E) (J := 0)
    S.vac_norm hW₀ hU₀ hW hU hOrth (by rw [hw, norm_zero]) rfl
    (hasDerivAt_const _ _) continuousAt_const hCompare
  simpa only [add_zero] using hBound

end QG.Scalar.Dynamics.Radiation
