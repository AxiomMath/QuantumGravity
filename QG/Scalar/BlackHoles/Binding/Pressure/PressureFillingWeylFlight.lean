import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylComposition
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingSmoothCut
import Mathlib.MeasureTheory.Function.Holder

/-! Short-flight exterior estimates for the literal scalar annular Weyl sandwich. -/

noncomputable section

open Filter FourierTransform Function MeasureTheory Set QG.ScalarModel QG.Recognition
open scoped ComplexConjugate ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace QG.Scalar.Binding.PressureFillingWeylFlight

open PressureFillingSemiclassical
open PressureFillingWeylComposition (HasPositionWeylKernel)
open private schwartzOp radialProfile radialSchwartz radialProfile_support radialProfile_eq freqProfile freqProfile_smooth
  freqProfile_compact schwartzOp_eq_for_multiplier schwartzOp_separated exteriorIndicator_measurable
  exteriorIndicator_bound from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingSemiclassical

private abbrev spatialFourier := Lp.fourierTransformₗᵢ Space3 ℂ

/-- The massless phase in cycle-frequency coordinates. Radian momentum is
`2π k` in these coordinates. -/
def flightPhase (t : ℝ) (k : Space3) : ℂ := wave (2 * Real.pi * (-t)) ‖k‖

theorem flightPhase_angular (t : ℝ) (k : Space3) :
    flightPhase t k = wave (-t) (2 * Real.pi * ‖k‖) := by
  unfold flightPhase wave
  congr 3
  ring

private theorem flightPhase_measurable (t : ℝ) : Measurable (flightPhase t) := by
  unfold flightPhase wave
  fun_prop

private theorem phaseMemLp (t : ℝ) : MemLp (flightPhase t) ∞ (volume : Measure Space3) :=
  memLp_top_of_bound (flightPhase_measurable t).aestronglyMeasurable 1
    (ae_of_all _ fun k => (waveNorm _ ‖k‖).le)

private def phaseMultiplier (t : ℝ) : Spatial →L[ℂ] Spatial :=
  ((ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2) ((phaseMemLp t).toLp (flightPhase t))

/-- Massless flight on scalar spatial Lebesgue `L²`. -/
def scalarFlight (t : ℝ) : Spatial →L[ℂ] Spatial :=
  spatialFourier.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((phaseMultiplier t).comp spatialFourier.toContinuousLinearEquiv.toContinuousLinearMap)

theorem scalarFlight_read (t : ℝ) (u : Spatial) :
    (𝓕 (scalarFlight t u) : Spatial) =ᵐ[volume] fun k => flightPhase t k * (𝓕 u : Spatial) k := by
  change spatialFourier (spatialFourier.symm (phaseMultiplier t (spatialFourier u))) =ᵐ[volume] _
  rw [spatialFourier.apply_symm_apply]
  let h := phaseMemLp t
  exact ((ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (h.toLp (flightPhase t)) (spatialFourier u)).trans
    (h.coeFn_toLp.mono fun k hk => by
      change h.toLp (flightPhase t) k * spatialFourier u k = _
      rw [hk]
      rfl)

theorem scalarFlight_norm_apply (t : ℝ) (u : Spatial) : ‖scalarFlight t u‖ = ‖u‖ := by
  rw [← spatialFourier.norm_map (scalarFlight t u), ← spatialFourier.norm_map u]
  have he : ∀ᵐ k ∂volume, ‖(𝓕 (scalarFlight t u) : Spatial) k‖ = ‖(𝓕 u : Spatial) k‖ := by
    filter_upwards [scalarFlight_read t u] with k hk
    rw [hk, norm_mul, flightPhase, waveNorm, one_mul]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (he.mono fun _ h => h.le))
    (Lp.norm_le_norm_of_ae_le (he.mono fun _ h => h.ge))

theorem scalarFlight_inverse (t : ℝ) :
    (scalarFlight (-t)).comp (scalarFlight t) = ContinuousLinearMap.id ℂ Spatial := by
  ext u : 1
  apply spatialFourier.injective
  apply Lp.ext
  filter_upwards [scalarFlight_read (-t) (scalarFlight t u), scalarFlight_read t u] with k h₁ h₂
  change (𝓕 (scalarFlight (-t) (scalarFlight t u)) : Spatial) k = (𝓕 u : Spatial) k
  rw [h₁, h₂, ← mul_assoc, flightPhase, flightPhase, ← Pi.mul_apply, ← waveAdd]
  simp [wave]

theorem scalarFlight_norm (t : ℝ) : ‖scalarFlight t‖ ≤ 1 :=
  (scalarFlight t).opNorm_le_bound zero_le_one fun u => by rw [scalarFlight_norm_apply, one_mul]

private def flightProfile (α β ε R t : ℝ) (k : Space3) : ℂ :=
  flightPhase t k * freqProfile α β ε R k

private theorem flightProfile_smooth {α β ε R : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hε : 0 < ε) (hR : 0 < R) (t : ℝ) : ContDiff ℝ ∞ (flightProfile α β ε R t) := by
  rw [contDiff_iff_contDiffAt]
  intro k
  by_cases hk : k = 0
  · subst k
    have he : (fun _ : Space3 => (0 : ℂ)) =ᶠ[𝓝 (0 : Space3)] flightProfile α β ε R t := by
      have hm : {k : Space3 | ‖k‖ < α * R} ∈ 𝓝 (0 : Space3) :=
        (isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa using mul_pos hα hR)
      filter_upwards [hm] with k hk
      have hz : radialGate α β ε (‖k‖ / R) = 0 := by
        by_contra hn
        have ha := (radialGate_support hβ hε (div_nonneg (norm_nonneg _) hR.le) hn).1
        exact (not_lt_of_ge ((lt_div_iff₀ hR).mp ha).le) hk
      simp [flightProfile, freqProfile, hz]
    exact contDiffAt_const.congr_of_eventuallyEq he.symm
  · have hn : ContDiffAt ℝ ∞ (fun x : Space3 => ‖x‖) k := contDiffAt_norm ℝ hk
    have hw : ContDiff ℝ ∞ (wave (2 * Real.pi * (-t))) := by
      unfold wave
      exact Complex.contDiff_exp.comp (contDiff_const.mul
        (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)))
    exact (hw.contDiffAt.comp k hn).mul (freqProfile_smooth α β ε R).contDiffAt

private def flightSchwartz {α β ε R : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hε : 0 < ε)
    (hR : 0 < R) (t : ℝ) : 𝓢(Space3, ℂ) :=
  ((freqProfile_compact (α := α) hβ hε hR).mono (fun k hk => by
    by_contra hn
    exact hk (by simp [flightProfile, notMem_support.mp hn]))).toSchwartzMap
    (flightProfile_smooth hα hβ hε hR t)

private theorem flightSchwartz_fourier {α β ε R : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hε : 0 < ε) (hR : 0 < R) (t : ℝ) (z : Space3) :
    (𝓕 (flightSchwartz hα hβ hε hR t)) z =
      PressureFillingShortFlight.annularKernel (radialSchwartz hα hβ hε) R (-t) z := by
  rw [SchwartzMap.fourier_coe, PressureFillingShortFlight.annularKernel_eq_fourier _ hR]
  have he : (flightSchwartz hα hβ hε hR t : Space3 → ℂ) =
      ReceiptFarSpatial.marked (2 * Real.pi * (-t)) (fun k => radialSchwartz hα hβ hε (‖k‖ / R)) := by
    funext k
    change flightPhase t k * freqProfile α β ε R k =
      flightPhase t k * radialProfile α β ε (‖k‖ / R)
    rw [radialProfile_eq hα hβ hε (div_nonneg (norm_nonneg k) hR.le)]
    rfl
  rw [he]

private theorem flightGate_schwartz {α β ε K : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hε : 0 < ε)
    (hK : 0 < K) (t : ℝ) :
    (scalarFlight t).comp (scaledAnnularGate α β ε K) =
      schwartzOp
        (flightSchwartz hα hβ hε (by positivity : 0 < K / (2 * Real.pi)) t) := by
  apply schwartzOp_eq_for_multiplier
  intro u
  filter_upwards [scalarFlight_read t (scaledAnnularGate α β ε K u),
    scaledAnnularGate_read α β ε K u] with k hu hk
  rw [ContinuousLinearMap.comp_apply, hu, hk]
  change _ = (flightPhase t k * freqProfile α β ε (K / (2 * Real.pi)) k) * _
  rw [freqProfile, mul_assoc]

/-- Off-diagonal annular flight on scalar Lebesgue `L²`, uniform in scale
and all signed times within half of the separation. -/
theorem scaledAnnularFlight_separated {α β ε b ρ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hε : 0 < ε) (hρ : 0 < ρ) (N : ℕ) : ∃ D ≥ 0, ∀ K ≥ 2 * Real.pi, ∀ t, |t| ≤ ρ / 2 →
      ‖(exteriorProjection (b + ρ)).comp (((scalarFlight t).comp (scaledAnnularGate α β ε K)).comp
        (ContinuousLinearMap.id ℂ Spatial - exteriorProjection b))‖ ≤ D * (K ^ N)⁻¹ := by
  let χ := radialSchwartz hα hβ hε
  have hχ : support χ ⊆ Icc α β := radialProfile_support hα hβ hε
  obtain ⟨C, hC, h⟩ := PressureFillingShortFlight.annularKernel_exteriorL1 χ hα hχ hρ N
  let D := C * (2 * Real.pi) ^ N
  refine ⟨D, by dsimp [D]; positivity, ?_⟩
  intro K hK t ht
  have hK₀ : 0 < K := (by positivity : 0 < 2 * Real.pi).trans_le hK
  let R := K / (2 * Real.pi)
  have hR : 1 ≤ R := (le_div_iff₀ (by positivity)).mpr (by simpa using hK)
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  rw [flightGate_schwartz hα hβ hε hK₀]
  apply (schwartzOp_separated _).trans
  simp_rw [flightSchwartz_fourier hα hβ hε hR₀]
  refine (h R (-t) hR (by simpa using ht)).2.trans_eq ?_
  dsimp [R, D]
  rw [div_pow, div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- Rapid exterior leakage after flight of the literal two-sided scalar frequency sandwich.
The fixed collar is split at its midpoint and the annular flight uses half of its remaining
separation. -/
theorem scalar_sandwich_flight_exterior {b α β δ ε ρ : ℝ}
    (hb : 0 ≤ b) (hα : 0 < α) (hβ : 0 ≤ β) (hε : 0 < ε) (hρ : 0 < ρ) (N : ℕ) :
    ∃ D ≥ 0, ∀ K ≥ 2 * Real.pi, ∀ t, |t| ≤ ρ / 4 →
      ∀ T : Spatial →L[ℂ] Spatial, HasPositionWeylKernel (positiveSymbol b α β δ ε) K T →
      let G := scaledAnnularGate α β ε K
      let B := G.comp (T.comp G)
      ‖(exteriorProjection (b + ρ)).comp ((scalarFlight t).comp B)‖ ≤ D * (K ^ N)⁻¹ := by
  obtain ⟨C, hC, hW⟩ := positiveSymbol_exterior (δ := δ) hb hβ hε (half_pos hρ) N
  obtain ⟨A, hA, hOp⟩ := positiveSymbol_operator (α := α) (δ := δ) hb hβ hε
  obtain ⟨L, hL, hG⟩ := scaledAnnularFlight_separated (b := b + ρ / 2) hα hβ hε (half_pos hρ) N
  refine ⟨L * A + C, by positivity, ?_⟩
  intro K hK t ht T hformula
  have hK₀ : 0 < K := (by positivity : 0 < 2 * Real.pi).trans_le hK
  obtain ⟨T₀, hT₀, hT₀formula⟩ := hOp K hK₀
  have hT : ‖T‖ ≤ A := by
    have he : T = T₀ := by
      ext u : 1
      apply ext_inner_right ℂ
      intro v
      exact (hformula u v).trans (hT₀formula u v).symm
    simpa only [he] using hT₀
  let Q := exteriorProjection (b + ρ)
  let P := exteriorProjection (b + ρ / 2)
  let I := ContinuousLinearMap.id ℂ Spatial - P
  let B := scaledAnnularGate α β ε K
  let F := (scalarFlight t).comp B
  have hB : ‖B‖ ≤ 1 := scaledAnnularGate_norm ..
  have hF : ‖F‖ ≤ 1 := ((scalarFlight t).opNorm_comp_le B).trans
    (by simpa only [one_mul] using mul_le_mul (scalarFlight_norm t) hB (norm_nonneg B) zero_le_one)
  have hQ : ‖Q‖ ≤ 1 := realMultiplier_norm (exteriorIndicator_measurable _) (exteriorIndicator_bound _)
  have hsep : ‖Q.comp (F.comp I)‖ ≤ L * (K ^ N)⁻¹ := by
    have he : b + ρ / 2 + ρ / 2 = b + ρ := by ring
    have ht' : |t| ≤ (ρ / 2) / 2 := by linarith
    simpa only [Q, F, B, I, P, he] using hG K hK t ht'
  have htail : ‖P.comp T‖ ≤ C * (K ^ N)⁻¹ := hW K hK₀ T hformula
  change ‖Q.comp (F.comp (T.comp B))‖ ≤ (L * A + C) * (K ^ N)⁻¹
  have he : Q.comp (F.comp (T.comp B)) =
      (Q.comp (F.comp I)).comp (T.comp B) + (Q.comp F).comp ((P.comp T).comp B) := by
    ext u : 1
    simp only [ContinuousLinearMap.comp_apply, add_apply, I, sub_apply, ContinuousLinearMap.id_apply,
      map_sub, sub_add_cancel]
  have hTB : ‖T.comp B‖ ≤ A := (T.opNorm_comp_le B).trans
    (by simpa only [mul_one] using mul_le_mul hT hB (norm_nonneg B) hA)
  have hQB : ‖Q.comp F‖ ≤ 1 := (Q.opNorm_comp_le F).trans
    (by simpa only [one_mul] using mul_le_mul hQ hF (norm_nonneg F) zero_le_one)
  have hPTB : ‖(P.comp T).comp B‖ ≤ C * (K ^ N)⁻¹ := ((P.comp T).opNorm_comp_le B).trans
    (by simpa only [mul_one] using mul_le_mul htail hB (norm_nonneg B) (by positivity))
  rw [he]
  calc
    _ ≤ ‖(Q.comp (F.comp I)).comp (T.comp B)‖ + ‖(Q.comp F).comp ((P.comp T).comp B)‖ := norm_add_le _ _
    _ ≤ (L * (K ^ N)⁻¹) * A + 1 * (C * (K ^ N)⁻¹) := by
      apply add_le_add
      · exact ((Q.comp (F.comp I)).opNorm_comp_le (T.comp B)).trans
          (mul_le_mul hsep hTB (norm_nonneg _) (by positivity))
      · exact ((Q.comp F).opNorm_comp_le ((P.comp T).comp B)).trans
          (mul_le_mul hQB hPTB (norm_nonneg _) zero_le_one)
    _ = _ := by ring

open QG.ScalarModel.BH hiding raw mass

/-- Transfer of scalar Weyl flight to an added-leg section when the joint
exterior read admits a scalar factorization through contractions. The scalar
and physical times are related by the displayed intertwining equality. -/
theorem installedSection_exterior_of_scalar_factorization {c : Constants} (x : Realized c)
    {bodyRadius : Radius} (p : Body.Calibration bodyRadius) (a : QG.Canonical.MovingProduct.Cell) {G J : Hilbert}
    (P : x.H.E →L[ℂ] G.E) (hP : ‖P‖ ≤ 1) (S S₀ : J.E →L[ℂ] x.H.E)
    (L : Spatial →L[ℂ] G.E) (hL : ‖L‖ ≤ 1) (R : J.E →L[ℂ] Spatial) (hR : ‖R‖ ≤ 1)
    (B : Spatial →L[ℂ] Spatial) (r physicalTime scalarTime δ : ℝ)
    (hBound : ‖(exteriorProjection r).comp ((scalarFlight scalarTime).comp B)‖ ≤ δ)
    (hFactor : P.comp ((PressureLatePriceSpatial.propagateFilling x p a physicalTime).comp S₀) =
      L.comp (((exteriorProjection r).comp ((scalarFlight scalarTime).comp B)).comp R)) :
    ‖P.comp ((PressureLatePriceSpatial.propagateFilling x p a physicalTime).comp S)‖ ≤
      δ + ‖S - S₀‖ := by
  let Q := (exteriorProjection r).comp ((scalarFlight scalarTime).comp B)
  refine PressureFillingSmoothCut.shortFlight_exterior_of_section_approx x p a P hP S S₀
    physicalTime δ ?_
  rw [hFactor]
  change ‖L.comp (Q.comp R)‖ ≤ δ
  calc
    _ ≤ ‖L‖ * ‖Q.comp R‖ := L.opNorm_comp_le _
    _ ≤ ‖Q.comp R‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hL (norm_nonneg (Q.comp R))
    _ ≤ ‖Q‖ * ‖R‖ := Q.opNorm_comp_le _
    _ ≤ ‖Q‖ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hR (norm_nonneg Q)
    _ ≤ δ := hBound

end QG.Scalar.Binding.PressureFillingWeylFlight
