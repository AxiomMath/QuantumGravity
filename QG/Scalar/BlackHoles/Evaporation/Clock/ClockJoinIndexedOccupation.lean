import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinIndexedTimeTail
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinOpticalCountSupport
import QG.Scalar.BlackHoles.Evaporation.Observations.SortedSlotAlgebra
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOccupiedCapture

/-! The indexed opening tail on the original coherent count sectors.
The occupied span is tested by contractions against arbitrary spectators. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 620000

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.BH.Driven
open QG.Witness QG.Recognition QG.Scalar.Microscopic QG.Scalar.Records
open QG.Scalar.Binding.PressureHardExterior QG.Scalar.Scattering
open scoped ComplexOrder ENNReal InnerProductSpace

namespace QG.Scalar.Evaporation.ClockJoinIndexedOccupation

open ClockJoinOneParticle ClockJoinCoherentCoordinates ClockJoinCountWindow
open ClockJoinOpticalRejection ClockJoinOpticalBudget ClockJoinOpticalCountSupport
open ClockJoinIndexedTimeTail ClockJoinCartesianIntensity
open QG.Scalar.Evaporation.TerminalRadialPacketTail (derivativeL1 Bplus_modulated)
open private generator_mono generator_one from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOccupiedCapture
open private tensorGenerator_band_eq from QG.Scalar.BlackHoles.Binding.Pressure.PressureExteriorReference
open private diag_mono diag_smul from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinTensorComparison
open private compression_le positive_of_re_inner from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinHalfThreshold
open private pairWith_left_adjoint from QG.Scalar.BlackHoles.Evaporation.Observations.SortedSlotAlgebra
open private old new length_pos from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinOneParticle
open private openingOptical_apply openingOptical_selfAdjoint
  from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinOpticalRejection
open private cartesian_diagonal_fubini scaled_diagonal smoothDatedLine
  from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinCartesianIntensity
open ClockJoinLineIntensity ClockJoinOpticalModulation ClockJoinPhysicalModulation

variable {H K L : Hilbert}

/-- The sum of the one-mode diagonals bounds a positive effect on the
whole orthonormal span, allowing arbitrary coherent coefficients. -/
theorem orthonormal_span_diag_le {ι : Type*} [Fintype ι] (u : ι → H.E)
    (hu : Orthonormal ℂ u) {A : Op H} (hA : 0 ≤ A)
    (v : H.E) (hv : v ∈ Submodule.span ℂ (Set.range u)) :
    (⟪v, A v⟫_ℂ).re ≤ (∑ i, (⟪u i, A (u i)⟫_ℂ).re) * ‖v‖ ^ 2 := by
  classical
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hv
  subst v
  have hNorm : ‖∑ i, a i • u i‖ ^ 2 = ∑ i, ‖a i‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hu.inner_sum]
    simp [Complex.sq_norm, Complex.normSq_apply]
  have hRoot (w : H.E) : (⟪w, A w⟫_ℂ).re = ‖CFC.sqrt A w‖ ^ 2 := by
    let S := CFC.sqrt A
    have hSS : S (S w) = A w := DFunLike.congr_fun (CFC.sqrt_mul_sqrt_self A hA) w
    have hInner := S.adjoint_inner_right w (S w)
    rw [(CFC.sqrt_nonneg A).isSelfAdjoint.adjoint_eq, hSS] at hInner
    rw [hInner, ← RCLike.re_eq_complex_re, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  simp_rw [hRoot]
  rw [hNorm, map_sum, mul_comm]
  simp only [map_smul]
  calc
    _ ≤ (∑ i, ‖a i‖ * ‖CFC.sqrt A (u i)‖) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      simpa only [norm_smul] using
        norm_sum_le Finset.univ (fun i => a i • CFC.sqrt A (u i))
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

private theorem eq_of_left_contractions (S : Split H K L) {v w : L.E}
    (h : ∀ z, (pairWith S z).adjoint v = (pairWith S z).adjoint w) : v = w := by
  have he : innerSL ℂ (v - w) = 0 := by
    apply onTotal (pairTotal S)
    rintro ⟨a, z⟩
    have hh := h z
    rw [← sub_eq_zero, ← map_sub] at hh
    change ⟪v - w, pairWith S z a⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_left, hh, inner_zero_left]
  have hv : ⟪v - w, v - w⟫_ℂ = 0 := DFunLike.congr_fun he (v - w)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hv)

private theorem pull_fixed_of_contractions (S : Split H K L) (P : Op H) (v : L.E)
    (h : ∀ z, P ((pairWith S z).adjoint v) = (pairWith S z).adjoint v) :
    S.left.pull P v = v := by
  apply eq_of_left_contractions S
  intro z
  rw [pairWith_left_adjoint, h]

/-- Each leg belongs to the specified one-body subspace after contraction
against arbitrary vectors on all the other legs. The vacuum is unrestricted. -/
def Occupies (T : TensorModel H) (U : Submodule ℂ H.E) :
    (n : ℕ) → (T.carrier n).E → Prop
  | 0, _ => True
  | n + 1, w =>
      (∀ z, (pairWith (T.split n) z).adjoint w ∈ U) ∧
      ∀ a, Occupies T U n ((pairWith (swapLegs (T.split n)) a).adjoint w)

private theorem tensorPower_fixed_of_occupies (T : TensorModel H) (U : Submodule ℂ H.E)
    [U.HasOrthogonalProjection] (n : ℕ) (w : (T.carrier n).E)
    (hw : Occupies T U n w) : tensorPower T U.starProjection n w = w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let S := T.split n
    have hL : S.left.pull U.starProjection w = w :=
      pull_fixed_of_contractions S _ w fun z => U.starProjection_eq_self_iff.mpr (hw.1 z)
    have hR : S.right.pull (tensorPower T U.starProjection n) w = w :=
      pull_fixed_of_contractions (swapLegs S) _ w fun a => ih _ (hw.2 a)
    change (S.left.pull U.starProjection * S.right.pull (tensorPower T U.starProjection n)) w = w
    rw [mul_apply_eq_comp, hR, hL]

/-- On the occupied sector, the diagonal of the full generator costs at
most the number of legs times the bound on the one-body subspace. -/
theorem tensorGenerator_diag_le_of_occupies (T : TensorModel H) (U : Submodule ℂ H.E)
    [U.HasOrthogonalProjection] {A : Op H} (hA : IsSelfAdjoint A) {B : ℝ}
    (hB : ∀ v ∈ U, (⟪v, A v⟫_ℂ).re ≤ B * ‖v‖ ^ 2)
    (n : ℕ) (w : (T.carrier n).E) (hw : Occupies T U n w) :
    (⟪w, tensorGenerator T A n w⟫_ℂ).re ≤ (n : ℝ) * B * ‖w‖ ^ 2 := by
  let Q : Op H := U.starProjection
  let P := tensorPower T Q n
  have hQ : IsStarProjection Q := isStarProjection_starProjection
  have hP : IsStarProjection P := tensorPower_project T hQ n
  have hfix : P w = w := tensorPower_fixed_of_occupies T U n w hw
  have hComp : Q * A * Q ≤ B • Q :=
    compression_le hQ hA fun v => hB (Q v) (U.starProjection_apply_mem v)
  have hOrder := generator_mono T hComp n
  have hQA : Q * A * Q = Q * (Q * A * Q) * Q := by
    rw [← mul_assoc Q (Q * A) Q, ← mul_assoc Q Q A, hQ.isIdempotentElem.eq,
      mul_assoc (Q * A) Q Q, hQ.isIdempotentElem.eq]
  have hQB : Q * (B • Q) * Q = Q * (B • (1 : Op H)) * Q := by
    simp only [mul_smul_comm, smul_mul_assoc, mul_one, hQ.isIdempotentElem.eq]
  have hBand {C D : Op H} (he : Q * C * Q = Q * D * Q) :
      (⟪w, tensorGenerator T C n w⟫_ℂ).re = (⟪w, tensorGenerator T D n w⟫_ℂ).re := by
    have hEq := DFunLike.congr_fun (tensorGenerator_band_eq T hQ.isIdempotentElem.eq he n) w
    change (P * tensorGenerator T C n * P) w = (P * tensorGenerator T D n * P) w at hEq
    simp only [mul_apply_eq_comp, hfix] at hEq
    have hInner (v : (T.carrier n).E) : ⟪w, P v⟫_ℂ = ⟪w, v⟫_ℂ := by
      rw [← hP.isSelfAdjoint.adjoint_eq, ContinuousLinearMap.adjoint_inner_right, hfix]
    simpa only [hInner] using congrArg (fun v => (⟪w, v⟫_ℂ).re) hEq
  calc
    _ = (⟪w, tensorGenerator T (Q * A * Q) n w⟫_ℂ).re := hBand hQA
    _ ≤ (⟪w, tensorGenerator T (B • Q) n w⟫_ℂ).re := diag_mono hOrder w
    _ = (n : ℝ) * B * ‖w‖ ^ 2 := by
      rw [hBand hQB, tensorGenerator_real_smul, generator_one, smul_smul, smul_apply,
        diag_smul, one_apply_eq_self, ← RCLike.re_eq_complex_re, ← norm_sq_eq_re_inner (𝕜 := ℂ), mul_comm B]


/-- The physical radial frequency fibre in units of the opening profile. -/
abbrev openingFibre (c : Constants) (u : PhysicalModes.E) (p : Component) (ω : Angle) :
    LineL2 :=
  (lineDilation (length_pos c)).symm (radialFubini solid (radialChart (u p)) ω)

private abbrev openingLineEffect (c : Constants) (s : IdleLaw.Setting) (b : ℝ) :=
  scaledLineCut (length_pos c) (smoothDatedLine (openingFrequency_taper s).1
    (openingFrequency_taper s).2 (r s.1 ^ (9 / 4 : ℝ)) b)

private def openingTail (c : Constants) (s : IdleLaw.Setting) (b : ℝ)
    (u : PhysicalModes.E) (p : Component) (ω : Angle) : ℝ :=
  ∫ t in Ioi (r s.1 ^ (9 / 4 : ℝ) + b),
    ‖Bplus (fun k => (openingFrequency s k : ℂ) * openingFibre c u p ω k) t‖ ^ 2

private theorem openingTail_integrable (c : Constants) (s : IdleLaw.Setting) (b : ℝ)
    (u : PhysicalModes.E) (p : Component) : Integrable (openingTail c s b u p) solid := by
  refine ((cartesian_diagonal_fubini (openingLineEffect c s b) (u p)).1).congr ?_
  exact ae_of_all _ fun ω =>
    (congrArg Complex.re (scaled_diagonal (length_pos c) _
      (radialFubini solid (radialChart (u p)) ω))).trans
        (smooth_kept_intensity_dated (openingFrequency_taper s).1
          (openingFrequency_taper s).2 _ b (openingFibre c u p ω))

private theorem openingOptical_diag (c : Constants) (s : IdleLaw.Setting) (b : ℝ)
    (u : PhysicalModes.E) :
    (⟪u, openingOptical c s b u⟫_ℂ).re = ∑ p, ∫ ω, openingTail c s b u p ω ∂solid := by
  rw [PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [openingOptical_apply]
  exact cartesian_smooth_kept_intensity (length_pos c) (openingFrequency_taper s).1
    (openingFrequency_taper s).2 _ b (u p)

private theorem openingOptical_nonneg (c : Constants) (s : IdleLaw.Setting) (b : ℝ) :
    0 ≤ openingOptical c s b := by
  apply positive_of_re_inner (openingOptical_selfAdjoint c s b)
  intro u
  rw [openingOptical_diag]
  exact Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _

/-- A physical mode with the literal mesh profile on each angular and
polarization fibre, allowing the common date and directionwise recoil phase. -/
def MatchesMeshPort {s : IdleLaw.Setting} (c : Constants) (u : PhysicalModes.E)
    (d : Mesh s) (j : ℕ) (k : ℤ) (a : Component → Angle → ℂ)
    (shift : Component → Angle → ℝ) : Prop :=
  ∀ p, ∀ᵐ ω ∂solid, ∀ᵐ q ∂volume,
    openingFibre c u p ω q = cis (-shift p ω * q) * (a p ω * IdleLaw.port d j k q)

/-- The actual physical free and momentum modulation adds its
directionwise optical shift to the matched indexed row. -/
theorem MatchesMeshPort.physicalModulation {s : IdleLaw.Setting} {c : Constants}
    {u : PhysicalModes.E} {d : Mesh s} {j : ℕ} {k : ℤ} {a : Component → Angle → ℂ}
    {shift : Component → Angle → ℝ} (h : MatchesMeshPort c u d j k a shift)
    (δ : ℝ) (X : Space3) :
    MatchesMeshPort c (ClockJoinPhysicalModulation.physicalModulation δ X u) d j k a
      (fun p ω => shift p ω + opticalShift c.length δ X ω) := by
  intro p
  have he := lineFibre_of_cartesian_phase (length_pos c) δ X (u p)
    (cartesianModulation δ X (u p)) (cartesianModulation_ae δ X (u p))
  filter_upwards [h p, he] with ω hω heω
  change openingFibre c (ClockJoinPhysicalModulation.physicalModulation δ X u) p ω =
    lineDate (opticalShift c.length δ X ω) (openingFibre c u p ω) at heω
  filter_upwards [lineDate_ae (opticalShift c.length δ X ω) (openingFibre c u p ω), hω]
    with q hq hfq
  rw [heω, hq, hfq, ← mul_assoc]
  congr 1
  unfold cis
  rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
  congr 3
  ring

private theorem Bplus_openingFibre_mesh {s : IdleLaw.Setting}
    (c : Constants) (u : PhysicalModes.E) (d : Mesh s) (j : ℕ) (k : ℤ)
    (p : Component) (ω : Angle) (a : ℂ) (shift : ℝ)
    (hm : ∀ᵐ q ∂volume,
      openingFibre c u p ω q = cis (-shift * q) * (a * IdleLaw.port d j k q))
    (t : ℝ) :
    Bplus (fun q => (openingFrequency s q : ℂ) * openingFibre c u p ω q) t =
      a * Bplus (taperedEnvelope s (IdleLaw.port d j k)) (t - shift) := by
  have he : Bplus (fun q => (openingFrequency s q : ℂ) * openingFibre c u p ω q) t =
      Bplus (fun q => cis (-shift * q) * (a * taperedEnvelope s (IdleLaw.port d j k) q)) t := by
    unfold Bplus
    congr 1
    apply integral_congr_ae
    filter_upwards [hm] with q hq
    rw [hq, taperedEnvelope]
    ring
  rw [he, Bplus_modulated]
  unfold Bplus
  simp_rw [mul_left_comm (cis _), integral_const_mul, mul_div_assoc]

/-- The explicit one-mode allowance in the original angular measure,
at frequency derivative order `n` and positive time margin. -/
def meshPortOpeningBudget {s : IdleLaw.Setting} (d : Mesh s) (j : ℕ)
    (a : Component → Angle → ℂ) (n : ℕ) (margin : ℝ) : ℝ :=
  (∑ p, ∫ ω, ‖a p ω‖ ^ 2 ∂solid) *
    ((derivativeL1 (taperedEnvelope s (IdleLaw.port d j 0)) n / Real.sqrt (2 * Real.pi)) ^ 2 *
      (margin ^ (1 - 2 * (n : ℝ)) / (2 * (n : ℝ) - 1)))

/-- The literal mesh tail times the angular squared norm bounds the
smooth one-mode opening diagonal, summed over every physical polarization. -/
theorem openingOptical_diag_le_of_meshPort {s : IdleLaw.Setting} (c : Constants)
    (b : ℝ) (u : PhysicalModes.E) (d : Mesh s) (hspacing : 0 < spacing s)
    {j : ℕ} (hj : 0 < j) (k : ℤ) (a : Component → Angle → ℂ)
    (shift : Component → Angle → ℝ)
    (hm : MatchesMeshPort c u d j k a shift)
    (ha : ∀ p, Integrable (fun ω => ‖a p ω‖ ^ 2) solid)
    {n : ℕ} (hn : 0 < n) {margin : ℝ} (hmargin : 0 < margin)
    (hcenter : ∀ p, ∀ᵐ ω ∂solid, (k : ℝ) * period d + margin ≤ r s.1 ^ (9 / 4 : ℝ) + b - shift p ω) :
    (⟪u, openingOptical c s b u⟫_ℂ).re ≤ meshPortOpeningBudget d j a n margin := by
  let B := (derivativeL1 (taperedEnvelope s (IdleLaw.port d j 0)) n / Real.sqrt (2 * Real.pi)) ^ 2 *
    (margin ^ (1 - 2 * (n : ℝ)) / (2 * (n : ℝ) - 1))
  rw [openingOptical_diag, meshPortOpeningBudget, Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [← integral_mul_const]
  apply integral_mono_ae (openingTail_integrable c s b u p) ((ha p).mul_const B)
  filter_upwards [hm p, hcenter p] with ω hω hDist
  let T := r s.1 ^ (9 / 4 : ℝ) + b
  let δ := shift p ω
  let f := fun t => ‖Bplus (taperedEnvelope s (IdleLaw.port d j k)) t‖ ^ 2
  unfold openingTail
  simp_rw [Bplus_openingFibre_mesh c u d j k p ω (a p ω) δ hω, norm_mul, mul_pow,
    integral_const_mul]
  have hPre : (fun t : ℝ => t - δ) ⁻¹' Ioi (T - δ) = Ioi T := by
    ext t
    simp
  have hTrans := (measurePreserving_sub_right (volume : Measure ℝ) δ).setIntegral_preimage_emb
    (Homeomorph.subRight δ).measurableEmbedding f (Ioi (T - δ))
  change (∫ t in (fun t : ℝ => t - δ) ⁻¹' Ioi (T - δ), f (t - δ)) =
    ∫ t in Ioi (T - δ), f t at hTrans
  rw [hPre] at hTrans
  change ‖a p ω‖ ^ 2 * (∫ t in Ioi T, f (t - δ)) ≤ ‖a p ω‖ ^ 2 * B
  rw [hTrans]
  exact mul_le_mul_of_nonneg_left (meshPort_tail_sq_le d hspacing hj k hn hmargin hDist).2
    (sq_nonneg _)

/-- The actual opening threshold leaves the canonical half-margin for
all the retained mesh indices and for a fixed linear date allowance. -/
theorem meshPort_opening_margin_eventually (K : ℝ) :
    ∀ᶠ i in atTop, ∀ s : IdleLaw.Setting, s.1 = i →
      (2 / 5 : ℝ) * r i ≤ s.2.1 → s.2.1 ≤ 3 * r i →
      ∀ (d : Mesh s) (k : ℤ) (b : ℝ), (k : ℝ) ≤ 3 * r i ^ (1 / 8 : ℝ) + 1 →
        -(K * r i) ≤ b →
        (k : ℝ) * period d + r i ^ (3 / 2 : ℝ) / 2 ≤ r i ^ (9 / 4 : ℝ) + b := by
  filter_upwards [meshPeriod_le_eventually, indexedCenter_le_eventually,
    openingThreshold_room_eventually K] with i hP hC hA s hs hLo hHi d k b hk hb
  obtain ⟨hP₀, hP₁⟩ := hP s hs hLo hHi d
  linarith only [hC (period d) hP₀ hP₁ k hk, hA, hb]

/-- The occupied condition requires membership only for each new
component of a fibre. Old components remain arbitrary. -/
abbrev NewOccupies {ι : Type*} (u : ι → PhysicalModes.E) (n : ℕ)
    (w : (physicalModel.carrier n).E) : Prop :=
  Occupies physicalModel ((Submodule.span ℂ (Set.range u)).comap
    (new (H := PhysicalModes)).toLinearMap) n w

/-- The physical new-wave count generator on the occupied subspace. -/
theorem newMarginGenerator_diag_le {ι : Type*} [Fintype ι] (u : ι → PhysicalModes.E)
    (hu : Orthonormal ℂ u) (c : Constants) (s : IdleLaw.Setting) (b : ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (hModes : (∑ i, (⟪u i, openingOptical c s b (u i)⟫_ℂ).re) ≤ B)
    (n : ℕ) (w : (physicalModel.carrier n).E) (hw : NewOccupies u n w) :
    (⟪w, newMarginGenerator c s b n w⟫_ℂ).re ≤ (n : ℝ) * B * ‖w‖ ^ 2 := by
  let V := Submodule.span ℂ (Set.range u)
  let U := V.comap (new (H := PhysicalModes)).toLinearMap
  have hV : IsClosed (V : Set PhysicalModes.E) := by
    let : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range u)
    exact Submodule.closed_of_finiteDimensional V
  have hU : IsClosed (U : Set (WaveInputs PhysicalModes).E) := hV.preimage new.continuous
  let : CompleteSpace U := hU.completeSpace_coe
  let A := openingOptical c s b
  have hA : IsSelfAdjoint (sandwich new A) :=
    ((ContinuousLinearMap.nonneg_iff_isPositive.mp (openingOptical_nonneg c s b)).adjoint_conj
      new).isSelfAdjoint
  apply tensorGenerator_diag_le_of_occupies physicalModel U hA _ n w hw
  intro v hv
  have hm : new v ∈ V := hv
  change (⟪v, new.adjoint (A (new v))⟫_ℂ).re ≤ _
  rw [ContinuousLinearMap.adjoint_inner_right]
  calc
    _ ≤ (∑ i, (⟪u i, A (u i)⟫_ℂ).re) * ‖new v‖ ^ 2 :=
      orthonormal_span_diag_le u hu (openingOptical_nonneg c s b) _ hm
    _ ≤ B * ‖new v‖ ^ 2 := mul_le_mul_of_nonneg_right hModes (sq_nonneg _)
    _ ≤ B * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (WithLp.norm_snd_le _ v) 2) hB

variable {c : Constants} (x : Realized c) (h : QG.ScalarModel.Null.Harmonics) (s : IdleLaw.Setting)

local notation "J" => openingWaveCombine x h s

/-- In a fixed count the diagonal retains the old omission and adds
at most the count times the occupied new-particle budget. -/
theorem opticalMarginIntensity_le_of_newOccupies {ι : Type*} [Fintype ι]
    (u : ι → PhysicalModes.E) (hu : Orthonormal ℂ u) (b m : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hModes : (∑ i, (⟪u i, openingOptical c s (b - m) (u i)⟫_ℂ).re) ≤ B)
    (v : (J).total.E) (n : ℕ) (hv : NewOccupies u n (physicalInputCoordinates x h s v n)) :
    let w := physicalInputCoordinates x h s v n
    opticalMarginIntensity x h s b m v n ≤
      (⟪w, oldMarginGenerator c s (b + m) n w⟫_ℂ).re + (n : ℝ) * B * ‖w‖ ^ 2 := by
  dsimp only
  rw [opticalMarginIntensity_eq_old_add_new]
  exact add_le_add le_rfl (newMarginGenerator_diag_le u hu c s (b - m) hB hModes n _ hv)

private theorem sum_count_norm_sq_le (v : (J).total.E) (cap : ℕ) :
    (∑ n ∈ Finset.range (cap + 1), ‖physicalInputCoordinates x h s v n‖ ^ 2) ≤ ‖v‖ ^ 2 := by
  let w := physicalInputCoordinates x h s v
  rw [← (physicalInputCoordinates x h s).norm_map v]
  have hn : ‖w‖ ^ 2 = ∑' n, ‖w n‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) w
  change (∑ n ∈ Finset.range (cap + 1), ‖w n‖ ^ 2) ≤ ‖w‖ ^ 2
  rw [hn]
  exact (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp w).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal) :
    Summable (fun n => ‖w n‖ ^ 2)).sum_le_tsum _ fun n _ => sq_nonneg _

/-- Summing on the supplied native count window preserves the weighted
old diagonal. Each nonnegative count weight is bounded by a common price. -/
theorem sum_opticalMarginIntensity_le_of_newOccupies {ι : Type*} [Fintype ι]
    (u : ι → PhysicalModes.E) (hu : Orthonormal ℂ u) (b m : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hModes : (∑ i, (⟪u i, openingOptical c s (b - m) (u i)⟫_ℂ).re) ≤ B)
    (v : (J).total.E) (cap : ℕ)
    (hv : ∀ n ≤ cap, NewOccupies u n (physicalInputCoordinates x h s v n))
    (weight : ℕ → ℝ) {W : ℝ} (hW : 0 ≤ W)
    (hWeight : ∀ n ≤ cap, 0 ≤ weight n ∧ weight n ≤ W) :
    let w := physicalInputCoordinates x h s v
    (∑ n ∈ Finset.range (cap + 1), weight n * opticalMarginIntensity x h s b m v n) ≤
      (∑ n ∈ Finset.range (cap + 1), weight n *
        (⟪w n, oldMarginGenerator c s (b + m) n (w n)⟫_ℂ).re) +
      (W * (cap : ℝ) * B) * ‖v‖ ^ 2 := by
  let w := physicalInputCoordinates x h s v
  have hSum : (∑ n ∈ Finset.range (cap + 1), W * (cap : ℝ) * B * ‖w n‖ ^ 2) ≤
      (W * (cap : ℝ) * B) * ‖v‖ ^ 2 := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_count_norm_sq_le x h s v cap) (by positivity)
  calc
    _ ≤ ∑ n ∈ Finset.range (cap + 1),
        (weight n * (⟪w n, oldMarginGenerator c s (b + m) n (w n)⟫_ℂ).re +
          W * (cap : ℝ) * B * ‖w n‖ ^ 2) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hn' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have hwt := hWeight n hn'
      refine (mul_le_mul_of_nonneg_left
        (opticalMarginIntensity_le_of_newOccupies x h s u hu b m hB hModes v n (hv n hn'))
        hwt.1).trans ?_
      change weight n * ((⟪w n, oldMarginGenerator c s (b + m) n (w n)⟫_ℂ).re +
        ↑n * B * ‖w n‖ ^ 2) ≤ weight n * (⟪w n, oldMarginGenerator c s (b + m) n (w n)⟫_ℂ).re +
          W * ↑cap * B * ‖w n‖ ^ 2
      rw [mul_add, add_le_add_iff_left, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul hwt.2 (Nat.cast_le.mpr hn') (Nat.cast_nonneg _) hW) hB) (sq_nonneg _)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact add_le_add le_rfl hSum

/-- The packed-read weighting gives the squared native ceiling for the
new-wave contribution on the original complete input. -/
theorem packed_opticalMarginIntensity_le_of_newOccupies {ι : Type*} [Fintype ι]
    (u : ι → PhysicalModes.E) (hu : Orthonormal ℂ u) (b m : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hModes : (∑ i, (⟪u i, openingOptical c s (b - m) (u i)⟫_ℂ).re) ≤ B)
    (v : (J).total.E) (cap : ℕ)
    (hv : ∀ n ≤ cap, NewOccupies u n (physicalInputCoordinates x h s v n)) :
    let w := physicalInputCoordinates x h s v
    (∑ n ∈ Finset.range (cap + 1), (16 * (n : ℝ)) * opticalMarginIntensity x h s b m v n) ≤
      (∑ n ∈ Finset.range (cap + 1), (16 * (n : ℝ)) *
        (⟪w n, oldMarginGenerator c s (b + m) n (w n)⟫_ℂ).re) +
      (16 * (cap : ℝ) ^ 2 * B) * ‖v‖ ^ 2 := by
  have he : (16 * (cap : ℝ)) * (cap : ℝ) * B = 16 * (cap : ℝ) ^ 2 * B := by ring
  simpa only [he] using sum_opticalMarginIntensity_le_of_newOccupies x h s
    u hu b m hB hModes v cap hv (fun n => 16 * (n : ℝ)) (by positivity) fun n hn =>
      ⟨by positivity, mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (by norm_num)⟩


/-- A native cutoff that fixes the input makes every higher count
contribution vanish in the original optical chart. -/
theorem opticalMarginIntensity_eq_zero_above_cutoff (b m : ℝ) (v : (J).total.E)
    (cap n : ℕ) (hv : nativeJointCutoff x h s cap v = v) (hn : cap < n) :
    opticalMarginIntensity x h s b m v n = 0 := by
  simp [opticalMarginIntensity, physicalInputCoordinates_supported x h s cap n hn v hv]

/-- The literal indexed mesh budgets supply the new part of the
packed-read bound. Membership of the reached contraction fibres and
the spectral matches to the installed modes are explicit inputs. -/
theorem packed_opticalMarginIntensity_le_of_meshPorts {ι : Type*} [Fintype ι]
    (u : ι → PhysicalModes.E) (hu : Orthonormal ℂ u) (b m : ℝ)
    (d : Mesh s) (hspacing : 0 < spacing s) (j : ι → ℕ) (k : ι → ℤ)
    (hj : ∀ i, 0 < j i) (a : ι → Component → Angle → ℂ)
    (shift : ι → Component → Angle → ℝ)
    (hm : ∀ i, MatchesMeshPort c (u i) d (j i) (k i) (a i) (shift i))
    (ha : ∀ i p, Integrable (fun ω => ‖a i p ω‖ ^ 2) solid)
    {order : ℕ} (ho : 0 < order) {margin : ℝ} (hmargin : 0 < margin)
    (hcenter : ∀ i p, ∀ᵐ ω ∂solid,
      (k i : ℝ) * period d + margin ≤ r s.1 ^ (9 / 4 : ℝ) + (b - m) - shift i p ω)
    (v : (J).total.E) (cap : ℕ)
    (hv : ∀ n ≤ cap, NewOccupies u n (physicalInputCoordinates x h s v n)) :
    let w := physicalInputCoordinates x h s v
    (∑ n ∈ Finset.range (cap + 1), (16 * (n : ℝ)) * opticalMarginIntensity x h s b m v n) ≤
      (∑ n ∈ Finset.range (cap + 1), (16 * (n : ℝ)) *
        (⟪w n, oldMarginGenerator c s (b + m) n (w n)⟫_ℂ).re) +
      (16 * (cap : ℝ) ^ 2 * ∑ i, meshPortOpeningBudget d (j i) (a i) order margin) * ‖v‖ ^ 2 := by
  let B := ∑ i, meshPortOpeningBudget d (j i) (a i) order margin
  have hModes : (∑ i, (⟪u i, openingOptical c s (b - m) (u i)⟫_ℂ).re) ≤ B :=
    Finset.sum_le_sum fun i _ => openingOptical_diag_le_of_meshPort c (b - m) (u i) d hspacing
      (hj i) (k i) (a i) (shift i) (hm i) (ha i) ho hmargin (hcenter i)
  have hA := ContinuousLinearMap.nonneg_iff_isPositive.mp (openingOptical_nonneg c s (b - m))
  have hB : 0 ≤ B := le_trans
    (Finset.sum_nonneg fun i _ => hA.re_inner_nonneg_right (u i)) hModes
  exact packed_opticalMarginIntensity_le_of_newOccupies x h s u hu b m hB hModes v cap hv

end QG.Scalar.Evaporation.ClockJoinIndexedOccupation
