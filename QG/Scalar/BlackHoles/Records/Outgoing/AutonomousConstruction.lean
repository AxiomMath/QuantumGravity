import QG.Scalar.BlackHoles.Records.Outgoing.ClockProjectionResidual
import QG.Scalar.BlackHoles.Records.Outgoing.AutonomousSpectrum
import QG.Spectral.Translations

/-! The actual coupled generator for a paid schedule on a fixed bare carrier. -/

noncomputable section

open MeasureTheory Set
open scoped Classical InnerProductSpace ComplexConjugate ComplexOrder

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition Witness

variable {R : ℝ} {G H : Hilbert}

/-- The Fourier compression has exactly the entries of the installed
schedule on every pair of dial modes. -/
theorem scheduleCompression_entry (D : Dial R) (parts : Split G D.H H)
    (K : ℝ → Op G) (hK : Continuous K) {L : ℝ} (hL : ∀ q, ‖K q‖ ≤ L)
    (U : Iso H (ClockL2 G))
    (hU : ∀ a v, (U (parts.pair v a) : ℝ → G.E) =ᵐ[volume]
      fun q => dialFourierIso D (D.T / 2) 0 a q • v)
    (i j : Fin (dimension R D.T)) (u v : G.E) :
    ⟪parts.pair u (ket i), sandwich U.toContinuousLinearMap
      (clockMultiply K hK hL) (parts.pair v (ket j))⟫_ℂ =
        ⟪u, cutoff K D.T i.val j.val v⟫_ℂ := by
  symm
  rw [sandwichEntry, L2.inner_def]
  let T := D.T
  let s : ℂ := (Real.sqrt T : ℂ)⁻¹
  let F (j : Fin (dimension R T)) (q : ℝ) := s * cis (modePrice T j.val * q)
  let W (v : G.E) (j : Fin (dimension R T)) := U (parts.pair v (ket j))
  have hmode (v : G.E) (j : Fin (dimension R T)) :
      (W v j : ℝ → G.E) =ᵐ[volume]
        fun q => (Ioc 0 T).indicator (fun q => F j q • v) q := by
    filter_upwards [hU (ket j) v, dialFourierModeL2_ae D (T / 2) 0 j] with q ha hb
    change U (parts.pair v (ket j)) q = _
    rw [ha, dialFourierIso_ket]
    change dialFourierModeL2 D (T / 2) 0 j q • v = _
    rw [hb]
    unfold dialFourierMode
    change ((Ioc (T / 2 - T / 2) (T / 2 + T / 2)).indicator _) q • v = _
    rw [sub_self, add_halves]
    by_cases hq : q ∈ Ioc 0 T
    · rw [indicator_of_mem hq, indicator_of_mem hq, add_zero]
    · rw [indicator_of_notMem hq, indicator_of_notMem hq, zero_smul]
  have hs : conj s * s = (T : ℂ)⁻¹ := by
    dsimp only [s]
    rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt D.pos.le]
  have hphase (q : ℝ) : conj (F i q) * F j q =
      (T : ℂ)⁻¹ * cis ((modePrice T j.val - modePrice T i.val) * q) := by
    simp only [F, map_mul]
    rw [show (conj s * conj (cis (modePrice T i.val * q))) *
        (s * cis (modePrice T j.val * q)) =
        (conj s * s) * (conj (cis (modePrice T i.val * q)) * cis (modePrice T j.val * q)) by ring,
      hs, dial_phase_difference]
  let g (q : ℝ) := cis ((modePrice T j.val - modePrice T i.val) * q) • K q v

  unfold cutoff
  change ⟪u, T⁻¹ • (∫ q in (0 : ℝ)..T, g q)⟫_ℂ =
    ∫ q : ℝ, ⟪W u i q, clockMultiply K hK hL (W v j) q⟫_ℂ
  have hread :
      (∫ q : ℝ, ⟪W u i q, clockMultiply K hK hL (W v j) q⟫_ℂ) =
      ∫ q : ℝ, (Ioc 0 T).indicator (fun q => (T : ℂ)⁻¹ * ⟪u, g q⟫_ℂ) q := by
    apply integral_congr_ae
    filter_upwards [hmode u i, hmode v j, clockMultiply_ae K hK hL (W v j)] with q ha hb hc
    rw [hc, ha, hb]
    by_cases hq : q ∈ Ioc 0 T
    · rw [indicator_of_mem hq, indicator_of_mem hq, indicator_of_mem hq, map_smul,
        inner_smul_left, inner_smul_right, ← mul_assoc, hphase]
      dsimp only [g]
      rw [inner_smul_right, mul_assoc]
    · simp only [indicator_of_notMem hq, inner_zero_left]
  rw [hread, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le D.pos.le,
    intervalIntegral.integral_const_mul, ← Complex.coe_smul, inner_smul_right, Complex.ofReal_inv]
  have hphase' : Continuous (fun q : ℝ => cis ((modePrice T j.val - modePrice T i.val) * q)) := by
    unfold cis
    fun_prop
  have hgi : IntervalIntegrable g volume 0 T :=
    (hphase'.smul (hK.clm_apply continuous_const)).intervalIntegrable 0 T
  have hc := (innerSL ℂ u).intervalIntegral_comp_comm hgi
  exact congrArg ((T : ℂ)⁻¹ * ·) hc.symm

private theorem nonneg_of_rightInner {T : Op H} (h : ∀ u, 0 ≤ ⟪u, T u⟫_ℂ) : 0 ≤ T := by
  apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
  apply (ContinuousLinearMap.isPositive_iff_complex T).mpr
  intro u
  have hu := Complex.nonneg_iff.mp (h u)
  change ((⟪T u, u⟫_ℂ).re : ℂ) = ⟪T u, u⟫_ℂ ∧ 0 ≤ (⟪T u, u⟫_ℂ).re
  rw [show ⟪T u, u⟫_ℂ = conj ⟪u, T u⟫_ℂ from (inner_conj_symm _ _).symm,
    Complex.conj_re]
  exact ⟨Complex.ext rfl (by rw [Complex.ofReal_im, Complex.conj_im, ← hu.2, neg_zero]), hu.1⟩

theorem installedTick_nonneg (D : Dial R) (parts : Split G D.H H) :
    0 ≤ parts.right.pull (tick D) := by
  apply nonneg_of_rightInner
  intro u
  rw [tick, map_sum]
  simp only [sum_apply, inner_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  have hp : IsStarProjection ((swapLegs parts).left.pull (diag j)) :=
    split_left_projection (swapLegs parts)
      (InnerProductSpace.isStarProjection_rankOne_self ((EuclideanSpace.basisFun _ ℂ).norm_eq_one j))
  change IsStarProjection (parts.right.pull (diag j)) at hp
  rw [← Complex.coe_smul, map_smul, smul_apply, inner_smul_right]
  change 0 ≤ (modePrice D.T j.val : ℂ) * ev u (parts.right.pull (diag j))
  rw [projectionEv hp, ← Complex.ofReal_mul]
  have hT := D.pos
  unfold modePrice
  exact_mod_cast (show 0 ≤ (2 * Real.pi * j.val / D.T) * ‖parts.right.pull (diag j) u‖ ^ 2 by positivity)

theorem scheduleCompression_nonneg (K : ℝ → Op G) (hK : Continuous K)
    {L : ℝ} (hL : ∀ q, ‖K q‖ ≤ L) (hp : ∀ q, 0 ≤ K q)
    (U : Iso H (ClockL2 G)) :
    0 ≤ sandwich U.toContinuousLinearMap (clockMultiply K hK hL) := by
  apply nonneg_of_rightInner
  intro u
  rw [sandwichEntry, L2.inner_def]
  have hread : (∫ q : ℝ, ⟪U u q, clockMultiply K hK hL (U u) q⟫_ℂ) =
      ∫ q : ℝ, ⟪U u q, K q (U u q)⟫_ℂ := by
    apply integral_congr_ae
    filter_upwards [clockMultiply_ae K hK hL (U u)] with q hq
    rw [hq]
  change 0 ≤ (∫ q : ℝ, ⟪U u q, clockMultiply K hK hL (U u) q⟫_ℂ)
  rw [hread]
  have hpq (q : ℝ) : 0 ≤ ⟪U u q, K q (U u q)⟫_ℂ :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (hp q)).inner_nonneg_right _
  have him : (∫ q : ℝ, ⟪U u q, K q (U u q)⟫_ℂ).im = 0 := by
    by_cases hi : Integrable (fun q : ℝ => ⟪U u q, K q (U u q)⟫_ℂ) volume
    · have he : (∫ q : ℝ, (⟪U u q, K q (U u q)⟫_ℂ).im) =
          (∫ q : ℝ, ⟪U u q, K q (U u q)⟫_ℂ).im := integral_im hi
      rw [← he]
      exact integral_eq_zero_of_ae (ae_of_all _ fun q => (Complex.nonneg_iff.mp (hpq q)).2.symm)
    · rw [integral_undef hi, Complex.zero_im]
  have hre : 0 ≤ (∫ q : ℝ, ⟪U u q, K q (U u q)⟫_ℂ).re := by
    by_cases hi : Integrable (fun q : ℝ => ⟪U u q, K q (U u q)⟫_ℂ) volume
    · have he : (∫ q : ℝ, (⟪U u q, K q (U u q)⟫_ℂ).re) =
          (∫ q : ℝ, ⟪U u q, K q (U u q)⟫_ℂ).re := integral_re hi
      rw [← he]
      exact integral_nonneg fun q => (Complex.le_def.mp (hpq q)).1
    · rw [integral_undef hi, Complex.zero_re]
  exact Complex.le_def.mpr ⟨by simpa only [Complex.zero_re] using hre,
    by simpa only [Complex.zero_im] using him.symm⟩

def spectralWait (S : Spectrum H) (t : ℝ) : Unitary H H :=
  QG.Spectral.unitaryPhase S (forwardBB 1 t) (by
    ext e
    change conj (forward 1 t e) * forward 1 t e = 1
    rw [mul_comm, Complex.mul_conj, ← Complex.sq_norm, forwardNorm]
    norm_num)

variable {c : Constants} {x : Realized c} {d : Mesh} {E : Base x d R}

/-- Construct the autonomous clock on the supplied physical bare carrier.
Its total spectral generator is the positive clock tick plus the literal
Fourier-compressed schedule, on the unchanged maximal bare graph. -/
def autonomousEngineOfBare (D : Dial R) (parts : Split E.kit.H D.H H)
    (stop : ℝ) (hstop : loadTime R + 3 < stop ∧ 2 * stop < D.T)
    (K : ℝ → Op E.kit.H)
    (hK : (∀ q, 0 ≤ K q) ∧ Continuous K ∧ tsupport K ⊆ Icc (loadTime R) stop)
    (B : Spectrum H) (hB : B.nonnegative)
    (hbare : ∀ t v a, B.bounded (forward 1 t) (parts.pair v a) =
      parts.pair (E.kit.free (c.length * t) v) a) : Engine E := by
  have hsupport : HasCompactSupport K :=
    isCompact_Icc.of_isClosed_subset isClosed_closure hK.2.2
  let bounded := hsupport.exists_bound_of_continuous hK.2.1
  let L := bounded.choose
  let hL := bounded.choose_spec
  let embedding := dialFourierSpectator D (D.T / 2) 0 (swapLegs parts)
  let U := embedding.choose
  let hU := embedding.choose_spec.1
  let V := sandwich U.toContinuousLinearMap (clockMultiply K hK.2.1 hL)
  let P := parts.right.pull (tick D)
  let total := autonomousSpectrum_of_nonnegative B hB (P + V)
    (add_nonneg (installedTick_nonneg D parts) (scheduleCompression_nonneg K hK.2.1 hL hK.1 U))
  let S := total.choose
  let hS := total.choose_spec.2
  let I : Iso x.H H :=
    { toLinearMap := (pairWith parts D.state).toLinearMap.comp E.install.toLinearMap
      norm_map' := fun v => by
        change ‖parts.pair (E.install v) D.state‖ = ‖v‖
        rw [pairNorm, D.initial.1, mul_one, E.install.norm_map] }
  exact {
    dial := D
    H := H
    parts := parts
    stop := stop
    after := hstop
    schedule := K
    positive := hK
    control := V
    compressed := scheduleCompression_entry D parts K hK.2.1 hL U hU
    base := B
    sum := hbare
    total := S
    aut := fun v z => by rw [hS, add_apply, sub_add_eq_sub_sub]
    evolution := spectralWait S
    wait := fun _ _ => rfl
    start := I
    independent := fun _ => rfl
  }

end QG.Scalar.Records
