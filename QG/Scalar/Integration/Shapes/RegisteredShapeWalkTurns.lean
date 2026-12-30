import QG.Scalar.Integration.Shapes.RegisteredShapeOriginalWalk
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerComparisonBounds

/-! Commutation of the two actual walk interpolations on their circle resolutions. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.BH QG.Recognition
open QG.ScalarModel.BH.IdleLaw (fractional lastTurn period)
open QG.ScalarModel.Null (Harmonics)
open QG.Canonical.BH.IdleLaw (Opening)
open scoped Classical ContDiff Topology

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open QG.Scalar.Microscopic (partnerSignedIterate visitFourierCoeff visitFirstColumn_contDiff visitFirstColumn_endpoint
  visitFractional_boundedBorel visitLastTurn_contDiff visitLastTurn_endpoint visitLastTurn_boundedBorel)
open private bounded_on_circle bounded_sum_phase partnerWindow partnerWindow_mem
  phase_sum_remainder sum_phase_borel from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerComparisonBounds
open private visitAngular_fourier_tail from QG.Scalar.BlackHoles.Microscopic.Partners.VisitInterpolation
open private boundedSub bbSub from QG.Spectral.Continuous

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem circle_multiplier_commutes {K : Hilbert} (R : Spectrum K) (U T : Unitary K K)
    (hR : R.P (Ico 0 (2 * Real.pi)) = 1) (hU : R.bounded cis = unitaryOp U)
    (hT : Function.Commute T U) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hEnd : ∀ k, iteratedDeriv k f (2 * Real.pi) = iteratedDeriv k f 0)
    (hBB : IsBoundedBorel f) :
    Function.Commute T (R.bounded f) := by
  have hInv : Function.Commute T U.symm := by
    intro v
    apply U.injective
    rw [← hT (U.symm v), U.apply_symm_apply, U.apply_symm_apply]
  have hIter (z : ℤ) (v : K.E) :
      T (partnerSignedIterate U z v) = partnerSignedIterate U z (T v) := by
    cases z with
    | ofNat n => exact hT.iterate_right n v
    | negSucc n => exact hInv.iterate_right n.succ v
  let a := visitFourierCoeff f
  let u (v : K.E) (N : ℕ) :=
    ∑ q ∈ partnerWindow N, a q • partnerSignedIterate U (0 + q) v
  obtain ⟨C, _, hTail⟩ := visitAngular_fourier_tail (hf.comp contDiff_snd) (fun _ k => hEnd k) 1
  have hZero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨hSummable, hTail⟩ := hTail 0 hZero
  have h₀ : f (2 * Real.pi) = f 0 := by simpa only [iteratedDeriv_zero] using hEnd 0
  have hTrunc (N : ℕ) (v : K.E) :
      ‖R.bounded f v - u v N‖ ≤ (C / (1 + (N : ℝ))) * ‖v‖ := by
    change ‖R.bounded f v -
      ∑ q ∈ partnerWindow N, a q • partnerSignedIterate U (0 + q) v‖ ≤ _
    rw [← bounded_sum_phase R U hU a 0 (partnerWindow N)]
    have hPoly := sum_phase_borel a 0 (partnerWindow N)
    rw [← boundedSub R hBB hPoly]
    have hNonneg : 0 ≤ ∑' q : {q : ℤ // q ∉ partnerWindow N}, ‖a q.val‖ :=
      tsum_nonneg (fun q => norm_nonneg (a q.val))
    refine (bounded_on_circle R hR (bbSub hBB hPoly) hNonneg
      (fun y hy => ?_) v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
    · simpa only [a, Pi.sub_apply, Int.cast_zero, zero_mul, cis, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, one_mul] using phase_sum_remainder hf.continuous h₀ hSummable
          0 (partnerWindow N) hy
    · simpa only [a, Function.comp_apply, pow_one] using hTail (partnerWindow N) (by positivity : 0 < 1 + (N : ℝ)) (by
        intro q hq
        have hn : N ≤ q.natAbs := le_of_lt (lt_of_not_ge fun h => hq ((partnerWindow_mem N q).mpr h))
        exact add_le_add_right (Nat.cast_le.mpr hn : (N : ℝ) ≤ (q.natAbs : ℝ)) 1)
  have hLim (v : K.E) : Tendsto (u v) atTop (𝓝 (R.bounded f v)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hDen : Tendsto (fun N : ℕ => 1 + (N : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
    have hSmall : Tendsto (fun N : ℕ => C * ‖v‖ / (1 + (N : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hDen
    refine squeeze_zero (fun _ => dist_nonneg) (fun N => ?_) hSmall
    rw [dist_comm, dist_eq_norm, ← div_mul_eq_mul_div]
    exact hTrunc N v
  intro v
  apply tendsto_nhds_unique ((T.continuous.tendsto (R.bounded f v)).comp (hLim v))
  apply (hLim (T v)).congr
  intro N
  change u (T v) N = T (u v N)
  simp only [u, map_sum, map_smul, hIter]

namespace OriginalWalk

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
  {s : IdleLaw.Setting}

/-- An action commuting with the walk step commutes with its actual turn component at every age. -/
theorem turnComponent_commutes (P : OriginalWalk x H F s) (T : Unitary P.transport.K P.transport.K)
    (hT : Function.Commute T P.transport.U) (b : ℝ) (i : Fin 2) :
    Function.Commute T (P.transport.turnComponent P.turn b i) := by
  have hχ := P.shape
  have hs : ContDiff ℝ ∞ (fun u => fractional P.turn (b / period P.d) u i 0) :=
    (visitFirstColumn_contDiff hχ i).comp (contDiff_const.prodMk contDiff_id)
  exact circle_multiplier_commutes P.transport.circle P.transport.U T P.transport.spectral.1
    P.transport.spectral.2 hT hs (visitFirstColumn_endpoint P.turn (b / period P.d) i)
    (visitFractional_boundedBorel (hχ.2.1 0).continuous.measurable (b / period P.d) i 0)

/-- An action commuting with the emitted-field step commutes with every actual last-turn entry. -/
theorem lastTurn_commutes (P : OriginalWalk x H F s) (V : Unitary x.H x.H)
    (hV : @Function.Commute x.H.E V P.walk.S) (b : ℝ) (i : Fin 3) (j : Fin 2) :
    @Function.Commute x.H.E V
      (P.walk.emitted.bounded (fun u => lastTurn P.turn (b / period P.d) u i j)) := by
  let χ : ℝ → ℝ := P.turn
  let l : ℝ := b / period P.d
  let symbol : ℝ → ℂ := fun u => lastTurn χ l u i j
  have hχ : QG.ScalarModel.BH.step χ (Real.pi / 2) (3 * Real.pi / 2) := P.shape
  have hPair : ContDiff ℝ ∞ (fun u : ℝ => (l, u)) :=
    contDiff_const.prodMk contDiff_id
  have slice_smooth (G : ℝ × ℝ → ℂ) (hG : ContDiff ℝ ∞ G) :
      ContDiff ℝ ∞ (fun u => G (l, u)) := hG.comp hPair
  have hs : ContDiff ℝ ∞ symbol :=
    slice_smooth (fun z => lastTurn χ z.1 z.2 i j) (visitLastTurn_contDiff hχ i j)
  have hχm : Measurable χ := (hχ.2.1 0).continuous.measurable
  exact @circle_multiplier_commutes x.H P.walk.emitted P.walk.S V
    P.walk.dispersed.1 P.walk.dispersed.2 hV symbol hs (visitLastTurn_endpoint χ l i j)
    (visitLastTurn_boundedBorel hχm l i j)

end OriginalWalk

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting}

theorem turnComponent_commutes (P : Opening B s) (T : Unitary P.transport.K P.transport.K)
    (hT : Function.Commute T P.transport.U) (b : ℝ) (i : Fin 2) :
    Function.Commute T (P.transport.turnComponent P.turn b i) :=
  OriginalWalk.turnComponent_commutes (OriginalWalk.ofOpening P) T hT b i

theorem lastTurn_commutes (P : Opening B s) (V : Unitary x.H x.H)
    (hV : @Function.Commute x.H.E V P.walk.S) (b : ℝ) (i : Fin 3) (j : Fin 2) :
    @Function.Commute x.H.E V
      (P.walk.emitted.bounded (fun u => lastTurn P.turn (b / period P.d) u i j)) :=
  OriginalWalk.lastTurn_commutes (OriginalWalk.ofOpening P) V hV b i j

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
