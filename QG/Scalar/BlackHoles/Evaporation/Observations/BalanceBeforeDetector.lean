import QG.Scalar.BlackHoles.Evaporation.Observations.BalancePhysicalAssembly
import QG.Scalar.Fields.Occupation.LocalizerSum

/-! The nonclock before range and its clipped original-frequency prices. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Evaporation

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Boson QG.Recognition
open QG.ScalarModel.BH.IdleLaw (goodClock projectBetween)
open QG.Canonical.BH.IdleLaw (Link Placement Table Live Chart priceWindow detector)
open QG.Canonical.BH.OldSource (clipped)
open QG.Scalar.Fields (bounded_commutes_of_events)
open private measurable_frequencyAt measurable_clockParticles coordinateMask
  coordinateMask_eq_zero_iff fockSectors balanceCoordinate from QG.Scalar.BlackHoles.Evaporation.Observations.BalanceWindow
open private balanceAtomSpace_le_window starProjection_commutes_of_preserves
  from QG.Scalar.BlackHoles.Evaporation.Observations.BalanceAtomRead
open private realBounded_nonneg from QG.Scalar.Fields.Occupation.LocalizerSum

variable {c : Constants}

private def beforeEvent (c : Constants) (R : ℝ) (q : WaveIndex) : Set (Shell q.1) :=
  {k | ¬goodClock c R k q.2 ∧ (q.1 : ℝ) ≤ R^5 ∧ Body.energy c k ≤ R^5}

private theorem beforeEvent_measurable (c : Constants) (R : ℝ) (q : WaveIndex) :
    MeasurableSet (beforeEvent c R q) := by
  have hE : Measurable (fun k : Shell q.1 => Body.energy c k) :=
    Finset.measurable_sum _ (fun i _ => measurable_frequencyAt c i)
  have hgood : Measurable (fun k : Shell q.1 => goodClock c R k q.2) :=
    (measurable_of_countable (fun I : Finset (Fin q.1) =>
      (I.filter fun i => q.2 i ≠ sc).card = 16 ∧ (I.filter fun i => q.2 i = sc).card ≤ 1)).comp
      (measurable_clockParticles c R q.2)
  have hEcut : Measurable (fun k : Shell q.1 => Body.energy c k ≤ R^5) :=
    (measurableSet_Iic.preimage hE).mem
  exact (hgood.not.and (measurable_const.and hEcut)).setOf

private def beforeRejectedCoordinate (x : Realized c) (R : ℝ) (q : WaveIndex) :
    x.H.E →L[ℂ] Lp ℂ 2 (waveMeasure q) :=
  (coordinateMask (beforeEvent_measurable c R q).compl).comp (balanceCoordinate x q)

private theorem beforeRejectedCoordinate_zero (x : Realized c) (R : ℝ) (q : WaveIndex)
    (v : x.H.E) :
    beforeRejectedCoordinate x R q v = 0 ↔
      ∀ᵐ k ∂waveMeasure q, x.F.wave q.1 v k q.2 ≠ 0 → k ∈ beforeEvent c R q := by
  change coordinateMask (beforeEvent_measurable c R q).compl (balanceCoordinate x q v) = 0 ↔ _
  rw [coordinateMask_eq_zero_iff]
  have hq : balanceCoordinate x q v =ᵐ[waveMeasure q] (fun k => x.F.wave q.1 v k q.2) :=
    (fockSectors x).coordinate_ae q v
  constructor
  · intro hv
    filter_upwards [hq, hv] with k he hk hne
    by_contra hbad
    exact hne (he ▸ hk hbad)
  · intro hv
    filter_upwards [hq, hv] with k he hk hbad
    rw [he]
    by_contra hne
    exact hbad (hk hne)

/-- The closed Fock subspace selected by the nonclock alternative and the
particle-number and total-energy ceilings. -/
def balanceBeforeDetectorSpace (x : Realized c) (R : ℝ) : Submodule ℂ x.H.E :=
  ⨅ q : WaveIndex, (beforeRejectedCoordinate x R q).ker

theorem balanceBeforeDetectorSpace_closed (x : Realized c) (R : ℝ) :
    IsClosed (balanceBeforeDetectorSpace x R : Set x.H.E) := by
  rw [balanceBeforeDetectorSpace, Submodule.coe_iInf]
  exact isClosed_iInter fun q => (beforeRejectedCoordinate x R q).isClosed_ker

theorem balanceBeforeDetectorSpace_mem (x : Realized c) (R : ℝ) (v : x.H.E) :
    v ∈ balanceBeforeDetectorSpace x R ↔
      ∀ n, ∀ᵐ k ∂volume, ∀ j, x.F.wave n v k j ≠ 0 →
        ¬goodClock c R k j ∧ (n : ℝ) ≤ R^5 ∧ Body.energy c k ≤ R^5 := by
  simp only [balanceBeforeDetectorSpace, Submodule.mem_iInf, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe]
  constructor
  · intro hv n
    exact ae_all_iff.mpr fun j =>
      (beforeRejectedCoordinate_zero x R ⟨n,j⟩ v).mp (hv ⟨n,j⟩)
  · intro hv q
    exact (beforeRejectedCoordinate_zero x R q v).mpr ((hv q.1).mono fun k hk => hk q.2)

private instance (x : Realized c) (R : ℝ) : CompleteSpace (balanceBeforeDetectorSpace x R) :=
  (balanceBeforeDetectorSpace_closed x R).completeSpace_coe

/-- The before projection on the physical Fock space. -/
def balanceBeforeDetectorProjection (x : Realized c) (R : ℝ) : Op x.H :=
  (balanceBeforeDetectorSpace x R).starProjection

theorem balanceBeforeDetectorProjection_fixed (x : Realized c) (R : ℝ) (v : x.H.E) :
    balanceBeforeDetectorProjection x R v = v ↔
      ∀ n, ∀ᵐ k ∂volume, ∀ j, x.F.wave n v k j ≠ 0 →
        ¬goodClock c R k j ∧ (n : ℝ) ≤ R^5 ∧ Body.energy c k ≤ R^5 :=
  Submodule.starProjection_eq_self_iff.trans (balanceBeforeDetectorSpace_mem x R v)

private theorem beforeProjection_star (x : Realized c) (R : ℝ) :
    IsStarProjection (balanceBeforeDetectorProjection x R) :=
  ⟨(balanceBeforeDetectorSpace x R).isIdempotentElem_starProjection,
    isSelfAdjoint_starProjection (balanceBeforeDetectorSpace x R)⟩

private theorem fock_orthogonal_of_disjoint {x : Realized c} {u v : x.H.E}
    (h : ∀ n, ∀ᵐ k ∂volume, ∀ j, x.F.wave n u k j = 0 ∨ x.F.wave n v k j = 0) :
    ⟪u,v⟫_ℂ = 0 := by
  apply (x.F.inner u v).unique
  refine (hasSum_zero (α := ℂ) (β := ℕ)).congr_fun fun n => ?_
  change sectorInner (x.F.wave n u) (x.F.wave n v) = 0
  unfold sectorInner
  apply integral_eq_zero_of_ae
  filter_upwards [h n] with k hk
  exact Finset.sum_eq_zero fun j _ => by rcases hk j with hz | hz <;> simp [hz]

section Assembly

variable {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {r₀ : Radius} {p : Body.Calibration r₀} {Y : Body.Assignment f p}
  {T : Table B} {D : Placement Y T} {L : Chart D}

theorem balanceBeforeDetectorSpace_apart (N : Link D L) (R : ℝ) (s : Live B) (m : ℕ) :
    balanceBeforeDetectorSpace x R ⟂ balanceAtomSpace N R s m := by
  apply Submodule.isOrtho_iff_inner_eq.mpr
  intro u hu v hv
  have hus := (balanceBeforeDetectorSpace_mem x R u).mp hu
  have hvs : detector R s v := ((balanceWindowSpace_mem N R s v).mp
    (balanceAtomSpace_le_window N R s m hv)).2
  apply fock_orthogonal_of_disjoint
  intro n
  filter_upwards [hus n, hvs n] with k hU hV j
  by_cases hu0 : x.F.wave n u k j = 0
  · exact Or.inl hu0
  · right
    by_contra hv0
    exact (hU j hu0).1 (hV j hv0).2.2.1

/-- The closed nonclock range supplies the before input of the assembly. -/
def balanceBeforeDetector (N : Link D L) (R : ℝ) : BalanceBeforeSpace N R where
  space := balanceBeforeDetectorSpace x R
  closed := balanceBeforeDetectorSpace_closed x R
  apart s m _ := balanceBeforeDetectorSpace_apart N R s m

theorem balanceBeforeDetector_projection (N : Link D L) (R : ℝ) :
    (balanceBeforeDetector N R).ranges.before = balanceBeforeDetectorProjection x R := rfl

end Assembly

/-- A state entirely on one good-clock shell has zero before reading. -/
theorem balanceBeforeDetector_vacancy {x : Realized c} (R : ℝ) (n : ℕ) (v : x.H.E)
    (hgood : ∀ᵐ k ∂volume, ∀ j, x.F.wave n v k j ≠ 0 → goodClock c R k j)
    (hzero : ∀ m, m ≠ n → x.F.wave m v =ᵐ[volume] 0) :
    balanceBeforeDetectorProjection x R v = 0 := by
  apply (Submodule.starProjection_apply_eq_zero_iff _).mpr
  intro u hu
  have hus := (balanceBeforeDetectorSpace_mem x R u).mp hu
  apply fock_orthogonal_of_disjoint
  intro m
  by_cases hm : m = n
  · subst m
    filter_upwards [hus n, hgood] with k hU hV j
    by_cases hu0 : x.F.wave n u k j = 0
    · exact Or.inl hu0
    · right
      by_contra hv0
      exact (hU j hu0).1 (hV j hv0)
  · filter_upwards [hzero m hm] with k hk j
    exact Or.inr (by simp [hk])

section Prices

variable {x : Realized c}

private theorem before_commutes_event (R : ℝ) (A : Spectrum x.H)
    {a : ∀ n, Shell n → Spins n → ℝ} (hA : diagonal x A a)
    (S : Set ℝ) (hS : MeasurableSet S) :
    Commute (balanceBeforeDetectorProjection x R) (A.P S) := by
  apply starProjection_commutes_of_preserves (A.symm S hS)
  intro v hv
  have hs := (balanceBeforeDetectorSpace_mem x R v).mp hv
  apply (balanceBeforeDetectorSpace_mem x R (A.P S v)).mpr
  intro n
  filter_upwards [hA S hS n v, hs n] with k ha hv' j
  rw [ha j]
  by_cases ha' : a n k j ∈ S
  · simpa only [ite_eq_left ha'] using hv' j
  · simp [ha']

private theorem diagonalPair_events (A C : Spectrum x.H)
    {a b : ∀ n, Shell n → Spins n → ℝ}
    (hA : diagonal x A a) (hC : diagonal x C b)
    (S U : Set ℝ) (hS : MeasurableSet S) (hU : MeasurableSet U) :
    Commute (A.P S) (C.P U) := by
  apply ContinuousLinearMap.ext
  intro v
  change A.P S (C.P U v) = C.P U (A.P S v)
  apply ext_inner_left ℂ
  intro w
  apply (x.F.inner w (A.P S (C.P U v))).unique
  refine (x.F.inner w (C.P U (A.P S v))).congr_fun fun n => ?_
  apply sectorInner_congr EventuallyEq.rfl
  filter_upwards [hA S hS n (C.P U v), hC U hU n (A.P S v), hA S hS n v, hC U hU n v]
    with k hAC hCA ha hc
  funext j
  rw [hAC j, hCA j, ha j, hc j]
  by_cases hs : a n k j ∈ S <;> by_cases ht : b n k j ∈ U <;> simp [hs, ht]

private theorem beforeClip_bounds {R : ℝ} (hR : 0 ≤ R) (e : ℝ) :
    0 ≤ clipped R e ∧ clipped R e ≤ R^5 :=
  ⟨le_min (pow_nonneg hR _) (le_max_left _ _), min_le_left _ _⟩

private theorem beforeClip_borel {R : ℝ} (hR : 0 ≤ R) :
    IsBoundedBorel (fun e => (clipped R e : ℂ)) := by
  refine ⟨(measurable_const.min (measurable_const.max measurable_id)).complex_ofReal, R^5, ?_⟩
  intro e
  rw [Complex.norm_real, Real.norm_of_nonneg (beforeClip_bounds hR e).1]
  exact (beforeClip_bounds hR e).2

/-- The compressed original price, in precisely the clipping convention of
`Balance.original`. -/
def balanceBeforePrice (x : Realized c) (R : ℝ) (A : Spectrum x.H) : Op x.H :=
  A.bounded (fun e => ↑(clipped R e)) * balanceBeforeDetectorProjection x R

theorem balanceBeforePrice_original (x : Realized c) (R : ℝ) (A : Spectrum x.H)
    (v : x.H.E) (hv : balanceBeforeDetectorProjection x R v = v) :
    balanceBeforePrice x R A v = A.bounded (fun e => ↑(clipped R e)) v := by
  change A.bounded (fun e => ↑(clipped R e)) (balanceBeforeDetectorProjection x R v) = _
  rw [hv]

/-- A diagonal physical spectral price is positive and bounded on the exact
before range, including the zero vector and the full orthogonal complement. -/
theorem balanceBeforePrice_read {R : ℝ} (hR : 0 ≤ R) (A : Spectrum x.H)
    {a : ∀ n, Shell n → Spins n → ℝ} (hA : diagonal x A a) :
    projectBetween (balanceBeforePrice x R A) (balanceBeforeDetectorProjection x R) (R^5) := by
  let P := balanceBeforeDetectorProjection x R
  let G := A.bounded (fun e => (clipped R e : ℂ))
  have hP : IsStarProjection P := beforeProjection_star x R
  have hGP : Commute P G :=
    bounded_commutes_of_events A P (before_commutes_event R A hA) (beforeClip_borel hR)
  have hGpos : G.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp
    (realBounded_nonneg A (beforeClip_borel hR) (fun e => (beforeClip_bounds hR e).1))
  have hfact : P.adjoint * G * P = G * P := by
    rw [hP.isSelfAdjoint.adjoint_eq, hGP.eq, mul_assoc, hP.isIdempotentElem.eq]
  have hp : (G * P).IsPositive := hfact ▸ hGpos.adjoint_conj P
  refine ⟨hp.isSelfAdjoint, ContinuousLinearMap.nonneg_iff_isPositive.mpr hp, ?_, ?_⟩
  · change (G * P) * P = G * P
    rw [mul_assoc, hP.isIdempotentElem.eq]
  · have hG : ‖G‖ ≤ R^5 :=
      boundedNorm A (beforeClip_borel hR) (pow_nonneg hR _)
        (fun e => by
          rw [Complex.norm_real, Real.norm_of_nonneg (beforeClip_bounds hR e).1]
          exact (beforeClip_bounds hR e).2)
    change ‖G * P‖ ≤ R^5
    exact (norm_mul_le _ _).trans
      (((mul_le_mul_of_nonneg_left hP.norm_le (norm_nonneg G)).trans_eq (mul_one _)).trans hG)

/-- Diagonal charges share the capped physical before projection and their
compressed clips commute. -/
theorem balanceBeforePrice_commutes {R : ℝ} (hR : 0 ≤ R) (A C : Spectrum x.H)
    {a b : ∀ n, Shell n → Spins n → ℝ} (hA : diagonal x A a) (hC : diagonal x C b) :
    Commute (balanceBeforePrice x R A) (balanceBeforePrice x R C) := by
  let P := balanceBeforeDetectorProjection x R
  let G := A.bounded (fun e => (clipped R e : ℂ))
  let K := C.bounded (fun e => (clipped R e : ℂ))
  have hP : IsStarProjection P := beforeProjection_star x R
  have hPG : Commute P G :=
    bounded_commutes_of_events A P (before_commutes_event R A hA) (beforeClip_borel hR)
  have hPK : Commute P K :=
    bounded_commutes_of_events C P (before_commutes_event R C hC) (beforeClip_borel hR)
  have hGK : Commute G K := bounded_commutes_of_events C G (fun U hU =>
    (bounded_commutes_of_events A (C.P U) (fun S hS =>
      (diagonalPair_events A C hA hC S U hS hU).symm) (beforeClip_borel hR)).symm)
      (beforeClip_borel hR)
  have compress (U V : Op x.H) (hPV : Commute P V) :
      (U * P) * (V * P) = (U * V) * P := by
    rw [mul_assoc, ← mul_assoc P V P, hPV.eq, mul_assoc V P P, hP.isIdempotentElem.eq, mul_assoc]
  change (G * P) * (K * P) = (K * P) * (G * P)
  rw [compress G K hPK, compress K G hPG, hGK.eq]

theorem balanceBeforeHard_read {R : ℝ} (hR : 0 ≤ R) (C : Charges x) :
    projectBetween (balanceBeforePrice x R C.hard) (balanceBeforeDetectorProjection x R) (R^5) :=
  balanceBeforePrice_read hR C.hard C.H

theorem balanceBeforeOld_read {R : ℝ} (hR : 0 < R) (C : Charges x) :
    projectBetween (balanceBeforePrice x R (C.travelling R))
      (balanceBeforeDetectorProjection x R) (R^5) :=
  balanceBeforePrice_read hR.le (C.travelling R) (C.O R hR)

theorem balanceBeforeHardOld_commutes {R : ℝ} (hR : 0 < R) (C : Charges x) :
    Commute (balanceBeforePrice x R C.hard) (balanceBeforePrice x R (C.travelling R)) :=
  balanceBeforePrice_commutes hR.le C.hard (C.travelling R) C.H (C.O R hR)

end Prices


end QG.Scalar.Evaporation
