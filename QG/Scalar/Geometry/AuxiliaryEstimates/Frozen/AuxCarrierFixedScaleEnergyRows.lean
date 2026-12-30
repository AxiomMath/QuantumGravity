import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleVelocity
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleCommutator
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenReachedEnergy
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierCutoffReachedCriterion

/-! The fixed-scale order-(2m) energy forcing on the exact
compressed Einstein–scalar equation, with no derivative loss. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxHeartbeats 3000000
set_option maxRecDepth 3800

open private carrierRootNorm carrierRootNorm_congr from QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleProducts
open private carrierRootMode_two_mul from QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleConvolution
open private eLpNorm_cylinderMode_L2_le carrierRescaledNorm from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private cylinderCompressedField_cut_eq from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierCutoffReachedCriterion

private theorem enorm_cylinderRescaledCutJet_commutator_fixed_scale (m n : ℕ)
    (I : Fin (2*m) → Option Index)
    (C : CylinderL1) (w : CylinderL2) (hw : cylinderCut n w = w)
    (hC : eLpNorm (cylinderWeightedMode (2*m+6) (fun l ξ => C (l,ξ))) 2 phaseFrequencyMeasure < ∞) :
    let J := cylinderRescaledCutJet 1 I n
    ‖J (cylinderCut n (cylinderConvolution C w)) - cylinderCut n (cylinderConvolution C (J w))‖ₑ ≤
      (2 : ℝ≥0∞)^(2*m) *
      (eLpNorm (carrierRootMode 1 1 C) 1 phaseFrequencyMeasure * carrierRootNorm (2*m-1) w +
       eLpNorm w 1 phaseFrequencyMeasure * carrierRootNorm (2*m) C) := by
  classical
  intro J
  let S := Finset.univ.filter (fun i => (I i).isSome)
  let W (j : Fin S.card) := (I (S.equivFin.symm j)).getD 0
  have hS : S.card ≤ 2*m := by simpa using Finset.card_le_univ S
  have hJ : J = cylinderRescaledCutJet 1 (some ∘ W) n := cylinderRescaledCutJet_eq_selected 1 I n
  have hMem : MemLp (⇑C) 2 phaseFrequencyMeasure := by
    have h := eLpNorm_cylinderMode_L2_le 1 (2*m+6)
      (f := fun l ξ => C (l,ξ)) (fun l =>
        (Lp.stronglyMeasurable C).measurable.comp (measurable_const.prodMk measurable_id))
    have he : cylinderRescaledMode 1 (2*m+6) (fun l ξ => C (l,ξ)) =
        cylinderWeightedMode (2*m+6) (fun l ξ => C (l,ξ)) := by
      funext p
      simp only [cylinderRescaledMode,cylinderWeightedMode,one_pow,one_mul]
    unfold carrierRescaledNorm at h
    rw [he] at h
    exact h.trans_lt hC
  let b := hMem.toLp C
  have hb : ⇑b =ᵐ[phaseFrequencyMeasure] ⇑C := hMem.coeFn_toLp
  have hSmall : eLpNorm (cylinderWeightedMode (S.card+6) (fun l ξ => b (l,ξ)))
      2 phaseFrequencyMeasure < ∞ := by
    have he (j : ℕ) (f : PhaseFrequency → ℂ) :
        cylinderWeightedMode j (fun l ξ => f (l,ξ)) = carrierRootMode 1 (2*j) f := by
      rw [carrierRootMode_two_mul]
      funext p
      simp only [cylinderRescaledMode,cylinderWeightedMode,one_pow,one_mul]
    rw [he] at hC ⊢
    change carrierRootNorm (2*(S.card+6)) b < ∞
    rw [carrierRootNorm_congr _ hb]
    exact (eLpNorm_carrierRootMode_mono_order 1 (by omega : 2*(S.card+6) ≤ 2*(2*m+6))
      (Lp.stronglyMeasurable C).measurable 2).trans_lt hC
  rw [hJ]
  let H := cylinderRescaledCutJet 1 (some ∘ W) n
  have hCutH : cylinderCut n (H w) = H w := by
    apply Lp.ext
    filter_upwards [cylinderCut_ae n (H w),cylinderRescaledCutJet_ae 1 (some ∘ W) n w] with p hp h
    by_cases he : p ∈ cylinderCutSet n
    · simp only [hp,Set.indicator_of_mem he]
    · change (H w) p = _ at h
      simp only [hp,h,Set.indicator_of_notMem he]
  change ‖H (cylinderCut n (cylinderConvolution C w)) - cylinderCut n (cylinderConvolution C (H w))‖ₑ ≤ _
  have h := enorm_cylinderRescaledCutJet_commutator_fixed_scale_le n C b hb w hw
    (by norm_num : |(1 : ℝ)| ≤ 1) W hSmall
  change ‖H (cylinderCut n (cylinderConvolution C (cylinderCut n w))) -
    cylinderCut n (cylinderConvolution C (cylinderCut n (H w)))‖ₑ ≤ _ at h
  rw [hw,hCutH] at h
  have hb1 : eLpNorm (carrierRootMode 1 1 b) 1 phaseFrequencyMeasure =
      eLpNorm (carrierRootMode 1 1 C) 1 phaseFrequencyMeasure :=
    eLpNorm_congr_ae (hb.mono fun p hp => by simp only [carrierRootMode,hp])
  have hb2 : carrierRootNorm S.card b = carrierRootNorm S.card C := carrierRootNorm_congr _ hb
  change _ ≤ (2 : ℝ≥0∞)^S.card *
    (eLpNorm (carrierRootMode 1 1 b) 1 phaseFrequencyMeasure * carrierRootNorm (S.card-1) w +
      eLpNorm w 1 phaseFrequencyMeasure * carrierRootNorm S.card b) at h
  rw [hb1,hb2] at h
  refine h.trans (mul_le_mul' (pow_le_pow_right' (by norm_num) hS) (add_le_add ?_ ?_))
  · exact mul_le_mul' le_rfl (eLpNorm_carrierRootMode_mono_order 1 (Nat.sub_le_sub_right hS 1)
      (Lp.stronglyMeasurable w).measurable 2)
  · exact mul_le_mul' le_rfl (eLpNorm_carrierRootMode_mono_order 1 hS
      (Lp.stronglyMeasurable C).measurable 2)

/-- The entire commuted forcing has a bound linear in the high
configuration and rate norms. The order-(2m) ordinary multiplier
pays the derivative falling on the configuration coefficient.
One fewer derivative of the actual projected time rate suffices. -/
theorem exists_carrier_fixed_scale_forcing_bound {c : Constants} (m : ℕ) (hm : 0 < m)
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (Q L : ℝ) (hL : 0 ≤ L) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s n : ℕ) (a : ReducedComponent → HarmonicLp 1)
      (u : CylinderReducedState) (j : ReducedComponent) (X : ℝ), 0 ≤ X →
    let A := configurationSources s n a u
    let C := cylinderUndividedCoefficient P M s A
    let B := cylinderUndividedTimeTail P M s A
    let V := cylinderUndividedSpaceTail P M s A
    let v (b : Index) := cylinderCompressedField P M s n Q a u (.inr (b,j))
    let w (b : Index) := u (.inr (b,j))
    let F := cylinderCut n (cylinderCarrierFullForcing P M s n a u (.inr (0,j)))
    (∀ k, cylinderCut n (u k) = u k) →
    (∀ k, eLpNorm (carrierRootMode 1 1 (u (.inr k))) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal L) →
    (∀ k, carrierRootNorm (2*m) (u (.inr k)) ≤ ENNReal.ofReal (L*X)) →
    (∀ k, ‖C k‖ₑ ≤ ENNReal.ofReal L) →
    (∀ k, eLpNorm (carrierRootMode 1 1 (C k)) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal L) →
    (∀ k, carrierRootNorm (2*m) (C k) ≤ ENNReal.ofReal (L*X)) →
    (∀ k, eLpNorm (cylinderWeightedMode (2*m+6) (fun l ξ => C k (l,ξ))) 2 phaseFrequencyMeasure < ∞) →
    ‖cylinderMassSource M s A‖ ≤ 1/4 →
    (∀ b, eLpNorm (v b) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal L) →
    ∀ (I : Fin (2*m) → Option Index) (b : Index),
      let J := cylinderRescaledCutJet 1 I n
      let comm (p : CylinderL1) (x : CylinderL2) :=
        J (cylinderCut n (cylinderConvolution p x)) - cylinderCut n (cylinderConvolution p (J x))
      ‖J (if b = 0 then F else 0) +
        (∑ i, ∑ k, comm (V i b k) (cylinderCutDerivative Q n i (cylinderCut n (w k)))) -
        (∑ k, comm (B b k) (cylinderCut n (v k)))‖ ≤ K*X := by
  classical
  let N := 1+|Q|
  let R := (2 : ℝ)^(2*m)
  obtain ⟨Kq,hKq,hForcing⟩ := exists_carrierRootNorm_undividedQuadratic_fixed_scale (2*m) P M
    (ENNReal.ofReal L) ENNReal.ofReal_lt_top
  obtain ⟨Kt,hKt,hTime⟩ := exists_carrierRootNorm_compressedField_fixed_scale (2*m-1) P M Q L hL
  let Kw := R * (L*(N*L) + (N*L)*L)
  let Kv := R * (L*Kt + L*L)
  let K := Kq.toReal + 12*Kw + 4*Kv
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hKw : 0 ≤ Kw := by dsimp [Kw,R]; positivity
  have hKv : 0 ≤ Kv := by dsimp [Kv,R]; positivity
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro s n a u j X hX A C B V v w F hCut hLw hHw hC₀ hLC hHC hReg hMass hLv I b J comm
  have hD : 2*m-1+1 = 2*m := by omega
  have hRootZero (f : PhaseFrequency → ℂ) : carrierRootMode 1 0 f = f := by
    funext p
    simp only [carrierRootMode, pow_zero, Complex.ofReal_one, one_mul]
  have hCur (k : ReducedRate) : eLpNorm (u (.inr k)) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal L := by
    have h := eLpNorm_carrierRootMode_mono_order 1 (by decide : 0 ≤ 1)
      (Lp.stronglyMeasurable (u (.inr k))).measurable 1
    rw [hRootZero] at h
    exact h.trans (hLw k)
  have hF : carrierRootNorm (2*m) F ≤ ENNReal.ofReal (Kq.toReal*X) := by
    have hConv := (hForcing s n a u j (ENNReal.ofReal X) (fun k => hCut (.inr k)) hCur
      (fun k => (hHw k).trans_eq (ENNReal.ofReal_mul hL))
      (fun k l => hC₀ (some (.inr (j,k,l))))
      (fun k l => (hHC (some (.inr (j,k,l)))).trans_eq (ENNReal.ofReal_mul hL))).2
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hKq.ne]
    simpa only [F, cylinderCarrierFullForcing, eq_self, ite_true] using hConv
  have hFun : ‖J (if b=0 then F else 0)‖ ≤ Kq.toReal*X := by
    by_cases he : b=0
    · rw [ite_eq_left he]
      apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      rw [ofReal_norm]
      exact (enorm_cylinderRescaledCutJet_le_rootMode 1 I n F).trans hF
    · rw [ite_eq_right he,map_zero,norm_zero]
      positivity
  have hvH : ∀ b, carrierRootNorm (2*m-1) (v b) ≤ ENNReal.ofReal (Kt*X) :=
    hTime s n a u j X hX (fun k => hCut (.inr k)) hLw (by rw [hD]; exact hHw)
      hC₀ (fun k => (eLpNorm_carrierRootMode_mono_order 1 (by omega : 2*m-1 ≤ 2*m)
        (Lp.stronglyMeasurable (C k)).measurable 2).trans (hHC k)) hMass (hLv 0)
  have hvCut (k : Index) : cylinderCut n (v k) = v k :=
    congrFun (cylinderCompressedField_cut_eq P M s n Q a u (funext hCut)
      (hMass.trans_lt (by norm_num))) (.inr (k,j))
  have hPrice (p : CylinderL1) (f : CylinderL2) {D₀ D₁ : ℝ} (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁)
      (hfCut : cylinderCut n f = f)
      (h₀ : eLpNorm f 1 phaseFrequencyMeasure ≤ ENNReal.ofReal D₀)
      (h₁ : carrierRootNorm (2*m-1) f ≤ ENNReal.ofReal (D₁*X))
      (hp₀ : eLpNorm (carrierRootMode 1 1 p) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal L)
      (hp₁ : carrierRootNorm (2*m) p ≤ ENNReal.ofReal (L*X))
      (hpReg : eLpNorm (cylinderWeightedMode (2*m+6) (fun l ξ => p (l,ξ))) 2 phaseFrequencyMeasure < ∞) :
      ‖comm p f‖ ≤ R*(L*D₁+D₀*L)*X := by
    apply (ENNReal.ofReal_le_ofReal_iff (by dsimp [R]; positivity)).mp
    rw [ofReal_norm]
    refine (enorm_cylinderRescaledCutJet_commutator_fixed_scale m n I p f hfCut hpReg).trans
      ((mul_le_mul' le_rfl (add_le_add (mul_le_mul' hp₀ h₁) (mul_le_mul' h₀ hp₁))).trans_eq ?_)
    rw [mul_assoc, ENNReal.ofReal_mul (show 0 ≤ R by dsimp [R]; positivity),
      show ENNReal.ofReal R = (2 : ℝ≥0∞)^(2*m) by
        dsimp only [R]
        rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]]
    congr 1
    rw [show (L*D₁+D₀*L)*X = L*(D₁*X)+D₀*(L*X) by ring,
      ENNReal.ofReal_add (mul_nonneg hL (mul_nonneg hD₁ hX)) (mul_nonneg hD₀ (mul_nonneg hL hX)),
      ENNReal.ofReal_mul hL (q := D₁*X), ENNReal.ofReal_mul hD₀]
  have hZero :
      (eLpNorm (carrierRootMode 1 1 (0 : CylinderL1)) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal L) ∧
      (carrierRootNorm (2*m) (0 : CylinderL1) ≤ ENNReal.ofReal (L*X)) ∧
      (eLpNorm (cylinderWeightedMode (2*m+6) (fun l ξ => (0 : CylinderL1) (l,ξ)))
        2 phaseFrequencyMeasure < ∞) := by
    have hz : ⇑(0 : CylinderL1) =ᵐ[phaseFrequencyMeasure] (0 : PhaseFrequency → ℂ) :=
      Lp.coeFn_zero _ _ _
    have hroot (d : ℕ) : carrierRootMode 1 d (0 : CylinderL1) =ᵐ[phaseFrequencyMeasure] 0 :=
      hz.mono fun p hp => by simp only [carrierRootMode, hp, Pi.zero_apply, mul_zero]
    have hw : cylinderWeightedMode (2*m+6) (fun l ξ => (0 : CylinderL1) (l,ξ))
        =ᵐ[phaseFrequencyMeasure] 0 :=
      hz.mono fun p hp => by simp only [cylinderWeightedMode, Prod.eta, hp, Pi.zero_apply, mul_zero]
    simp only [carrierRootNorm, eLpNorm_congr_ae (hroot _), eLpNorm_congr_ae hw, eLpNorm_zero,
      zero_le, ENNReal.zero_lt_top, and_self]
  have hSpace (i : Axis) (k : Index) :
      ‖comm (V i b k) (cylinderCutDerivative Q n i (cylinderCut n (w k)))‖ ≤ Kw*X := by
    rw [show cylinderCut n (w k) = w k from hCut (.inr (k,j))]
    let f := cylinderCutDerivative Q n i (w k)
    have hf₀ : eLpNorm f 1 phaseFrequencyMeasure ≤ ENNReal.ofReal (N*L) := by
      have h := eLpNorm_carrierRootMode_cutDerivative_le Q n 0 i (w k) 1
      rw [ENNReal.ofReal_mul hN]
      rw [hRootZero] at h
      exact h.trans (mul_le_mul' le_rfl (hLw (k,j)))
    have hf₁ : carrierRootNorm (2*m-1) f ≤ ENNReal.ofReal ((N*L)*X) := by
      have h := eLpNorm_carrierRootMode_cutDerivative_le Q n (2*m-1) i (w k) 2
      rw [hD] at h
      rw [mul_assoc,ENNReal.ofReal_mul hN]
      exact h.trans (mul_le_mul' le_rfl (hHw (k,j)))
    have hTerms :
        (eLpNorm (carrierRootMode 1 1 (V i b k)) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal L) ∧
        (carrierRootNorm (2*m) (V i b k) ≤ ENNReal.ofReal (L*X)) ∧
        (eLpNorm (cylinderWeightedMode (2*m+6) (fun l ξ => V i b k (l,ξ))) 2 phaseFrequencyMeasure < ∞) := by
      have hCoeff (q : Option ReducedCoefficient) :
          eLpNorm (carrierRootMode 1 1 (C q)) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal L ∧
          carrierRootNorm (2*m) (C q) ≤ ENNReal.ofReal (L*X) ∧
          eLpNorm (cylinderWeightedMode (2*m+6) (fun l ξ => C q (l,ξ))) 2 phaseFrequencyMeasure < ∞ :=
        ⟨hLC q, hHC q, hReg q⟩
      cases b using Fin.cases with
      | zero =>
        simpa only [V, cylinderUndividedSpaceTail, Fin.cases_zero, C, cylinderUndividedCoefficient,
          Option.elim_some] using hCoeff (some (.inl (i,k)))
      | succ b =>
        cases k using Fin.cases with
        | zero =>
          simpa only [V, cylinderUndividedSpaceTail, Fin.cases_zero, Fin.cases_succ, C,
            cylinderUndividedCoefficient, Option.elim_some] using hCoeff (some (.inl (i,b.succ)))
        | succ k =>
          simpa only [V, cylinderUndividedSpaceTail, Fin.cases_succ] using hZero
    exact hPrice _ _ (mul_nonneg hN hL) (mul_nonneg hN hL)
      (cylinderCut_cutDerivative Q n i (w k)) hf₀ hf₁ hTerms.1 hTerms.2.1 hTerms.2.2
  have hTimeRow (k : Index) : ‖comm (B b k) (cylinderCut n (v k))‖ ≤ Kv*X := by
    rw [hvCut k]
    have hTerms :
        (eLpNorm (carrierRootMode 1 1 (B b k)) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal L) ∧
        (carrierRootNorm (2*m) (B b k) ≤ ENNReal.ofReal (L*X)) ∧
        (eLpNorm (cylinderWeightedMode (2*m+6) (fun l ξ => B b k (l,ξ))) 2 phaseFrequencyMeasure < ∞) := by
      have hCoeff (q : Option ReducedCoefficient) :
          eLpNorm (carrierRootMode 1 1 (C q)) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal L ∧
          carrierRootNorm (2*m) (C q) ≤ ENNReal.ofReal (L*X) ∧
          eLpNorm (cylinderWeightedMode (2*m+6) (fun l ξ => C q (l,ξ))) 2 phaseFrequencyMeasure < ∞ :=
        ⟨hLC q, hHC q, hReg q⟩
      cases b using Fin.cases with
      | zero =>
        cases k using Fin.cases with
        | zero =>
          simpa only [B, cylinderUndividedTimeTail, Fin.cases_zero, C, cylinderUndividedCoefficient,
            Option.elim_none] using hCoeff none
        | succ k =>
          simpa only [B, cylinderUndividedTimeTail, Fin.cases_zero, Fin.cases_succ] using hZero
      | succ b =>
        cases k using Fin.cases with
        | zero =>
          simpa only [B, cylinderUndividedTimeTail, Fin.cases_zero, Fin.cases_succ] using hZero
        | succ k =>
          simpa only [B, cylinderUndividedTimeTail, Fin.cases_succ, C, cylinderUndividedCoefficient,
            Option.elim_some] using hCoeff (some (.inl (b,k.succ)))
    exact hPrice _ _ hL hKt (hvCut k) (hLv k) (hvH k) hTerms.1 hTerms.2.1 hTerms.2.2
  have hSpaceSum :
      ‖∑ i, ∑ k, comm (V i b k) (cylinderCutDerivative Q n i (cylinderCut n (w k)))‖ ≤
        ∑ _i : Axis, ∑ _k : Index, Kw*X :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hSpace i k))
  have hTimeSum : ‖∑ k, comm (B b k) (cylinderCut n (v k))‖ ≤ ∑ _k : Index, Kv*X :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hTimeRow k)
  refine ((norm_sub_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hFun hSpaceSum)) hTimeSum)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Index, Axis, Fintype.card_fin, K]
  ring

end QG.Scalar.Geometry.AuxiliaryPrice
