import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierAffineFrozenVelocity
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
open private cylinderCompressedField_cut_eq from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierCutoffReachedCriterion

/-- The entire commuted forcing has a bound linear in the high
configuration and rate norms. The order-(2m) ordinary multiplier
pays the derivative falling on the configuration coefficient.
One fewer derivative of the actual projected time rate suffices. -/
theorem exists_carrier_affine_fixed_scale_forcing_bound {c : Constants} (m : ℕ) (hm : 0 < m)
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (Q L : ℝ) (hL : 0 ≤ L) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s n : ℕ) (a : ReducedComponent → HarmonicLp 1)
      (u : CylinderReducedState) (j : ReducedComponent) (X : ℝ), 1 ≤ X →
    let A := configurationSources s n a u
    let C := cylinderUndividedCoefficient P M s A
    let C₀ := cylinderUndividedCoefficient P M s a
    let B := cylinderUndividedTimeTail P M s A
    let V := cylinderUndividedSpaceTail P M s A
    let v (b : Index) := cylinderCompressedField P M s n Q a u (.inr (b,j))
    let w (b : Index) := u (.inr (b,j))
    let F := cylinderCut n (cylinderCarrierFullForcing P M s n a u (.inr (0,j)))
    (∀ k, cylinderCut n (u k) = u k) →
    (∀ k, eLpNorm (carrierRootMode 1 1 (u (.inr k))) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal L) →
    (∀ k, carrierRootNorm (2*m) (u (.inr k)) ≤ ENNReal.ofReal (L*X)) →
    (∀ k, ‖C₀ k‖ₑ + ‖C k-C₀ k‖ₑ ≤ ENNReal.ofReal L) →
    (∀ k, eLpNorm (carrierRootMode 1 1 (⇑(C k-C₀ k))) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal L) →
    (∀ k, eLpNorm (carrierRootMode 1 (2*m) (C₀ k)) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal L) →
    (∀ k, carrierRootNorm (2*m) (⇑(C k-C₀ k)) ≤ ENNReal.ofReal (L*X)) →
    (∀ k, eLpNorm (cylinderWeightedMode (2*m+6) (fun l ξ => (C k-C₀ k) (l,ξ)))
      2 phaseFrequencyMeasure < ∞) →
    ‖C₀ none‖ + ‖C none-C₀ none‖ ≤ 1/4 →
    (∀ b, eLpNorm (v b) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal L) →
    eLpNorm (v 0) 2 phaseFrequencyMeasure ≤ ENNReal.ofReal L →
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
  obtain ⟨Kq,hKq,hForcing⟩ := exists_carrierRootNorm_undividedQuadratic_affine (2*m) P M
    (ENNReal.ofReal L) ENNReal.ofReal_lt_top
  obtain ⟨Kt,hKt,hTime⟩ := exists_carrierRootNorm_compressedField_affine_fixed_scale (2*m-1) P M Q L hL
  let Kw := R * ((L+L)*(N*L) + (N*L)*L)
  let Kv := R * ((L+L)*Kt + L*L)
  let K := Kq.toReal + 12*Kw + 4*Kv
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hKw : 0 ≤ Kw := by dsimp [Kw,R]; positivity
  have hKv : 0 ≤ Kv := by dsimp [Kv,R]; positivity
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro s n a u j X hX A C C₀ B V v w F hCut hLw hHw hC₀ hLC hFC hHC hReg hMass hLv hLv₂ I b J comm
  let B₀ := cylinderUndividedTimeTail P M s a
  let V₀ := cylinderUndividedSpaceTail P M s a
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
      (fun k l => hFC (some (.inr (j,k,l))))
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
        (Lp.stronglyMeasurable (C₀ k)).measurable 1).trans (hFC k))
      (fun k => (eLpNorm_carrierRootMode_mono_order 1 (by omega : 2*m-1 ≤ 2*m)
        (Lp.stronglyMeasurable (C k-C₀ k)).measurable 2).trans (hHC k))
      hMass (hLv 0) hLv₂
  have hMass₁ : ‖cylinderMassSource M s A‖ < 1 := by
    change ‖C none‖ < 1
    have he : C none = C₀ none + (C none-C₀ none) := by abel
    calc
      ‖C none‖ = ‖C₀ none + (C none-C₀ none)‖ := congrArg norm he
      _ ≤ ‖C₀ none‖ + ‖C none-C₀ none‖ := norm_add_le _ _
      _ ≤ 1/4 := hMass
      _ < 1 := by norm_num
  have hvCut (k : Index) : cylinderCut n (v k) = v k :=
    congrFun (cylinderCompressedField_cut_eq P M s n Q a u (funext hCut) hMass₁) (.inr (k,j))
  let Price (p p₀ : CylinderL1) :=
    (eLpNorm (carrierRootMode 1 1 (⇑(p-p₀))) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal L) ∧
    (eLpNorm (carrierRootMode 1 (2*m) p₀) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal L) ∧
    (carrierRootNorm (2*m) (⇑(p-p₀)) ≤ ENNReal.ofReal (L*X)) ∧
    (eLpNorm (cylinderWeightedMode (2*m+6) (fun l ξ => (p-p₀) (l,ξ))) 2 phaseFrequencyMeasure < ∞)
  have hPrice (p p₀ : CylinderL1) (f : CylinderL2) {D₀ D₁ : ℝ} (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁)
      (hfCut : cylinderCut n f = f)
      (h₀ : eLpNorm f 1 phaseFrequencyMeasure ≤ ENNReal.ofReal D₀)
      (h₁ : carrierRootNorm (2*m-1) f ≤ ENNReal.ofReal (D₁*X))
      (hp : Price p p₀) :
      ‖comm p f‖ ≤ R*((L+L)*D₁+D₀*L)*X := by
    apply (ENNReal.ofReal_le_ofReal_iff (by dsimp [R]; positivity)).mp
    rw [ofReal_norm]
    obtain ⟨hp₀,hpF,hp₁,hpReg⟩ := hp
    refine (enorm_cylinderRescaledCutJet_affine_commutator m n I p p₀ f hfCut
      (hpF.trans_lt ENNReal.ofReal_lt_top) hpReg).trans
      ((mul_le_mul' le_rfl (add_le_add (mul_le_mul' (add_le_add hpF hp₀) h₁)
        (mul_le_mul' h₀ hp₁))).trans_eq ?_)
    have _hX₀ : 0 ≤ X := zero_le_one.trans hX
    rw [mul_assoc R, ENNReal.ofReal_mul (show 0 ≤ R by dsimp [R]; positivity),
      show ENNReal.ofReal R = (2 : ℝ≥0∞)^(2*m) by
        dsimp only [R]
        rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]]
    congr 1
    rw [← ENNReal.ofReal_add hL hL, ← ENNReal.ofReal_mul (add_nonneg hL hL),
      ← ENNReal.ofReal_mul hD₀, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hCoeff (q : Option ReducedCoefficient) : Price (C q) (C₀ q) :=
    ⟨hLC q,hFC q,hHC q,hReg q⟩
  have hZero : Price 0 0 := by
    unfold Price
    simp only [sub_zero]
    have hroot (d : ℕ) : carrierRootMode 1 d ⇑(0 : CylinderL1) =ᵐ[phaseFrequencyMeasure]
        (0 : PhaseFrequency → ℂ) :=
      (Lp.coeFn_zero ℂ 1 phaseFrequencyMeasure).mono fun p hp =>
        by simp only [carrierRootMode, hp, Pi.zero_apply, mul_zero]
    have hw : cylinderWeightedMode (2*m+6) (fun l ξ => (0 : CylinderL1) (l,ξ)) =ᵐ[phaseFrequencyMeasure]
        (0 : PhaseFrequency → ℂ) :=
      (Lp.coeFn_zero ℂ 1 phaseFrequencyMeasure).mono fun p hp =>
        by simp only [cylinderWeightedMode,Prod.eta,hp,Pi.zero_apply,mul_zero]
    simp only [carrierRootNorm,eLpNorm_congr_ae (hroot _),eLpNorm_congr_ae hw,eLpNorm_zero,
      zero_le,ENNReal.zero_lt_top,and_self]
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
    have hTerms : Price (V i b k) (V₀ i b k) := by
      cases b using Fin.cases with
      | zero =>
        simpa only [V, V₀, cylinderUndividedSpaceTail, Fin.cases_zero, C, C₀, cylinderUndividedCoefficient,
          Option.elim_some] using hCoeff (some (.inl (i,k)))
      | succ b =>
        cases k using Fin.cases with
        | zero =>
          simpa only [V, V₀, cylinderUndividedSpaceTail, Fin.cases_zero, Fin.cases_succ, C, C₀,
            cylinderUndividedCoefficient, Option.elim_some] using hCoeff (some (.inl (i,b.succ)))
        | succ k =>
          simpa only [V, V₀, cylinderUndividedSpaceTail, Fin.cases_succ] using hZero
    exact hPrice _ _ _ (mul_nonneg hN hL) (mul_nonneg hN hL)
      (cylinderCut_cutDerivative Q n i (w k)) hf₀ hf₁ hTerms
  have hTimeRow (k : Index) : ‖comm (B b k) (cylinderCut n (v k))‖ ≤ Kv*X := by
    rw [hvCut k]
    have hTerms : Price (B b k) (B₀ b k) := by
      cases b using Fin.cases with
      | zero =>
        cases k using Fin.cases with
        | zero =>
          simpa only [B, B₀, cylinderUndividedTimeTail, Fin.cases_zero, C, C₀, cylinderUndividedCoefficient,
            Option.elim_none] using hCoeff none
        | succ k =>
          simpa only [B, B₀, cylinderUndividedTimeTail, Fin.cases_zero, Fin.cases_succ] using hZero
      | succ b =>
        cases k using Fin.cases with
        | zero =>
          simpa only [B, B₀, cylinderUndividedTimeTail, Fin.cases_zero, Fin.cases_succ] using hZero
        | succ k =>
          simpa only [B, B₀, cylinderUndividedTimeTail, Fin.cases_succ, C, C₀, cylinderUndividedCoefficient,
            Option.elim_some] using hCoeff (some (.inl (b,k.succ)))
    exact hPrice _ _ _ hL hKt (hvCut k) (hLv k) (hvH k) hTerms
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
