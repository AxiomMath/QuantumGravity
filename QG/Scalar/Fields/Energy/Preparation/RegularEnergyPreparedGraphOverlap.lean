import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsCompact
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsSelection
import QG.Scalar.Geometry.MassVariation.MassRayWeakContinuity
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-! Overlap of the transported entrance graphs in their original variables. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical QG.Canonical.BH QG.Canonical.BH.RegularFlow
  QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open ScalarModel.BH (units)

open private scalarOrderSixShift from QG.Scalar.Geometry.MassVariation.MassRayStrongShift
open private jetsShift tensorShift realL2ShiftEquiv from QG.Scalar.Geometry.Dirichlet.AuxOrbit
open private auxiliarySlot_shiftAuxFields from QG.Scalar.Geometry.Dirichlet.VariationOrbit
open private amplitude_translated from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private pair_translate_tendsto from QG.Scalar.Geometry.Radial.Mesh.RadialStageTube
open private xWeight_translate from QG.Scalar.Geometry.Dirichlet.PositionOrbit
open private regularEnergy_translate_sub from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsTranslation
open private shiftAuxFields_zero from QG.Scalar.Geometry.MassVariation.MassRayTranslatedEntranceResidual

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 750000

local notation "StrongAux" => (AuxiliarySlot → ScalarCompletion 6)

private theorem regularEnergy_realL2Shift_continuous (u : QG.Approximation.RealL2) :
    Continuous (fun x : Space3 => realL2Shift x u) := by
  let shift : C(Space3, C(Space3, Space3)) :=
    (ContinuousMap.mk (fun p : Space3 × Space3 => p.2 + p.1)
      (continuous_snd.add continuous_fst)).curry
  exact continuous_const.compMeasurePreservingLp shift.continuous
    (fun x => measurePreserving_add_right volume x) (by norm_num)

private theorem regularEnergy_strongAuxiliaryShift_continuous (u : StrongAux) :
    Continuous (fun x : Space3 => strongAuxiliaryShift x u) := by
  apply continuous_pi fun q => ?_
  apply Continuous.subtype_mk
  have h : Continuous (fun x : Space3 => jetsShift 6 x (u q).val) := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi fun a => ?_
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi fun i => ?_
    exact regularEnergy_realL2Shift_continuous ((u q).val a i)
  exact h

private theorem regularEnergy_strongAuxiliaryShift_zero (u : StrongAux) :
    strongAuxiliaryShift 0 u = u := by
  funext q
  apply Subtype.ext
  apply PiLp.ext
  intro a
  apply PiLp.ext
  intro i
  change realL2Shift 0 ((u q).val a i) = _
  exact Lp.ext ((realL2Shift_ae 0 _).trans (EventuallyEq.of_eq (by simp)))

private theorem regularEnergy_nativeAuxiliaryIncrement_add (u v : StrongAux) :
    nativeAuxiliaryIncrement (u+v) = nativeAuxiliaryIncrement u + nativeAuxiliaryIncrement v := by
  have H (q : AuxiliarySlot) :
      auxiliarySlot (nativeAuxiliaryIncrement (u+v)) q =
        auxiliarySlot (nativeAuxiliaryIncrement u) q + auxiliarySlot (nativeAuxiliaryIncrement v) q := by
    simp only [nativeAuxiliaryIncrement_slot, Pi.add_apply, map_add, BoundedContinuousFunction.coe_add]
  exact Prod.ext (Prod.ext (H (false, none)) (funext fun i => H (false, some i)))
    (Prod.ext (H (true, none)) (funext fun i => H (true, some i)))

private theorem regularEnergy_nativeAuxiliaryIncrement_sub (u v : StrongAux) :
    nativeAuxiliaryIncrement (u-v) = nativeAuxiliaryIncrement u - nativeAuxiliaryIncrement v := by
  have H (q : AuxiliarySlot) :
      auxiliarySlot (nativeAuxiliaryIncrement (u-v)) q =
        auxiliarySlot (nativeAuxiliaryIncrement u - nativeAuxiliaryIncrement v) q := by
    rw [nativeAuxiliaryIncrement_slot, Pi.sub_apply, map_sub]
    cases q with
    | mk a b =>
      cases a <;> cases b <;> rfl
  exact Prod.ext (Prod.ext (H (false, none)) (funext fun i => H (false, some i)))
    (Prod.ext (H (true, none)) (funext fun i => H (true, some i)))

private theorem regularEnergy_shiftAuxFields_add_arg (x x' : Space3) (a : Aux) :
    shiftAuxFields x (shiftAuxFields x' a) = shiftAuxFields (x+x') a := by
  have H (q : AuxiliarySlot) :
      auxiliarySlot (shiftAuxFields x (shiftAuxFields x' a)) q =
        auxiliarySlot (shiftAuxFields (x+x') a) q := by
    simp only [auxiliarySlot_shiftAuxFields, add_assoc]
  exact Prod.ext (Prod.ext (H (false, none)) (funext fun i => H (false, some i)))
    (Prod.ext (H (true, none)) (funext fun i => H (true, some i)))

private theorem regularEnergy_shiftAuxFields_injective (x : Space3) :
    Function.Injective (shiftAuxFields x) := by
  intro a b eq
  have h := congrArg (shiftAuxFields (-x)) eq
  simpa only [regularEnergy_shiftAuxFields_add_arg, neg_add_cancel, shiftAuxFields_zero] using h

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- The graph and the physical selected solve agree on a smooth free input
exactly when the selected field is represented inside the strong uniqueness
radius of that same graph. -/
private theorem regularEnergy_selected_agreement
    (A : Continuation g J) (t : ℝ) {d : ℝ} {B : ℕ → ℝ}
    (chart : onBranch (A.y t) (A.a t) 6 d B (A.solve t))
    {r ε : ℝ} (hε : ε ≤ r) (Z : Phase → StrongAux)
    (hGraph : ∀ z ∈ ball (0 : StrongPhaseSixParameter) r,
      ∀ Y : Amp, SmoothEnergy Y → coordinates 6 (A.y t) + z.1 = coordinates 6 Y →
        (Z z.1 = z.2 ↔ ∀ v, QG.ScalarModel.variation v →
          weakVariation units Y (phaseSixAuxiliary (A.a t) z) v = 0))
    {Y : Amp} (hY : SmoothEnergy Y) (hNear : xNorm 6 (Y - A.y t) < d)
    (hFree : ‖coordinates 6 Y - coordinates 6 (A.y t)‖ < r)
    (hZ : ‖Z (coordinates 6 Y - coordinates 6 (A.y t))‖ < ε) :
    let η := coordinates 6 Y - coordinates 6 (A.y t)
    (∃ v : StrongAux, ‖v‖ < ε ∧ phaseSixAuxiliary (A.a t) (η,v) = A.solve t Y) ↔
      phaseSixAuxiliary (A.a t) (η,Z η) = A.solve t Y := by
  intro η
  constructor
  · rintro ⟨v,hv,hRep⟩
    have hBall : (η,v) ∈ ball (0 : StrongPhaseSixParameter) r := by
      rw [mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
      exact ⟨hFree, hv.trans_le hε⟩
    have hCoordinate : coordinates 6 (A.y t) + η = coordinates 6 Y := by
      dsimp only [η]
      abel
    have hEq := (hGraph (η,v) hBall Y hY hCoordinate).mpr (by
      rw [hRep]
      intro w hw
      obtain ⟨w', rfl⟩ := exists_testAux hw
      exact stationary_compact_weak_zero (chart.2 Y hY hNear).1 hY w' hw)
    rw [hEq]
    exact hRep
  · exact fun hRep => ⟨Z η, hZ, hRep⟩

private theorem regularEnergy_nativeAuxiliaryIncrement_centre
    (A : Continuation g J) (t : ℝ) {d : ℝ} {B : ℕ → ℝ} (hd : 0 < d)
    (chart : onBranch (A.y t) (A.a t) 6 d B (A.solve t)) :
    ∃ u : StrongAux, nativeAuxiliaryIncrement u = A.a t := by
  have hy := (A.lift t).2.1
  have hzero : SmoothEnergy (0 : Amp) := fun j => x_zero j
  have hnear (a : ℝ) (_ : a ∈ (univ : Set ℝ)) : xNorm 6 (A.y t + a • (0 : Amp) - A.y t) < d := by
    simpa only [smul_zero, add_zero, sub_self, xNorm_zero] using hd
  choose u _ hu using fun q =>
    onBranch_weakly_continuous_auxiliary_ray chart hy hzero (by simp only [xNorm_zero, zero_le_one]) hnear q
  let U (q : AuxiliarySlot) := u q 0
  have H (q : AuxiliarySlot) : auxiliarySlot (nativeAuxiliaryIncrement U) q = auxiliarySlot (A.a t) q := by
    rw [nativeAuxiliaryIncrement_slot]
    funext x
    simpa only [U, zero_smul, add_zero, chart.1] using hu q 0 (mem_univ _) x
  exact ⟨U, Prod.ext (Prod.ext (H (false, none)) (funext fun i => H (false, some i)))
    (Prod.ext (H (true, none)) (funext fun i => H (true, some i)))⟩

/-- The canonical graph transports to the same physical auxiliary fields
on two overlapping apertures whose entrance translations differ by less
than a common positive radius. This uses the strong continuity of true
spatial translation on all eight entrance slots and the exact stationary
weak equation on the two pulled-back free inputs. -/
theorem regularEnergyPrepared_stationaryGraph_translation_overlap
    (A : Continuation g J) (t : ℝ) {C : ℝ}
    (hC : InverseBound (Energy.action units (A.y t) 0) (A.a t) C)
    {d : ℝ} {B : ℕ → ℝ} (hd : 0 < d) (chart : onBranch (A.y t) (A.a t) 6 d B (A.solve t))
    (n : ℕ) (hn : n ≠ 0) :
    ∃ e > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ Z : Phase → StrongAux,
      Z 0 = 0 ∧ ContDiffOn ℝ n Z (ball 0 e) ∧
      (∀ Y : Amp, SmoothEnergy Y → xNorm 6 (Y - A.y t) < e →
        let η := coordinates 6 Y - coordinates 6 (A.y t)
        (∃ v : StrongAux, ‖v‖ < ε ∧ phaseSixAuxiliary (A.a t) (η,v) = A.solve t Y) ↔
          phaseSixAuxiliary (A.a t) (η,Z η) = A.solve t Y) ∧
      ∀ (y : Amp), SmoothEnergy y → ∀ x x' : Space3, ‖x'-x‖ < ρ →
        let u := DS.translate x y
        let u' := DS.translate x' y
        let η := coordinates 6 u - coordinates 6 (A.y t)
        let η' := coordinates 6 u' - coordinates 6 (A.y t)
        xNorm 6 (u - A.y t) < e → xNorm 6 (u' - A.y t) < e →
        shiftAuxFields x (phaseSixAuxiliary (A.a t) (η, Z η)) =
          shiftAuxFields x' (phaseSixAuxiliary (A.a t) (η', Z η')) := by
  obtain ⟨Z,hZ₀,hZ,hGraph⟩ := continuationCentre_phaseSixStationaryGraph A t hC n hn
  obtain ⟨r,hr,hGraph⟩ := Metric.eventually_nhds_iff_ball.mp hGraph
  obtain ⟨a₀,ha₀⟩ := regularEnergy_nativeAuxiliaryIncrement_centre A t hd chart
  have h3 : 0 < r/3 := by positivity
  let F (x : Space3) := strongAuxiliaryShift x a₀ - a₀
  have hF : Continuous F := (regularEnergy_strongAuxiliaryShift_continuous a₀).sub continuous_const
  have hF₀ : F 0 = 0 := by simp only [F, regularEnergy_strongAuxiliaryShift_zero, sub_self]
  have hShift : ∀ᶠ x in 𝓝 (0 : Space3), ‖F x‖ < r/3 := by
    simpa only [hF₀, mem_ball, dist_zero_right] using
      (hF.continuousAt (x := 0)).eventually (Metric.ball_mem_nhds (F 0) h3)
  obtain ⟨ρ,hρ,hShift⟩ := Metric.eventually_nhds_iff_ball.mp hShift
  · have hZnear : ∀ᶠ η in 𝓝 (0 : Phase), ‖Z η‖ < r/3 := by
      simpa only [hZ₀, mem_ball, dist_zero_right] using
        hZ.continuousAt.eventually (Metric.ball_mem_nhds (Z 0) h3)
    obtain ⟨e₀,he₀,hSmallZ⟩ := Metric.eventually_nhds_iff_ball.mp hZnear
    have hy₀ := (A.lift t).2.1
    obtain ⟨V,hV,hSmooth⟩ := hZ.contDiffOn (le_refl (n : ℕ∞ω)) (by simp)
    obtain ⟨rV,hrV,hBallV⟩ := Metric.eventually_nhds_iff_ball.mp hV
    let e := min (min d rV) (min (r/3) e₀)
    have he : 0 < e := lt_min (lt_min hd hrV) (lt_min h3 he₀)
    have hEd : e ≤ d := (min_le_left _ _).trans (min_le_left _ _)
    have hE : e ≤ r / 3 := (min_le_right _ _).trans (min_le_left _ _)
    have hSmall (p : Phase) (hp : ‖p‖ < e) : ‖Z p‖ < r/3 := hSmallZ p (by
      rw [mem_ball, dist_zero_right]
      exact hp.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hnorm {w : Amp} (hw : SmoothEnergy w) (h : xNorm 6 (w - A.y t) < e) :
        ‖coordinates 6 w - coordinates 6 (A.y t)‖ < e := by
      rw [← coordinates_sub (hw 6) (hy₀ 6)]
      exact (coordinates_norm_le_xNorm (x_sub (hw 6) (hy₀ 6))).trans_lt h
    have hr3 : r / 3 ≤ r := by linarith
    refine ⟨e,he,ρ,hρ,r/3,h3,Z,hZ₀,?_,?_,fun y hy x x' hx => ?_⟩
    · exact hSmooth.mono (fun p hp =>
        hBallV p (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hp))
    · intro Y hY hNear
      exact regularEnergy_selected_agreement A t chart hr3 Z hGraph hY
        (hNear.trans_le hEd) ((hnorm hY hNear).trans_le (hE.trans hr3)) (hSmall _ (hnorm hY hNear))
    intro u u' η η' hu hu'
    have hU := smoothEnergy_translate hy x
    have hU' := smoothEnergy_translate hy x'
    have hη := hnorm hU hu
    have hη' := hnorm hU' hu'
    have hZ' : ‖Z η'‖ < r / 3 := hSmall _ hη'
    have hcoord (w : Amp) : coordinates 6 (A.y t) + (coordinates 6 w - coordinates 6 (A.y t)) =
        coordinates 6 w := by abel
    have hBall {p : Phase} {b : StrongAux} (hp : ‖p‖ < r / 3) (hb : ‖b‖ < r) :
        (p,b) ∈ ball (0 : StrongPhaseSixParameter) r := by
      rw [mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
      exact ⟨hp.trans (by linarith), hb⟩
    have hstat := (hGraph (η',Z η') (hBall (hη'.trans_le hE) (hZ'.trans (by linarith)))
      u' hU' (hcoord u')).mp rfl
    let a := x'-x
    let v := strongAuxiliaryShift a a₀ - a₀ + strongAuxiliaryShift a (Z η')
    have hA : ‖strongAuxiliaryShift a a₀ - a₀‖ < r / 3 := by
      have ha : a ∈ ball (0 : Space3) ρ := by rwa [mem_ball, dist_zero_right]
      simpa only [mem_ball, dist_zero_right] using hShift a ha
    have hV : ‖v‖ < r := by
      have h := norm_add_le (strongAuxiliaryShift a a₀ - a₀) (strongAuxiliaryShift a (Z η'))
      rw [norm_strongAuxiliaryShift] at h
      linarith only [h, hA, hZ', hr]
    have hRep : phaseSixAuxiliary (A.a t) (η,v) =
        shiftAuxFields a (phaseSixAuxiliary (A.a t) (η', Z η')) := by
      simp only [phaseSixAuxiliary, v, regularEnergy_nativeAuxiliaryIncrement_add,
        regularEnergy_nativeAuxiliaryIncrement_sub, nativeAuxiliaryIncrement_shift, ha₀,
        shiftAuxFields_add]
      abel
    have hFree : DS.translate (-a) u' = u := by
      dsimp only [u, u', a]
      rw [QG.Canonical.BH.FractionSymbol.translate_add]
      congr 1
      abel
    have hstat' := (weakVariation_stationary_shift_iff units u'
      (phaseSixAuxiliary (A.a t) (η', Z η')) a).mpr hstat
    rw [hFree, ← hRep] at hstat'
    have hV' := (hGraph (η,v) (hBall (hη.trans_le hE) hV) u hU (hcoord u)).mpr hstat'
    rw [hV', hRep, regularEnergy_shiftAuxFields_add_arg]
    congr 1
    dsimp only [a]
    abel

/-- Equality of the physical auxiliary fields on an overlap gives equality
of the literal native quotients there with the same free term and the same
Lebesgue normalizer. -/
theorem regularEnergyPrepared_quotient_eq_of_auxiliary_eq {ι : Type*} [Fintype ι]
    (probe : ι → Amp) (χ : ℝ → ℝ) (prepare : Amp → Amp) (E : Amp → ℝ)
    (a a' : Amp → Aux) {z : Amp} (h : a z = a' z) :
    regularEnergyLocalQuotient probe χ (fun w => Energy.action units (prepare w) 0 (a w)) E z =
      regularEnergyLocalQuotient probe χ (fun w => Energy.action units (prepare w) 0 (a' w)) E z := by
  simp only [regularEnergyLocalQuotient, h]

private theorem regularEnergy_translate_has_no_period {w : Amp} (hw : Amplitude w)
    (hNonzero : 0 < normAmp w) {a : Space3} (ha : a ≠ 0) :
    0 < normAmp (DS.translate a w - w) := by
  have hAmp := amplitude_translated hw a
  by_contra! h
  have hEq : ampLp (DS.translate a w) = ampLp w := by
    apply sub_eq_zero.mp
    rw [← ampLp_sub hAmp hw, ← norm_eq_zero, ampLp_norm (amplitude_sub hAmp hw)]
    exact le_antisymm h (Real.sqrt_nonneg _)
  have hPeriod := (frameRep_ampLp hAmp).symm.trans (hEq ▸ frameRep_ampLp hw)
  have hPeriods (j : ℕ) : DS.translate (j • a) w =ᵐ[volume] w := by
    induction j with
    | zero =>
      apply EventuallyEq.of_eq
      funext k i
      simp [DS.translate, cis]
    | succ j ih =>
      rw [succ_nsmul, ← QG.Canonical.BH.FractionSymbol.translate_add]
      have hstep : DS.translate (j • a) (DS.translate a w) =ᵐ[volume]
          DS.translate (j • a) w := hPeriod.mono fun k hk =>
        congrArg (fun z => cis (-inner ℝ k (j • a)) • z) hk
      exact hstep.trans ih
  have hToInf : Tendsto (fun j : ℕ => j • a) atTop (cocompact Space3) := by
    apply tendsto_cocompact_of_tendsto_dist_comp_atTop (0 : Space3)
    simp only [dist_zero_right, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul,
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const (norm_pos_iff.mpr ha)
  have hDecay := (pair_translate_tendsto w w).comp hToInf
  have hConst (j : ℕ) : pairAmp w (DS.translate (j • a) w) = pairAmp w w :=
    realFrame_pair_congr EventuallyEq.rfl (hPeriods j)
  change Tendsto (fun j : ℕ => pairAmp w (DS.translate (j • a) w)) atTop (𝓝 0) at hDecay
  simp only [hConst] at hDecay
  have hz : pairAmp w w = 0 := tendsto_nhds_unique tendsto_const_nhds hDecay
  rw [pair_norm_sq hw] at hz
  exact (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hNonzero.ne')) hz

private theorem regularEnergy_close_translated_entrances {w : Amp} (hw : X 6 w)
    (hNonzero : 0 < xNorm 6 w) (T : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ e > (0 : ℝ), ∀ x x' : Space3, ‖x‖ ≤ T → ‖x'‖ ≤ T →
      xNorm 6 (DS.translate x w - DS.translate x' w) < 2*e → ‖x'-x‖ < ρ := by
  let B := closedBall (0 : Space3) (2*T) ∩ {a | ρ ≤ ‖a‖}
  let D (a : Space3) := xNorm 6 (DS.translate a w - w)
  have hD : Continuous D := by
    have he (a : Space3) : phaseXTwo (coordinates 6 (DS.translate a w) - coordinates 6 w) = D a := by
      rw [← coordinates_sub (X_translate hw a) hw, phaseXTwo,
        ← xNorm_sq (x_sub (X_translate hw a) hw), Real.sqrt_sq (xNorm_nonneg _ _)]
    rw [← funext he]
    exact phaseXTwo_continuous.comp ((regularEnergyPrepared_coordinates_translate_continuous hw).sub
      continuous_const)
  have hPos (a : Space3) (ha : a ≠ 0) : 0 < D a := by
    change 0 < normAmp (xWeight 6 (DS.translate a w - w))
    rw [show xWeight 6 (DS.translate a w - w) = xWeight 6 (DS.translate a w) - xWeight 6 w by
      funext k
      exact smul_sub _ _ _, xWeight_translate]
    exact regularEnergy_translate_has_no_period hw hNonzero ha
  have hD' (x x' : Space3) : xNorm 6 (DS.translate x w - DS.translate x' w) = D (x'-x) := by
    rw [← xNorm_translate _ (-x), regularEnergy_translate_sub,
      QG.Canonical.BH.FractionSymbol.translate_add, QG.Canonical.BH.FractionSymbol.translate_add,
      neg_add_cancel, show -x + x' = x'-x by abel]
    have hz : DS.translate 0 w = w := by
      funext k i
      simp [DS.translate, cis]
    rw [hz, show w - DS.translate (x'-x) w = (-1 : ℝ) • (DS.translate (x'-x) w - w) by
      rw [neg_one_smul, neg_sub], xNorm_smul _ (x_sub (X_translate hw _) hw)]
    simp [D]
  have hB (x x' : Space3) (hx : ‖x‖ ≤ T) (hx' : ‖x'‖ ≤ T) (h : ρ ≤ ‖x'-x‖) :
      x'-x ∈ B := by
    refine ⟨?_,h⟩
    rw [mem_closedBall, dist_zero_right]
    have h' := norm_sub_le x' x
    linarith only [h',hx,hx']
  by_cases hn : B.Nonempty
  · have hK : IsCompact B := (isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const continuous_norm)
    obtain ⟨a,ha,hmin⟩ := hK.exists_isMinOn hn hD.continuousOn
    have ha₀ : a ≠ 0 := by
      have h : ρ ≤ ‖a‖ := ha.2
      exact (norm_pos_iff.mp (hρ.trans_le h))
    refine ⟨D a/2, half_pos (hPos a ha₀), fun x x' hx hx' hnear => ?_⟩
    by_contra! hf
    have hle : D a ≤ D (x'-x) := hmin (hB x x' hx hx' hf)
    rw [hD'] at hnear
    linarith only [hle,hnear]
  · refine ⟨1, zero_lt_one, fun x x' hx hx' _ => ?_⟩
    by_contra! hf
    exact hn ⟨x'-x,hB x x' hx hx' hf⟩

/-- On a bounded orbit of a nonzero entrance the same sufficiently small
free radius guarantees agreement of the physical stationary graphs on
every translated overlap. -/
theorem regularEnergyPrepared_stationaryGraph_bounded_overlap
    (A : Continuation g J) (t : ℝ) {C : ℝ}
    (hC : InverseBound (Energy.action units (A.y t) 0) (A.a t) C)
    {d : ℝ} {B : ℕ → ℝ} (hd : 0 < d) (chart : onBranch (A.y t) (A.a t) 6 d B (A.solve t))
    (hNonzero : 0 < xNorm 6 (A.y t)) (T : ℝ) (n : ℕ) (hn : n ≠ 0) :
    ∃ e > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ Z : Phase → StrongAux,
      Z 0 = 0 ∧ ContDiffOn ℝ n Z (ball 0 e) ∧
      (∀ Y : Amp, SmoothEnergy Y → xNorm 6 (Y - A.y t) < e →
        let η := coordinates 6 Y - coordinates 6 (A.y t)
        (∃ v : StrongAux, ‖v‖ < ε ∧ phaseSixAuxiliary (A.a t) (η,v) = A.solve t Y) ↔
          phaseSixAuxiliary (A.a t) (η,Z η) = A.solve t Y) ∧
      ∀ (y : Amp), SmoothEnergy y → ∀ x x' : Space3, ‖x‖ ≤ T → ‖x'‖ ≤ T →
        let u := DS.translate x y
        let u' := DS.translate x' y
        let η := coordinates 6 u - coordinates 6 (A.y t)
        let η' := coordinates 6 u' - coordinates 6 (A.y t)
        xNorm 6 (u - A.y t) < e → xNorm 6 (u' - A.y t) < e →
        shiftAuxFields x (phaseSixAuxiliary (A.a t) (η, Z η)) =
          shiftAuxFields x' (phaseSixAuxiliary (A.a t) (η', Z η')) := by
  obtain ⟨e₀,he₀,ρ,hρ,ε,hε,Z,hZ0,hZ,hSelected,hGraph⟩ :=
    regularEnergyPrepared_stationaryGraph_translation_overlap A t hC hd chart n hn
  have hy₀ := (A.lift t).2.1 6
  obtain ⟨e₁,he₁,hClose⟩ := regularEnergy_close_translated_entrances hy₀ hNonzero T hρ
  let e := min e₀ e₁
  refine ⟨e,lt_min he₀ he₁,ε,hε,Z,hZ0,hZ.mono (ball_subset_ball (min_le_left _ _)),
    (fun Y hY hNear => hSelected Y hY (hNear.trans_le (min_le_left _ _))),
    fun y hy x x' hx hx' => ?_⟩
  intro u u' η η' hu hu'
  have hNear (a : Space3) (h : xNorm 6 (DS.translate a y - A.y t) < e) :
      xNorm 6 (y - DS.translate (-a) (A.y t)) < e := by
    rw [← xNorm_translate _ a, regularEnergy_translate_sub,
      QG.Canonical.BH.FractionSymbol.translate_add, add_neg_cancel]
    have hz : DS.translate 0 (A.y t) = A.y t := by
      funext k i
      simp [DS.translate, cis]
    rwa [hz]
  have hDist : xNorm 6 (DS.translate (-x') (A.y t) - DS.translate (-x) (A.y t)) < 2*e₁ := by
    have ht := xNorm_add_le (x_sub (X_translate hy₀ (-x')) (hy 6))
      (x_sub (hy 6) (X_translate hy₀ (-x)))
    rw [show DS.translate (-x') (A.y t) - y + (y - DS.translate (-x) (A.y t)) =
      DS.translate (-x') (A.y t) - DS.translate (-x) (A.y t) by abel,
      show DS.translate (-x') (A.y t) - y = (-1 : ℝ) • (y - DS.translate (-x') (A.y t)) by
        rw [neg_one_smul, neg_sub],
      xNorm_smul _ (x_sub (hy 6) (X_translate hy₀ (-x'))), abs_neg, abs_one, one_mul] at ht
    have h₁ := hNear x hu
    have h₂ := hNear x' hu'
    exact (ht.trans_lt (add_lt_add h₂ h₁)).trans_le (by linarith only [min_le_right e₀ e₁])
  have hClose' := hClose (-x') (-x) (by simpa only [norm_neg] using hx')
    (by simpa only [norm_neg] using hx) hDist
  have hX : ‖x'-x‖ < ρ := by simpa only [neg_sub_neg] using hClose'
  exact hGraph y hy x x' hX (hu.trans_le (min_le_left _ _)) (hu'.trans_le (min_le_left _ _))

/-- The transported canonical graphs define a single physical lift over
their bounded translated apertures. Its action can therefore be used in
the literal quotient on every aperture, with the same exterior probes,
quadratic free term and Lebesgue normalizer. -/
theorem regularEnergyPrepared_stationaryGraph_glue
    (A : Continuation g J) (t : ℝ) {C : ℝ}
    (hC : InverseBound (Energy.action units (A.y t) 0) (A.a t) C)
    {d : ℝ} {B : ℕ → ℝ} (hd : 0 < d) (chart : onBranch (A.y t) (A.a t) 6 d B (A.solve t))
    (hNonzero : 0 < xNorm 6 (A.y t)) (T : ℝ) (n : ℕ) (hn : n ≠ 0) :
    ∃ e > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ Z : Phase → StrongAux, ∃ lift : Amp → Aux,
      Z 0 = 0 ∧ ContDiffOn ℝ n Z (ball 0 e) ∧
      ∀ (y : Amp), SmoothEnergy y → ∀ x : Space3, ‖x‖ ≤ T →
        let u := DS.translate x y
        let η := coordinates 6 u - coordinates 6 (A.y t)
        xNorm 6 (u - A.y t) < e →
        lift y = shiftAuxFields x (phaseSixAuxiliary (A.a t) (η, Z η)) ∧
        ((∃ v : StrongAux, ‖v‖ < ε ∧ phaseSixAuxiliary (A.a t) (η,v) = A.solve t u) ↔
          lift y = shiftAuxFields x (A.solve t u)) := by
  classical
  obtain ⟨e,he,ε,hε,Z,hZ₀,hZ,hSelected,hOverlap⟩ :=
    regularEnergyPrepared_stationaryGraph_bounded_overlap A t hC hd chart hNonzero T n hn
  let U (y : Amp) := {x : Space3 | ‖x‖ ≤ T ∧ xNorm 6 (DS.translate x y - A.y t) < e}
  let phase (y : Amp) (x : Space3) := coordinates 6 (DS.translate x y) - coordinates 6 (A.y t)
  let a (y : Amp) (x : Space3) := shiftAuxFields x (phaseSixAuxiliary (A.a t) (phase y x, Z (phase y x)))
  let lift (y : Amp) := if h : (U y).Nonempty then a y h.choose else 0
  refine ⟨e,he,ε,hε,Z,lift,hZ₀,hZ,fun y hy x hx => ?_⟩
  intro u η hNear
  have h : (U y).Nonempty := ⟨x,hx,hNear⟩
  have h' : h.choose ∈ U y := h.choose_spec
  have hLift : lift y = a y x := by
    rw [show lift y = a y h.choose by simp only [lift, dite_eq_left h]]
    exact hOverlap y hy h.choose x h'.1 hx h'.2 hNear
  refine ⟨hLift, (hSelected u (smoothEnergy_translate hy x) hNear).trans ?_⟩
  rw [hLift]
  exact (regularEnergy_shiftAuxFields_injective x).eq_iff.symm

end QG.Scalar.Fields
