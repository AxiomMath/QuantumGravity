import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedOfferWordLoad

/-! Exterior word bounds on the actual reopened auxiliary graph. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical QG.Geometry
open QG.Scalar.Geometry.Dirichlet
open scoped ContDiff ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private slotValueMap slotValueMap_norm_le_of_bounds
  from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceDilatedLoad
open private densityValuePerturbation_shiftJet scaleRates_shiftJet_entry
  from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferDilatedLoad
open private word_differentiable word_add word_pi from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedOfferExteriorBackground
open private spatialDifferentialWord_const_smul from QG.Scalar.Geometry.MassVariation.MassRayDensitySpatialJets
open private entranceSpatial_finset_sum entranceSpatial_sub entranceSpatial_partialD_eq_append
  from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceWordLoad
open private reopenedNewtonLoad from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedOfferCommutedLoad
open private word_dilate wordAux_regular from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedOfferWordEquation
open private entranceWordEnvelope entranceHessianEnvelope entranceWordEnvelope_nonneg
  entranceHessianEnvelope_continuous word_le_entranceWordEnvelope
  from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceAnnularWords
open private memLp_restrict_closedBall from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceInterior
open private ball_L4_bound from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceSecondDecay
open private unit_ball_shell from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceFirstDecay

set_option maxHeartbeats 2500000
set_option maxRecDepth 3500

private theorem word_clm {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Space3 → E} {n : ℕ}
    (L : E →L[ℝ] F) (hf : ContDiff ℝ n f) (w : List Axis) (hw : w.length ≤ n) :
    spatialDifferentialWord (L ∘ f) w = L ∘ spatialDifferentialWord f w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have ht : w.length < n := by simp only [List.length_cons] at hw; omega
    simp only [spatialDifferentialWord_cons, ih ht.le]
    funext x
    simp only [spatialDirection, fderiv_comp x L.differentiableAt (word_differentiable hf ht x),
      ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, Function.comp_apply]

private theorem word_sub_at {f g : Function3} {x : Space3} (w : List Axis)
    (hf : ContDiffAt ℝ (↑w.length : ℕ∞ω) f x)
    (hg : ContDiffAt ℝ (↑w.length : ℕ∞ω) g x) :
    spatialDifferentialWord (fun y => f y - g y) w x =
      spatialDifferentialWord f w x - spatialDifferentialWord g w x := by
  have hn : (↑w.length : ℕ∞ω) ≠ (∞ : ℕ∞ω) := by simp
  have h := (hf.eventually hn).and (hg.eventually hn)
  obtain ⟨O,hO,hh,hx⟩ := _root_.mem_nhds_iff.mp h
  exact entranceSpatial_sub hh w
    (fun y hy => (hO hy).1.contDiffWithinAt) (fun y hy => (hO hy).2.contDiffWithinAt) hx

private theorem auxiliary_value_words {a : Aux} {r : ℝ} {n : ℕ}
    (ha : ∀ j, ContDiff ℝ n (auxiliarySlot a j)) (base : Space3 → ValueCoordinates)
    (hBase : ContDiff ℝ n base) :
    let b := dilatedAux a r
    let Z := base + slotValueMap ∘ (fun x j => auxiliarySlot b j x)
    ContDiff ℝ n Z ∧ ∀ w : List Axis, w.length ≤ n → ∀ x,
      spatialDifferentialWord Z w x =
        spatialDifferentialWord base w x + slotValueMap (fun j => spatialDifferentialWord (auxiliarySlot b j) w x) := by
  let b := dilatedAux a r
  have hb (j : AuxiliarySlot) : ContDiff ℝ n (auxiliarySlot b j) := by
    rw [funext (auxiliarySlot_dilatedAux _ _ _)]
    exact (ha j).comp (contDiff_id.const_smul r)
  have hV : ContDiff ℝ n (fun x j => auxiliarySlot b j x) := contDiff_pi.mpr hb
  refine ⟨hBase.add (slotValueMap.contDiff.comp hV),fun w hw x => ?_⟩
  rw [word_add hBase (slotValueMap.contDiff.comp hV) w hw,
    word_clm slotValueMap hV w hw, word_pi hb w hw]
  rfl

private theorem auxiliary_rate_words {b : Aux} {n : ℕ}
    (hb : ∀ j, ContDiff ℝ (↑(n+1) : ℕ∞ω) (auxiliarySlot b j))
    (base : Function3) (hBase : ContDiff ℝ n base) (i : RateIndex) :
    let D := base + fun x => ∑ l : AuxiliarySlot × Axis,
      partialD (auxiliarySlot b l.1) l.2 x * rateGradientEntry l i
    ContDiff ℝ n D ∧ ∀ w : List Axis, w.length ≤ n → ∀ x,
      spatialDifferentialWord D w x = spatialDifferentialWord base w x +
        ∑ l : AuxiliarySlot × Axis,
          spatialDifferentialWord (auxiliarySlot b l.1) (w ++ [l.2]) x * rateGradientEntry l i := by
  let v (l : AuxiliarySlot × Axis) := partialD (auxiliarySlot b l.1) l.2
  let g : Function3 := fun y => ∑ l, v l y * rateGradientEntry l i
  have hv (l : AuxiliarySlot × Axis) : ContDiff ℝ n (v l) := partialD_smooth (hb l.1) l.2
  have hg : ContDiff ℝ n g := ContDiff.sum fun l _ => (hv l).mul contDiff_const
  refine ⟨hBase.add hg,fun w hw x => ?_⟩
  change spatialDifferentialWord (base + g) w x = _
  rw [word_add hBase hg w hw]
  simp only [Pi.add_apply, add_right_inj]
  dsimp only [g]
  rw [entranceSpatial_finset_sum Finset.univ isOpen_univ _ _
    (fun l _ => (((hv l).of_le (by exact_mod_cast hw)).mul contDiff_const).contDiffOn) (mem_univ x)]
  apply Finset.sum_congr rfl
  intro l _
  have hmul : (fun y => v l y * rateGradientEntry l i) = rateGradientEntry l i • v l := by
    funext y
    exact mul_comm _ _
  rw [hmul, spatialDifferentialWord_const_smul, ← entranceSpatial_partialD_eq_append]
  exact mul_comm _ _

private theorem auxiliary_topWord {b : Aux} (w : List Axis)
    (hb : ∀ j, ContDiff ℝ (↑(2+w.length) : ℕ∞ω) (auxiliarySlot b j))
    (j : AuxiliarySlot) (k l : Axis) :
    spatialDifferentialWord (auxiliarySlot b j) ((w ++ [k]) ++ [l]) =
      partialD (partialD (auxiliarySlot (entranceSpatialAuxWord w b) j) k) l := by
  have hlow : ContDiff ℝ (↑(w.length+1) : ℕ∞ω) (auxiliarySlot b j) :=
    (hb j).of_le (by exact_mod_cast (show w.length+1 ≤ 2+w.length by omega))
  have hhigh : ContDiff ℝ (↑((w ++ [k]).length+1) : ℕ∞ω) (auxiliarySlot b j) := by
    simpa only [List.length_append, List.length_singleton, Nat.add_comm 2, Nat.add_assoc] using hb j
  rw [← entranceSpatial_partialD_eq_append, entranceSpatialWord_partialD_comm _ l hhigh,
    ← entranceSpatial_partialD_eq_append, entranceSpatialWord_partialD_comm w k hlow,
    auxiliarySlot_entranceSpatialAuxWord]

private theorem auxiliary_rateWord_norm (b : Aux) (w : List Axis) (x : Space3)
    (i : RateIndex) {M : ℝ}
    (hw : ∀ l : AuxiliarySlot × Axis, ‖spatialDifferentialWord (auxiliarySlot b l.1) (w ++ [l.2]) x‖ ≤ M) :
    ‖∑ l : AuxiliarySlot × Axis,
      spatialDifferentialWord (auxiliarySlot b l.1) (w ++ [l.2]) x * rateGradientEntry l i‖ ≤
      (∑ l : AuxiliarySlot × Axis, ‖rateGradientEntry l i‖) * M := by
  calc
    _ ≤ ∑ l : AuxiliarySlot × Axis,
        ‖spatialDifferentialWord (auxiliarySlot b l.1) (w ++ [l.2]) x * rateGradientEntry l i‖ :=
      norm_sum_le _ _
    _ ≤ ∑ l : AuxiliarySlot × Axis, ‖rateGradientEntry l i‖ * M := by
      exact Finset.sum_le_sum fun l _ => by
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (hw l) (norm_nonneg _)
    _ = _ := (Finset.sum_mul ..).symm

/-- The commuted developed load has a small top Hessian coefficient.
Ordered words of length one less than the top order enter linearly. -/
theorem exists_reopenedOffer_commutedWord_bound (c : Constants) (n : ℕ) (hn : 0 < n) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧
      ∀ {S ξ t : ℝ} {v : CarrierData} {Z : ℝ → Development} {A : ℝ → Aux}
        (_hv : RestartInput S ξ v) (_hAux : ∀ θ j, ContDiff ℝ 20 (auxiliarySlot (A θ) j))
        (_hWeak : CarrierOfferWeakResidual c v Z t A) (θ : ℝ)
        (_hOld : RegularOfferDensity c (fun y => offerDensityValues (Z θ) (t,y))
          (fun y => offerDensityRates c (Z θ) (t,y)) (fun y => (Z θ).2 (t,y)))
        (r : ℝ) (x : Space3) (w : List Axis), w.length = n → n ≤ 17 →
        let b := dilatedAux (A θ) r
        ∀ {F P Q : ℝ}, 0 ≤ F → 0 < P → 0 ≤ Q → P+F < δ →
          ReopenedOfferAnnularWordBackground c v (Z θ) t r x (n+1) F →
          (∀ l : List Axis, l.length ≤ n → ∀ j,
            ‖spatialDifferentialWord (auxiliarySlot b j) l x‖ ≤ P) →
          (∀ l : List Axis, l.length = n+1 → ∀ j,
            ‖spatialDifferentialWord (auxiliarySlot b j) l x‖ ≤ Q) →
          ∀ j, let d := entranceSpatialAuxWord w b
            ‖divergence (fun i y => physicalVacuumFlux c d y i j) x‖ ≤
              K * ((P+F)^2 + (P+F)*Q + (P+F)*entranceHessianEnvelope d x) := by
  obtain ⟨δ₀,K₀,hδ₀,hK₀,hLoad⟩ := exists_reopenedOfferWord_load_bound c n hn
  let M := ∑ i : RateIndex, ∑ l : AuxiliarySlot × Axis, ‖rateGradientEntry l i‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => norm_nonneg _
  let L := 1 + ‖slotValueMap‖ + M
  have hL₁ : 1 ≤ L := by dsimp [L]; linarith [norm_nonneg slotValueMap]
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  have hLv : ‖slotValueMap‖ ≤ L := by dsimp [L]; linarith
  have hLr (i : RateIndex) : ∑ l : AuxiliarySlot × Axis, ‖rateGradientEntry l i‖ ≤ L := by
    have hm : (∑ l : AuxiliarySlot × Axis, ‖rateGradientEntry l i‖) ≤ M :=
      Finset.single_le_sum (f := fun i => ∑ l : AuxiliarySlot × Axis, ‖rateGradientEntry l i‖)
        (fun i _ => Finset.sum_nonneg fun l _ => norm_nonneg _) (Finset.mem_univ i)
    exact hm.trans (le_add_of_nonneg_left (by positivity))
  let ε := min δ₀ ((1 : ℝ) / (3 : ℝ)^(n+1))
  have hε : 0 < ε := lt_min hδ₀ (by positivity)
  refine ⟨ε/L, 4*K₀*L^2, div_pos hε hL, by positivity, ?_⟩
  intro S ξ t v Z A hv hAux hWeak θ hOld r x w hw hnMax b F P Q hF hP hQ hSmall hBack hLow hHigh j
  dsimp only
  let a := A θ
  let Z₀ := fun p => densityValuePerturbation (offerDensityValues (Z θ) (t,r • p))
  let D₀ := fun p => scaleRates r (offerDensityRates c (Z θ) (t,r • p))
  let Zb := fun p => densityValuePerturbation ((offerDensityValues (Z θ) (t,r • p)).shiftBy
    (restartFreeValueIncrement c v (r • p)) 1)
  let Db := fun p => scaleRates r ((offerDensityRates c (Z θ) (t,r • p)).shiftBy
    (restartFreeRateIncrement c v (r • p)) 1)
  let Z₁ := fun p => densityValuePerturbation (reopenedOfferValues c v (Z θ) t a (r • p))
  let D₁ := fun p => scaleRates r (reopenedOfferRates c v (Z θ) t a (r • p))
  have hZ₀ : ReopenedOfferWordBound Z₀ x (n+1) F := hBack.1.1
  have hZb : ReopenedOfferWordBound Zb x (n+1) F := hBack.1.2
  have hD₀ (i : RateIndex) : ReopenedOfferWordBound (fun p => (D₀ p).entry i) x (n+1) F := (hBack.2 i).1
  have hDb (i : RateIndex) : ReopenedOfferWordBound (fun p => (Db p).entry i) x (n+1) F := (hBack.2 i).2
  have ha (l : AuxiliarySlot) : ContDiff ℝ (↑(n+2) : ℕ∞ω) (auxiliarySlot a l) :=
    (hAux θ l).of_le (by exact_mod_cast (show n+2 ≤ 20 by omega))
  have hb (l : AuxiliarySlot) : ContDiff ℝ (↑(n+2) : ℕ∞ω) (auxiliarySlot b l) := by
    rw [funext (auxiliarySlot_dilatedAux _ _ _)]
    exact (ha l).comp (contDiff_id.const_smul r)
  have hZeq : Z₁ = Zb + slotValueMap ∘ (fun p l => auxiliarySlot b l p) :=
    funext fun p => densityValuePerturbation_shiftJet _ a (r • p)
  have hDeq (i : RateIndex) : (fun p => (D₁ p).entry i) = (fun p => (Db p).entry i) +
      (fun p => ∑ l : AuxiliarySlot × Axis, partialD (auxiliarySlot b l.1) l.2 p * rateGradientEntry l i) :=
    funext fun p => scaleRates_shiftJet_entry
      (fun l => (ha l).of_le (by exact_mod_cast (show 1 ≤ n+2 by omega))) _ r i p
  have hZv := auxiliary_value_words (r := r)
    (fun l => (ha l).of_le (by exact_mod_cast Nat.le_succ (n+1))) Zb hZb.1
  change ContDiff ℝ (↑(n+1) : ℕ∞ω) (Zb + slotValueMap ∘ (fun p l => auxiliarySlot b l p)) ∧
    _ at hZv
  rw [← hZeq] at hZv
  have hDr (i : RateIndex) := auxiliary_rate_words (n := n+1) hb _ (hDb i).1 i
  have hDr' (i : RateIndex) : ContDiff ℝ (↑(n+1) : ℕ∞ω) (fun p => (D₁ p).entry i) ∧
      ∀ l : List Axis, l.length ≤ n+1 → ∀ y,
        spatialDifferentialWord (fun p => (D₁ p).entry i) l y =
          spatialDifferentialWord (fun p => (Db p).entry i) l y +
          ∑ k : AuxiliarySlot × Axis,
            spatialDifferentialWord (auxiliarySlot b k.1) (l ++ [k.2]) y * rateGradientEntry k i := by
    rw [hDeq]
    exact hDr i
  let d := entranceSpatialAuxWord w b
  let T := entranceHessianEnvelope d x
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let G := L*(P+F)
  let H := G+L*Q
  let J := G+L*T
  have hG : 0 < G := mul_pos hL (add_pos_of_pos_of_nonneg hP hF)
  have hFG : F ≤ G := (le_add_of_nonneg_left hP.le).trans
    (le_mul_of_one_le_left (by positivity) hL₁)
  have hGH : G ≤ H := le_add_of_nonneg_right (by dsimp [L]; positivity)
  have hGε : G < ε := by simpa only [G, mul_comm L] using (lt_div_iff₀ hL).mp hSmall
  have hG₀ : G < δ₀ := hGε.trans_le (min_le_left _ _)
  have hGSize : (3 : ℝ)^(n+1) * G ≤ 1 := by
    have hg := (hGε.le.trans (min_le_right _ _))
    exact by simpa only [mul_comm] using (le_div_iff₀ (by positivity : 0 < (3 : ℝ)^(n+1))).mp hg
  have hCost {U : ℝ} : F + L*U ≤ G + L*U := add_le_add hFG le_rfl
  have hCostP : F + L*P ≤ G := by
    dsimp [G]
    rw [mul_add, add_comm (L*P)]
    exact add_le_add_left (le_mul_of_one_le_left hF hL₁) _
  have hzPrice (l : List Axis) (hl : l.length ≤ n+1) {U : ℝ} (hU : 0 ≤ U)
      (h : ∀ j, ‖spatialDifferentialWord (auxiliarySlot b j) l x‖ ≤ U) :
      ‖spatialDifferentialWord Z₁ l x‖ ≤ F + L*U := by
    rw [hZv.2 l hl x]
    exact (norm_add_le _ _).trans (add_le_add (hZb.2 l hl)
      ((slotValueMap_norm_le_of_bounds U hU _ h).trans (mul_le_mul_of_nonneg_right hLv hU)))
  have hdPrice (i : RateIndex) (l : List Axis) (hl : l.length ≤ n+1)
      {U : ℝ} (hU : 0 ≤ U)
      (h : ∀ k : AuxiliarySlot × Axis, ‖spatialDifferentialWord
        (auxiliarySlot b k.1) (l ++ [k.2]) x‖ ≤ U) :
      ‖spatialDifferentialWord (fun p => (D₁ p).entry i) l x‖ ≤ F + L*U := by
    rw [(hDr' i).2 l hl x]
    exact (norm_add_le _ _).trans (add_le_add ((hDb i).2 l hl)
      ((auxiliary_rateWord_norm b l x i h).trans (mul_le_mul_of_nonneg_right (hLr i) hU)))
  have hDlow (i : RateIndex) (l : List Axis) (hl : l.length < n) :
      ‖spatialDifferentialWord (fun p => (D₁ p).entry i) l x‖ ≤ G :=
    (hdPrice i l (by omega) hP.le
      (fun k => hLow _ (by simp only [List.length_append,List.length_singleton]; omega) k.1)).trans hCostP
  have hHighest (k : Axis) (i : RateIndex) :
      ‖spatialDifferentialWord (fun p => (D₁ p).entry i) (w ++ [k]) x‖ ≤ J := by
    refine (hdPrice i _ (by simp [hw]) hT (fun l => ?_)).trans hCost
    have hbr (j : AuxiliarySlot) :
        ContDiff ℝ (↑(2+w.length) : ℕ∞ω) (auxiliarySlot b j) := by
      rw [hw, Nat.add_comm]
      exact hb j
    rw [auxiliary_topWord w hbr l.1 k l.2]
    exact Finset.single_le_sum (f := fun p : (AuxiliarySlot × Axis) × Axis =>
      ‖partialD (partialD (auxiliarySlot d p.1.1) p.1.2) p.2 x‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ ((l.1,k),l.2))
  have h1 := hLoad Z₁ D₁ hZv.1 (fun i => (hDr' i).1) w hw x hG hGH hGSize hG₀
    (fun l hl => (hzPrice l (by omega) hP.le (hLow l hl)).trans hCostP)
    (fun l hl => (hzPrice l hl.le hQ (hHigh l hl)).trans hCost) hDlow
    (fun i l hl => by
      rcases lt_or_eq_of_le hl with ht | he
      · exact (hDlow i l ht).trans hGH
      · exact (hdPrice i l (by omega) hQ (fun k => hHigh _ (by simp [he]) k.1)).trans hCost)
    hHighest j
  have h0 := hLoad Z₀ D₀ hZ₀.1 (fun i => (hD₀ i).1) w hw x hG le_rfl hGSize hG₀
    (fun l hl => (hZ₀.2 l (by omega)).trans hFG) (fun l hl => (hZ₀.2 l hl.le).trans hFG)
    (fun i l hl => ((hD₀ i).2 l (by omega)).trans hFG)
    (fun i l hl => ((hD₀ i).2 l (by omega)).trans hFG)
    (fun k i => ((hD₀ i).2 (w ++ [k]) (by simp [hw])).trans hFG) j
  have hEq := reopenedOffer_dilatedNewtonEquation_word hv hAux hWeak θ hOld r w (hw ▸ hnMax) j
  have he : divergence (fun i y => physicalVacuumFlux c d y i j) =
      spatialDifferentialWord (fun y => reopenedNewtonLoad c Z₁ D₁ j y - reopenedNewtonLoad c Z₀ D₀ j y) w := by
    simpa only [d, Z₀, Z₁, D₀, D₁, a, reopenedNewtonLoad, perturbValues_densityValuePerturbation] using hEq
  rw [he, word_sub_at w (by rw [hw]; exact h1.1) (by rw [hw]; exact h0.1)]
  refine (norm_sub_le _ _).trans ((add_le_add h1.2 h0.2).trans ?_)
  change K₀ * G * (H + J) + K₀ * G * (G + G) ≤ _
  dsimp [G,H,J]
  nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hK₀ (sq_nonneg L)) (add_nonneg hP.le hF)) hQ,
    mul_nonneg (mul_nonneg (mul_nonneg hK₀ (sq_nonneg L)) (add_nonneg hP.le hF)) hT]

private theorem exteriorWordEnvelope_L4 {b : Aux} {d : ℕ}
    (hb : ∀ j, ContDiff ℝ (↑(2+d) : ℕ∞ω) (auxiliarySlot b j))
    (z : Space3) {C : ℝ}
    (h : ∀ w : List Axis, w.length = d →
      auxiliaryLocalHessianL4 (entranceSpatialAuxWord w b) z ≤ C) :
    Continuous (entranceWordEnvelope b d) ∧
      lpNorm (entranceWordEnvelope b d) 4 (volume.restrict (closedBall z (1/4))) ≤ (3 : ℝ)^d * C := by
  have hReg (w : Fin d → Axis) : Continuous (entranceHessianEnvelope
      (entranceSpatialAuxWord (List.ofFn w) b)) :=
    entranceHessianEnvelope_continuous (wordAux_regular (List.ofFn w)
      (fun j => by rw [List.length_ofFn]; exact hb j))
  have he : entranceWordEnvelope b d = ∑ w : Fin d → Axis,
      entranceHessianEnvelope (entranceSpatialAuxWord (List.ofFn w) b) := by
    funext x
    rw [Finset.sum_apply]
    rfl
  rw [he]
  refine ⟨?_,?_⟩
  · rw [← he]
    exact continuous_finsetSum Finset.univ (fun w _ => hReg w)
  · have hs := lpNorm_sum_le (s := Finset.univ)
      (fun w _ => memLp_restrict_closedBall (hReg w) z) (by norm_num)
    refine hs.trans ((Finset.sum_le_sum (g := fun _ => C) fun w _ =>
      h (List.ofFn w) List.length_ofFn).trans_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, Axis]
    norm_num

/-- The next word source price follows from pointwise lower derivatives
and the restricted L⁴ envelope of the preceding words. -/
theorem reopenedOffer_exteriorWordSourcePrice
    {c : Constants} {S ξ t : ℝ} {v : CarrierData} {Z : ℝ → Development} {A : ℝ → Aux}
    (hv : RestartInput S ξ v) (hAux : ∀ θ j, ContDiff ℝ 20 (auxiliarySlot (A θ) j))
    (hWeak : CarrierOfferWeakResidual c v Z t A) (θ : ℝ)
    (hOld : RegularOfferDensity c (fun y => offerDensityValues (Z θ) (t,y))
      (fun y => offerDensityRates c (Z θ) (t,y)) (fun y => (Z θ).2 (t,y)))
    (m : ℕ) (hm : m+1 ≤ 17) {η T B R₀ C₀ Rback A₀ : ℝ} (hη : 1 ≤ η)
    (hB : 0 ≤ B) (hC₀ : 0 ≤ C₀) (hA₀ : 0 ≤ A₀)
    (hBack : ∀ (r : ℝ) (x : Space3), Rback ≤ r → (1/2 : ℝ) ≤ ‖x‖ →
      ReopenedOfferAnnularWordBackground c v (Z θ) t r x (m+2) (A₀/r))
    (hPoint : ∀ x : Space3, T ≤ ‖x‖ → ∀ w : List Axis, w.length ≤ m+1 →
      ∀ j, ‖spatialDifferentialWord (auxiliarySlot (A θ) j) w x‖ ≤ B / ‖x‖ ^ (w.length+1))
    (hLocal : ∀ (r : ℝ) (z : Space3), R₀ ≤ r → η ≤ ‖z‖ → ∀ w : List Axis, w.length = m →
      auxiliaryLocalHessianL4 (entranceSpatialAuxWord w (dilatedAux (A θ) r)) z ≤ C₀ / r) :
    ExteriorWordSourcePrice c (A θ) (m+1) η := by
  obtain ⟨δ,K,hδ,hK,hLoad⟩ := exists_reopenedOffer_commutedWord_bound c (m+1) (Nat.succ_pos _)
  let B₁ := (2 : ℝ)^(m+2) * B + 1
  let M := B₁+A₀
  have hB₁ : 0 < B₁ := by dsimp [B₁]; positivity
  have hM : 0 < M := add_pos_of_pos_of_nonneg hB₁ hA₀
  let R := max 1 (max R₀ (max Rback (max (2*T) (1+M/δ))))
  let V := (volume (closedBall (0 : Space3) (1/4)) ^ (1/4 : ℝ)).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  let B₂ := M^2 * V + M * ((3 : ℝ)^m * C₀)
  refine ⟨R,max K M,B₂,le_max_left _ _,hK.trans (le_max_left _ _),by dsimp [B₂]; positivity,?_⟩
  intro r z hr hz w hw
  have hr₁ : 1 ≤ r := (le_max_left _ _).trans hr
  have hrp : 0 < r := zero_lt_one.trans_le hr₁
  have hrR₀ : R₀ ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
  have hrBack : Rback ≤ r := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hr))
  have hrT : max (2*T) (1+M/δ) ≤ r :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hr))
  let b := dilatedAux (A θ) r
  let d := entranceSpatialAuxWord w b
  let Q := entranceWordEnvelope b m
  let W : Function3 := fun x => M^2/r + M*Q x
  let ν := volume.restrict (closedBall z (1/4))
  have hQc : Continuous Q ∧ lpNorm Q 4 ν ≤ (3 : ℝ)^m * (C₀/r) := by
    apply exteriorWordEnvelope_L4 (fun j => ?_) z (fun l hl => hLocal r z hrR₀ hz l hl)
    rw [funext (auxiliarySlot_dilatedAux _ _ _)]
    exact ((hAux θ j).of_le (by exact_mod_cast (show 2+m ≤ 20 by omega))).comp
      (contDiff_id.const_smul r)
  have hQ (x : Space3) : 0 ≤ Q x := entranceWordEnvelope_nonneg b m x
  have hW (x : Space3) : 0 ≤ W x :=
    add_nonneg (div_nonneg (sq_nonneg M) hrp.le) (mul_nonneg hM.le (hQ x))
  refine ⟨W,hW,memLp_restrict_closedBall (continuous_const.add (continuous_const.mul hQc.1)) z,?_,?_⟩
  · change lpNorm W 4 ν ≤ B₂ / r
    have hConst : MemLp (fun _ : Space3 => M^2/r) 4 ν :=
      memLp_restrict_closedBall continuous_const z
    refine (lpNorm_add_le (g := M • Q) hConst (by norm_num)).trans ?_
    rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hM.le]
    exact (add_le_add (ball_L4_bound (f := fun _ => M^2/r) continuous_const z
      (by positivity) (fun _ _ => (Real.norm_of_nonneg (by positivity : 0 ≤ M^2/r)).le))
      (mul_le_mul_of_nonneg_left hQc.2 hM.le)).trans_eq (by dsimp [B₂]; ring)
  · intro j x hx
    have hs : (1/2 : ℝ) ≤ ‖x‖ := unit_ball_shell ((by norm_num : (3/4 : ℝ) ≤ 1).trans
      (hη.trans hz)) hx
    have hHalf : r/2 ≤ ‖r • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg hrp.le]
      nlinarith only [mul_le_mul_of_nonneg_left hs hrp.le]
    have hFar : T ≤ ‖r • x‖ := by
      have h := (le_max_left (2*T) (1+M/δ)).trans hrT
      exact (show T ≤ r/2 by linarith).trans hHalf
    have hLow (l : List Axis) (hl : l.length ≤ m+1) (u : AuxiliarySlot) :
        ‖spatialDifferentialWord (auxiliarySlot b u) l x‖ ≤ B₁/r := by
      have hReg : ContDiff ℝ (↑l.length : ℕ∞ω) (auxiliarySlot (A θ) u) :=
        (hAux θ u).of_le (by exact_mod_cast (show l.length ≤ 20 by omega))
      rw [funext (auxiliarySlot_dilatedAux _ _ _), word_dilate r l hReg]
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_of_nonneg (pow_nonneg hrp.le _)]
      calc
        _ ≤ r^l.length * (B / ‖r • x‖ ^ (l.length+1)) :=
          mul_le_mul_of_nonneg_left (hPoint _ hFar l hl u) (by positivity)
        _ ≤ r^l.length * (B / (r/2) ^ (l.length+1)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hB (by positivity)
            (pow_le_pow_left₀ (by positivity) hHalf _)) (by positivity)
        _ = (2 : ℝ)^(l.length+1)*B/r := by
          rw [div_pow, div_div_eq_mul_div, pow_succ r]
          field_simp
        _ ≤ _ := by
          apply div_le_div_of_nonneg_right _ hrp.le
          exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
            (by omega)) hB).trans (le_add_of_nonneg_right zero_le_one)
    have hSmall : B₁/r + A₀/r < δ := by
      have h₁ := (le_max_right (2*T) (1+M/δ)).trans hrT
      have h₂ := (div_lt_iff₀ hδ).mp (show M/δ < r by linarith)
      rw [← add_div, div_lt_iff₀ hrp, mul_comm]
      exact h₂
    have h := hLoad hv hAux hWeak θ hOld r x w hw hm (div_nonneg hA₀ hrp.le)
      (div_pos hB₁ hrp) (hQ x) hSmall (hBack r x hrBack hs) hLow
      (fun l hl u => word_le_entranceWordEnvelope b l hl u x) j
    rw [← add_div] at h
    let J := entranceHessianEnvelope d x
    have hJ : 0 ≤ J := Finset.sum_nonneg fun _ _ => norm_nonneg _
    change _ ≤ max K M * ((max K M/r) * J + W x)
    refine h.trans ?_
    have hMr : M/r ≤ M := div_le_self hM.le hr₁
    have hTop := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_right K M) hrp.le) hJ
    have hProd := mul_le_mul_of_nonneg_right hMr (hQ x)
    have hSquare : (M/r)^2 ≤ M^2/r := by
      calc
        _ = (M/r)*(M/r) := by ring
        _ ≤ M*(M/r) := mul_le_mul_of_nonneg_right hMr (div_nonneg hM.le hrp.le)
        _ = _ := by ring
    calc
      _ ≤ K * ((max K M/r) * J + W x) := by
        apply mul_le_mul_of_nonneg_left _ hK
        dsimp [W]
        linarith only [hTop,hProd,hSquare]
      _ ≤ _ := by
        have hNonneg : 0 ≤ max K M/r * J + W x :=
          add_nonneg (mul_nonneg (div_nonneg (hM.le.trans (le_max_right _ _)) hrp.le) hJ) (hW x)
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hNonneg

end QG.Scalar.Geometry.AuxiliaryPrice
