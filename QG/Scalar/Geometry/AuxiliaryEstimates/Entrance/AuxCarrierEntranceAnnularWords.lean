import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceTameWords

/-! Annular recovery of higher ordered spatial derivatives. -/
noncomputable section

open Filter Set Metric MeasureTheory QG.ScalarModel QG.Canonical QG.Geometry QG.Scalar.Geometry.Dirichlet
open scoped ContDiff ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private densityValuePerturbation_split slotValueMap slotValueMap_norm_le_of_bounds from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceDilatedLoad

open private spatialDifferentialWord_add spatialDifferentialWord_pi from
  QG.Scalar.Geometry.MassVariation.MassRayDensitySpatialJets

open private spatialDifferentialWord_clm from QG.Scalar.Geometry.MassVariation.MassRaySpatialMultiplierOrbit

open private entranceSpatial_partialD_eq_append from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceWordLoad

open private entranceSpatialWord_dilate from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceWordInterior

open private memLp_restrict_closedBall cutoff_value_L4_le_ball from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceInterior

open private ball_L4_bound from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceSecondDecay

/-- The affine value coordinate formula differentiated on the same graph. -/
private theorem CarrierEntranceSlice.dilatedValue_word
    {c : Constants} {Q : ℝ} {u : CarrierData} {a : ℝ → Aux}
    (E : CarrierEntranceSlice c Q u a) (t r : ℝ)
    (ha : ∀ j, ContDiff ℝ ∞ (auxiliarySlot (a t) j)) (w : List Axis) (x : Space3) :
    let b := dilatedAux (a t) r
    let Z₀ := fun y => densityValuePerturbation (baseDensityValues c (E.amplitude t) 0 (r • y))
    let Z := fun y => densityValuePerturbation (baseDensityValues c (E.amplitude t) (a t) (r • y))
    ContDiff ℝ ∞ Z₀ → ContDiff ℝ ∞ Z ∧
      spatialDifferentialWord Z w x = spatialDifferentialWord Z₀ w x +
        slotValueMap (fun j => spatialDifferentialWord (auxiliarySlot b j) w x) := by
  dsimp only
  intro hZ₀
  let b := dilatedAux (a t) r
  let Z₀ := fun y => densityValuePerturbation (baseDensityValues c (E.amplitude t) 0 (r • y))
  let Z := fun y => densityValuePerturbation (baseDensityValues c (E.amplitude t) (a t) (r • y))
  let V := fun y j => auxiliarySlot b j y
  have hb (j : AuxiliarySlot) : ContDiff ℝ ∞ (auxiliarySlot b j) := by
    rw [funext (auxiliarySlot_dilatedAux _ _ _)]
    exact (ha j).comp (contDiff_id.const_smul r)
  have hV : ContDiff ℝ ∞ V := contDiff_pi.mpr hb
  have hEq : Z = Z₀ + slotValueMap ∘ V :=
    funext fun p => densityValuePerturbation_split c (E.amplitude t) (a t) (r • p)
  change ContDiff ℝ ∞ Z ∧ spatialDifferentialWord Z w x = _
  rw [hEq]
  refine ⟨hZ₀.add (slotValueMap.contDiff.comp hV), ?_⟩
  rw [spatialDifferentialWord_add (fun n => hZ₀.of_le (by simp))
    (fun n => (slotValueMap.contDiff.comp hV).of_le (by simp)),
    spatialDifferentialWord_clm slotValueMap (fun n => hV.of_le (by simp)),
    spatialDifferentialWord_pi (fun j n => (hb j).of_le (by simp))]
  rfl

private def entranceHessianEnvelope (b : Aux) (x : Space3) : ℝ :=
  ∑ i : (AuxiliarySlot × Axis) × Axis,
    ‖partialD (partialD (auxiliarySlot b i.1.1) i.1.2) i.2 x‖

private def entranceWordEnvelope (b : Aux) (d : ℕ) (x : Space3) : ℝ :=
  ∑ w : Fin d → Axis, entranceHessianEnvelope (entranceSpatialAuxWord (List.ofFn w) b) x

private theorem entranceHessianEnvelope_nonneg (b : Aux) (x : Space3) :
    0 ≤ entranceHessianEnvelope b x :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

private theorem entranceWordEnvelope_nonneg (b : Aux) (d : ℕ) (x : Space3) :
    0 ≤ entranceWordEnvelope b d x :=
  Finset.sum_nonneg fun _ _ => entranceHessianEnvelope_nonneg _ _

private theorem entranceHessianEnvelope_continuous {b : Aux}
    (hb : ∀ j, ContDiff ℝ 2 (auxiliarySlot b j)) :
    Continuous (entranceHessianEnvelope b) :=
  continuous_finsetSum _ fun i _ =>
    (partialD_continuous (partialD_smooth (m := 1) (hb i.1.1) i.1.2) i.2).norm

private theorem entranceWordEnvelope_continuous {b : Aux}
    (hb : ∀ j, ContDiff ℝ ∞ (auxiliarySlot b j)) (d : ℕ) :
    Continuous (entranceWordEnvelope b d) :=
  continuous_finsetSum _ fun w _ =>
    entranceHessianEnvelope_continuous fun j =>
      (entranceSpatialAuxWord_smooth hb (List.ofFn w) j).of_le (by simp)

private theorem entranceWordEnvelope_le_L4 {b : Aux}
    (hb : ∀ j, ContDiff ℝ ∞ (auxiliarySlot b j)) {z : Space3} {d : ℕ} {T : ℝ}
    (h : ∀ w : List Axis, w.length = d →
      auxiliaryLocalHessianL4 (entranceSpatialAuxWord w b) z ≤ T) :
    lpNorm (entranceWordEnvelope b d) 4 (volume.restrict (closedBall z (1 / 4))) ≤ 3^d * T := by
  have he : entranceWordEnvelope b d = ∑ w : Fin d → Axis,
      entranceHessianEnvelope (entranceSpatialAuxWord (List.ofFn w) b) := by
    funext x
    rw [Finset.sum_apply]
    rfl
  rw [he]
  refine (lpNorm_sum_le (fun w _ => memLp_restrict_closedBall
    (entranceHessianEnvelope_continuous fun j =>
      (entranceSpatialAuxWord_smooth hb (List.ofFn w) j).of_le (by simp)) z) (by norm_num)).trans ?_
  exact (Finset.sum_le_sum (g := fun _ => T) fun w _ => h (List.ofFn w) List.length_ofFn).trans_eq
    (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, Axis]; norm_num)

private theorem word_le_entranceWordEnvelope (b : Aux) {d : ℕ} (w : List Axis)
    (hw : w.length = d+2) (j : AuxiliarySlot) (x : Space3) :
    ‖spatialDifferentialWord (auxiliarySlot b j) w x‖ ≤ entranceWordEnvelope b d x := by
  cases w with
  | nil => simp at hw
  | cons k w =>
    cases w with
    | nil => simp at hw
    | cons l w =>
      have hd : w.length = d := by simp at hw; omega
      subst d
      have he : spatialDifferentialWord (auxiliarySlot b j) (k :: l :: w) x =
          partialD (partialD (auxiliarySlot (entranceSpatialAuxWord w b) j) l) k x := by
        rw [auxiliarySlot_entranceSpatialAuxWord]
        rfl
      rw [he]
      refine (Finset.single_le_sum (f := fun i : (AuxiliarySlot × Axis) × Axis =>
        ‖partialD (partialD (auxiliarySlot (entranceSpatialAuxWord w b) i.1.1) i.1.2) i.2 x‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ ((j,l),k))).trans ?_
      have hEq : w = List.ofFn w.get := (List.ofFn_get w).symm
      refine (congrArg (fun W => entranceHessianEnvelope (entranceSpatialAuxWord W b) x) hEq).le.trans ?_
      exact Finset.single_le_sum
        (f := fun v : Fin w.length → Axis => entranceHessianEnvelope (entranceSpatialAuxWord (List.ofFn v) b) x)
        (fun _ _ => entranceHessianEnvelope_nonneg _ _) (Finset.mem_univ w.get)

private theorem CarrierEntranceSlice.dilatedDensity_word_bounds
    {c : Constants} {Q : ℝ} {u : CarrierData} {a : ℝ → Aux}
    (E : CarrierEntranceSlice c Q u a) (t r : ℝ)
    (ha : ∀ j, ContDiff ℝ ∞ (auxiliarySlot (a t) j)) (w : List Axis) (x : Space3) :
    let b := dilatedAux (a t) r
    let Z₀ := fun y => densityValuePerturbation (baseDensityValues c (E.amplitude t) 0 (r • y))
    let D₀ := fun y => scaleRates r (baseDensityRates c (E.amplitude t) 0 (r • y))
    let Z := fun y => densityValuePerturbation (baseDensityValues c (E.amplitude t) (a t) (r • y))
    let D := fun y => scaleRates r (baseDensityRates c (E.amplitude t) (a t) (r • y))
    ContDiff ℝ ∞ Z₀ → (∀ i, ContDiff ℝ ∞ (fun y => (D₀ y).entry i)) →
    ContDiff ℝ ∞ Z ∧ (∀ i, ContDiff ℝ ∞ (fun y => (D y).entry i)) ∧
    (∀ {P A : ℝ}, 0 ≤ P → 0 ≤ A → ‖spatialDifferentialWord Z₀ w x‖ ≤ A →
      (∀ j, ‖spatialDifferentialWord (auxiliarySlot b j) w x‖ ≤ P) →
      ‖spatialDifferentialWord Z w x‖ ≤ A + ‖slotValueMap‖ * P) ∧
    ∀ i {P A : ℝ}, 0 ≤ P → 0 ≤ A → ‖spatialDifferentialWord (fun y => (D₀ y).entry i) w x‖ ≤ A →
      (∀ j k, ‖spatialDifferentialWord (auxiliarySlot b j) (w ++ [k]) x‖ ≤ P) →
      ‖spatialDifferentialWord (fun y => (D y).entry i) w x‖ ≤
        A + (∑ l : AuxiliarySlot × Axis, ‖rateGradientEntry l i‖) * P := by
  dsimp only
  intro hZ₀ hD₀
  have hZ := E.dilatedValue_word t r ha w x hZ₀
  have hD i := E.dilatedRate_word t r ha w i x (hD₀ i)
  refine ⟨hZ.1,fun i => (hD i).1,?_,?_⟩
  · intro P A hP _hA hF hb
    rw [hZ.2]
    exact (norm_add_le _ _).trans (add_le_add hF (slotValueMap_norm_le_of_bounds P hP _ hb))
  · intro i P A hP _hA hF hb
    rw [(hD i).2]
    refine (norm_add_le _ _).trans (add_le_add hF ((norm_sum_le _ _).trans ?_))
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro l _
    rw [auxiliarySlot_entranceSpatialAuxWord, ← entranceSpatialWord_partialD_comm w l.2]
    · rw [entranceSpatial_partialD_eq_append,norm_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (hb l.1 l.2) (norm_nonneg _)
    · rw [funext (auxiliarySlot_dilatedAux _ _ _)]
      exact (((ha l.1).of_le (by simp)).comp (contDiff_id.const_smul r))

private theorem entrance_dilatedWord_bound {a : Aux} (ha : ∀ j, ContDiff ℝ ∞ (auxiliarySlot a j))
    {r A : ℝ} (hr : 0 < r) (hA : 0 ≤ A) {x : Space3} (hx : 1 ≤ ‖x‖)
    (w : List Axis) (j : AuxiliarySlot)
    (h : ‖spatialDifferentialWord (auxiliarySlot a j) w (r • x)‖ ≤ A / ‖r • x‖ ^ (w.length+1)) :
    ‖spatialDifferentialWord (auxiliarySlot (dilatedAux a r) j) w x‖ ≤ A / r := by
  rw [funext (auxiliarySlot_dilatedAux a r j), entranceSpatialWord_dilate (ha j) r w]
  simp only [Pi.smul_apply,smul_eq_mul,norm_mul,Real.norm_of_nonneg (pow_nonneg hr.le _)]
  have he : r ≤ ‖r • x‖ := by
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    exact le_mul_of_one_le_right hr.le hx
  calc
    _ ≤ r^w.length * (A / ‖r • x‖ ^ (w.length+1)) := by gcongr
    _ ≤ r^w.length * (A / r ^ (w.length+1)) := by
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hA (pow_pos hr _) (pow_le_pow_left₀ hr.le he _)) (by positivity)
    _ = _ := by rw [pow_succ]; field_simp

/-- A pointwise decay order and one whole-ball Lebesgue L⁴ order imply
the next annular cutoff estimate on the original entrance. -/
theorem CarrierEntranceSlice.sharp_annular_words_succ
    {c : Constants} {S Q B : ℝ} {u : CarrierData} {a : ℝ → Aux}
    (E : CarrierEntranceSlice c Q u a) (hu : CarrierInput S Q B u) (t : ℝ)
    (ha : ∀ j, ContDiff ℝ ∞ (auxiliarySlot (a t) j)) (d : ℕ)
    {η T A R₀ C₀ : ℝ} (hη : 5 / 4 ≤ η) (hA : 0 ≤ A) (hC₀ : 0 ≤ C₀)
    (hPoint : ∀ x : Space3, T ≤ ‖x‖ → ∀ w : List Axis, w.length ≤ d+1 →
      ∀ j, ‖spatialDifferentialWord (auxiliarySlot (a t) j) w x‖ ≤ A / ‖x‖ ^ (w.length+1))
    (hLocal : ∀ (r : ℝ) (z : Space3), R₀ ≤ r → η ≤ ‖z‖ → ∀ w : List Axis, w.length = d →
      auxiliaryLocalHessianL4 (entranceSpatialAuxWord w (dilatedAux (a t) r)) z ≤ C₀ / r) :
    ∃ R C : ℝ, 1 ≤ R ∧ 0 ≤ C ∧ ∀ (r : ℝ) (z : Space3), R ≤ r → η ≤ ‖z‖ →
      ∀ w : List Axis, w.length = d+1 →
      let b := cutAux (entranceBallCutoff z 0) (entranceSpatialAuxWord w (dilatedAux (a t) r))
      auxiliaryValueL4 b + auxiliaryHessianL4 b ≤ C / r := by
  let n := d+1
  have hn : 0 < n := Nat.succ_pos _
  obtain ⟨δ₁,K₁,hδ₁,hK₁,hTame⟩ := exists_entranceNewtonWord_tame c n hn
  obtain ⟨δ₂,K₂,C₂,hδ₂,hK₂,hC₂,hEll⟩ := CarrierEntranceSlice.exists_dilatedNewtonWord_hessian_L4 c
  obtain ⟨F₀,hF₀,hFree⟩ := E.rapid_dilatedFree_words hu (η := 1) zero_lt_one 2 (n+1)
  let L := 1 + ‖slotValueMap‖ + ∑ i : RateIndex, ∑ l : AuxiliarySlot × Axis, ‖rateGradientEntry l i‖
  have hLsum : 0 ≤ ∑ i : RateIndex, ∑ l : AuxiliarySlot × Axis, ‖rateGradientEntry l i‖ :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => norm_nonneg _
  have hL₁ : 1 ≤ L := (le_add_of_nonneg_right (norm_nonneg slotValueMap)).trans
    (le_add_of_nonneg_right hLsum)
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  have hLv : ‖slotValueMap‖ ≤ L := (le_add_of_nonneg_left zero_le_one).trans
    (le_add_of_nonneg_right hLsum)
  have hLr (i : RateIndex) : (∑ l : AuxiliarySlot × Axis, ‖rateGradientEntry l i‖) ≤ L := by
    have hb := Finset.single_le_sum
      (f := fun i : RateIndex => ∑ l : AuxiliarySlot × Axis, ‖rateGradientEntry l i‖)
      (fun i _ => Finset.sum_nonneg fun l _ => norm_nonneg _) (Finset.mem_univ i)
    exact hb.trans (le_add_of_nonneg_left (add_nonneg zero_le_one (norm_nonneg slotValueMap)))
  let M := L * (A+F₀+1)
  have hM : 0 < M := by dsimp [M]; positivity
  have hA_M : F₀ + L * A ≤ M := by
    dsimp [M]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hL₁) hF₀,hL.le]
  have hM₀ : 1 ≤ M := by
    dsimp [M]
    nlinarith only [hL₁,hA,hF₀,mul_nonneg hL.le (add_nonneg hA hF₀)]
  have hFM : F₀ ≤ M := le_trans (le_add_of_nonneg_right (by positivity : 0 ≤ L*A)) hA_M
  have hAM : A ≤ M := (le_mul_of_one_le_left hA hL₁).trans
    ((le_add_of_nonneg_left hF₀).trans hA_M)
  let ε := min (δ₁/2) (min (δ₂/2) ((1 : ℝ) / (3^(n+1)+1)))
  have hε : 0 < ε := lt_min (half_pos hδ₁) (lt_min (half_pos hδ₂) (by positivity))
  let R := max 1 (max T (max R₀ (M/ε)))
  let V₀ : ℝ := (volume (closedBall (0 : Space3) (1 / 4)) ^ (1 / 4 : ℝ)).toReal
  have hV₀ : 0 ≤ V₀ := ENNReal.toReal_nonneg
  let J := K₁ + K₂ * (1 + (2 : ℝ)^(n+1) * K₁)
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  let Vcap := (Fintype.card AuxiliarySlot : ℝ) * M * V₀
  let Wcap := J * (M*V₀ + L*(3 : ℝ)^d*C₀)
  have hVc : 0 ≤ Vcap := by dsimp [Vcap]; positivity
  have hWc : 0 ≤ Wcap := by dsimp [Wcap]; positivity
  refine ⟨R,Vcap + C₂ * (Vcap+Wcap),le_max_left _ _,by positivity,?_⟩
  intro r z hr hz w hw
  have hr₁ : 1 ≤ r := (le_max_left _ _).trans hr
  have hrp : 0 < r := zero_lt_one.trans_le hr₁
  have hrT : T ≤ r := (le_max_left T _).trans ((le_max_right _ _).trans hr)
  have hrR₀ : R₀ ≤ r := (le_max_left R₀ _).trans ((le_max_right T _).trans ((le_max_right _ _).trans hr))
  have hrε : M/ε ≤ r := (le_max_right R₀ _).trans ((le_max_right T _).trans ((le_max_right _ _).trans hr))
  let G := M/r
  have hG : 0 < G := div_pos hM hrp
  have hGε : G ≤ ε := (div_le_iff₀ hrp).mpr (by
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp hrε)
  have hGδ₁ : G < δ₁ := (hGε.trans (min_le_left _ _)).trans_lt (half_lt_self hδ₁)
  have hGδ₂ : G ≤ δ₂ := hGε.trans ((min_le_right _ _).trans
    ((min_le_left _ _).trans (half_le_self hδ₂.le)))
  have hGsmall : (3 : ℝ)^(n+1) * G ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : 0 < (3 : ℝ)^(n+1)+1)).mp
      (hGε.trans ((min_le_right _ _).trans (min_le_right _ _)))
    nlinarith only [h,hG.le]
  have hGone : G ≤ 1 := (le_mul_of_one_le_left hG.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3))).trans hGsmall
  let U := closedBall z (1 / 4)
  have hShell (x : Space3) (hx : x ∈ U) : 1 ≤ ‖x‖ := by
    have hD : ‖z-x‖ ≤ 1/4 := by simpa only [dist_comm x z,dist_eq_norm] using mem_closedBall.mp hx
    have hTri := norm_add_le (z-x) x
    rw [sub_add_cancel] at hTri
    linarith only [hη,hz,hD,hTri]
  let b := dilatedAux (a t) r
  let aW := entranceSpatialAuxWord w b
  let Z₀ := fun y => densityValuePerturbation (baseDensityValues c (E.amplitude t) 0 (r • y))
  let D₀ := fun y => scaleRates r (baseDensityRates c (E.amplitude t) 0 (r • y))
  let Z := fun y => densityValuePerturbation (baseDensityValues c (E.amplitude t) (a t) (r • y))
  let D := fun y => scaleRates r (baseDensityRates c (E.amplitude t) (a t) (r • y))
  have hb (j : AuxiliarySlot) : ContDiff ℝ ∞ (auxiliarySlot b j) := by
    rw [funext (auxiliarySlot_dilatedAux _ _ _)]
    exact (ha j).comp (contDiff_id.const_smul r)
  have haW (j : AuxiliarySlot) : Continuous (auxiliarySlot aW j) :=
    (entranceSpatialAuxWord_smooth hb w j).continuous
  obtain ⟨hZ₀,hD₀,_⟩ := hFree t r z hrp ((by norm_num : (1 : ℝ) ≤ 5/4).trans (hη.trans hz))
  obtain ⟨hZS,hDS,_,_⟩ := E.dilatedDensity_word_bounds t r ha [] z hZ₀ hD₀
  let H (x : Space3) := G + L * entranceWordEnvelope b d x
  have hH (x : Space3) : G ≤ H x := le_add_of_nonneg_right
    (mul_nonneg hL.le (entranceWordEnvelope_nonneg b d x))
  have hHc : Continuous H := continuous_const.add (continuous_const.mul (entranceWordEnvelope_continuous hb d))
  have hHN (x : Space3) : 0 ≤ H x := hG.le.trans (hH x)
  let W (x : Space3) := J * G * H x
  have hW (x : Space3) : 0 ≤ W x := mul_nonneg (mul_nonneg hJ hG.le) (hHN x)
  have hWc' : Continuous W := continuous_const.mul hHc
  have hF (x : Space3) (hx : x ∈ U) (l : List Axis) (hl : l.length ≤ n+1) :
      ‖spatialDifferentialWord Z₀ l x‖ ≤ F₀/r^2 ∧
        ∀ i, ‖spatialDifferentialWord (fun y => (D₀ y).entry i) l x‖ ≤ F₀/r^2 := by
    obtain ⟨_,_,h⟩ := hFree t r x hrp (hShell x hx)
    obtain ⟨hv,hd⟩ := h l hl
    constructor
    · exact (le_div_iff₀ (sq_pos_of_pos hrp)).mpr (by simpa only [mul_comm] using hv)
    · intro i
      exact (le_div_iff₀ (sq_pos_of_pos hrp)).mpr (by simpa only [mul_comm] using hd i)
  have hFree₁ : F₀/r^2 ≤ F₀/r := div_le_div_of_nonneg_left hF₀ hrp (by
    nlinarith only [mul_nonneg hrp.le (sub_nonneg.mpr hr₁)])
  have hFreeGH (x : Space3) : F₀/r^2 ≤ G * H x := by
    calc
      _ ≤ M^2/r^2 := div_le_div_of_nonneg_right
        (hFM.trans (by nlinarith only [mul_nonneg hM.le (sub_nonneg.mpr hM₀)])) (by positivity)
      _ = G*G := by dsimp [G]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hH x) hG.le
  have hbPoint (x : Space3) (hx : x ∈ U) (l : List Axis) (hl : l.length ≤ n) (j : AuxiliarySlot) :
      ‖spatialDifferentialWord (auxiliarySlot b j) l x‖ ≤ A/r := by
    apply entrance_dilatedWord_bound ha hrp hA (hShell x hx)
    apply hPoint _ _ l hl j
    rw [norm_smul,Real.norm_of_nonneg hrp.le]
    exact hrT.trans (le_mul_of_one_le_right hrp.le (hShell x hx))
  have hLlow {m : ℝ} (hm : m ≤ L) : F₀/r^2 + m*(A/r) ≤ G := by
    refine (add_le_add hFree₁ (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ A/r))).trans ?_
    rw [← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right hA_M hrp.le
  have hLtop {m : ℝ} (hm : m ≤ L) (x : Space3) :
      F₀/r^2 + m*entranceWordEnvelope b d x ≤ H x := by
    exact add_le_add (hFree₁.trans (div_le_div_of_nonneg_right hFM hrp.le))
      (mul_le_mul_of_nonneg_right hm (entranceWordEnvelope_nonneg b d x))
  have hT (x : Space3) (hx : x ∈ U) :
      (∀ j, ‖spatialDifferentialWord
        (fun y => valueSource c (perturbValues (Z y)) (D y) (D y) j) w x‖ ≤ K₁*G*H x) ∧
      ∀ j k i p, p ∈ productLists (w ++ [k]) → p.1 ≠ [] →
        ‖spatialDifferentialWord (entranceNewtonFluxCoeff c j k i ∘ Z) p.1 x *
          spatialDifferentialWord (fun y => (D y).entry i) p.2 x‖ ≤ K₁*G*H x := by
    have hzLow (l : List Axis) (hl : l.length ≤ n) : ‖spatialDifferentialWord Z l x‖ ≤ G :=
      ((E.dilatedDensity_word_bounds t r ha l x hZ₀ hD₀).2.2.1 (div_nonneg hA hrp.le)
        (by positivity) (hF x hx l (hl.trans (Nat.le_succ _))).1 (hbPoint x hx l hl)).trans (hLlow hLv)
    have hdLow (i : RateIndex) (l : List Axis) (hl : l.length < n) :
        ‖spatialDifferentialWord (fun y => (D y).entry i) l x‖ ≤ G :=
      ((E.dilatedDensity_word_bounds t r ha l x hZ₀ hD₀).2.2.2 i (div_nonneg hA hrp.le)
        (by positivity) ((hF x hx l (by omega)).2 i)
        (fun j k => hbPoint x hx (l ++ [k]) (by simp; omega) j)).trans (hLlow (hLr i))
    apply hTame Z D x hZS hDS w hw hG (hH x) hGsmall
      ((hzLow [] (by simp)).trans_lt hGδ₁) hzLow
    · intro l hl
      exact ((E.dilatedDensity_word_bounds t r ha l x hZ₀ hD₀).2.2.1
        (entranceWordEnvelope_nonneg b d x) (by positivity) (hF x hx l hl.le).1
        (fun j => word_le_entranceWordEnvelope b l (by simpa [n] using hl) j x)).trans (hLtop hLv x)
    · exact hdLow
    · intro i l hl
      rcases lt_or_eq_of_le hl with hlt | heq
      · exact (hdLow i l hlt).trans (hH x)
      · exact ((E.dilatedDensity_word_bounds t r ha l x hZ₀ hD₀).2.2.2 i
          (entranceWordEnvelope_nonneg b d x) (by positivity) ((hF x hx l (by omega)).2 i)
          (fun j k => word_le_entranceWordEnvelope b (l ++ [k]) (by simp [heq,n]) j x)).trans
            (hLtop (hLr i) x)
  have hZbound (x : Space3) (hx : x ∈ U) : ‖Z x‖ ≤ G := by
    have h := (E.dilatedDensity_word_bounds t r ha [] x hZ₀ hD₀).2.2.1
      (div_nonneg hA hrp.le) (by positivity) (hF x hx [] (by simp)).1
      (hbPoint x hx [] (by simp))
    exact h.trans (hLlow hLv)
  have haWPoint (j : AuxiliarySlot) (x : Space3) (hx : x ∈ U) :
      ‖auxiliarySlot aW j x‖ ≤ G := by
    rw [show aW = entranceSpatialAuxWord w b from rfl,auxiliarySlot_entranceSpatialAuxWord]
    exact (hbPoint x hx w hw.le j).trans (div_le_div_of_nonneg_right hAM hrp.le)
  have hValCost : auxiliaryBallValueL4 aW z ≤ Vcap/r := by
    unfold auxiliaryBallValueL4
    exact (Finset.sum_le_sum (g := fun _ => G*V₀) fun j _ =>
      ball_L4_bound (haW j) z hG.le (haWPoint j)).trans_eq (by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, G, Vcap]
        ring)
  have hHcost : lpNorm H 4 (volume.restrict U) ≤ (M*V₀ + L*(3 : ℝ)^d*C₀)/r := by
    have hGc := ball_L4_bound (f := fun _ => G) continuous_const z hG.le
      (fun _ _ => by simp [Real.norm_of_nonneg hG.le])
    have hLc := entranceWordEnvelope_le_L4 hb (fun l hl => hLocal r z hrR₀ hz l hl)
    have hAdd := lpNorm_add_le (memLp_restrict_closedBall (f := fun _ => G) continuous_const z)
      (by norm_num : (1 : ℝ≥0∞) ≤ 4) (g := fun x => L * entranceWordEnvelope b d x)
    change lpNorm H 4 (volume.restrict U) ≤ _ at hAdd
    have hScale :
        lpNorm (fun x => L * entranceWordEnvelope b d x) 4 (volume.restrict U) =
          L * lpNorm (entranceWordEnvelope b d) 4 (volume.restrict U) := by
      simpa only [Pi.smul_def,smul_eq_mul,coe_nnnorm,Real.norm_of_nonneg hL.le] using
        lpNorm_const_smul L (entranceWordEnvelope b d) (volume.restrict U) (p := 4)
    rw [hScale] at hAdd
    exact (hAdd.trans (add_le_add hGc (mul_le_mul_of_nonneg_left hLc hL.le))).trans_eq
      (by dsimp [G]; ring)
  have hWcost : lpNorm W 4 (volume.restrict U) ≤ Wcap/r := by
    have hscale : lpNorm W 4 (volume.restrict U) = (J*G) * lpNorm H 4 (volume.restrict U) := by
      simpa only [W,Pi.smul_def,smul_eq_mul,coe_nnnorm,Real.norm_of_nonneg (mul_nonneg hJ hG.le)] using
        lpNorm_const_smul (J*G) H (volume.restrict U) (p := 4)
    rw [hscale]
    exact (mul_le_mul (mul_le_of_le_one_right hJ hGone) hHcost ENNReal.toReal_nonneg hJ).trans_eq
      (by dsimp [Wcap]; ring)
  have hHess := hEll E hu t r ha w z hZS hD₀ (F := fun _ => F₀/r^2)
    (P := fun x => K₁*G*H x) (W := W) hW (memLp_restrict_closedBall hWc' z)
    (fun x hx => (hZbound x hx).trans hGδ₂)
    (fun j x hx => (haWPoint j x hx).trans hGδ₂)
    (fun x _ => ⟨div_nonneg hF₀ (sq_nonneg r), mul_nonneg (mul_nonneg hK₁ hG.le) (hHN x)⟩)
    (fun x hx k i => (hF x hx (w ++ [k]) (by simp [hw,n])).2 i)
    (fun j x hx => (hT x hx).2 j)
    (fun j x hx => (add_le_add ((hT x hx).1 j) (mul_le_mul_of_nonneg_left
      (add_le_add (hFreeGH x) (le_refl _)) hK₂)).trans_eq (by dsimp [W,J]; rw [hw]; ring))
  exact (add_le_add ((cutoff_value_L4_le_ball aW haW z 0).trans hValCost)
    (hHess.trans (mul_le_mul_of_nonneg_left (add_le_add hValCost hWcost) hC₂.le))).trans_eq (by ring)

end QG.Scalar.Geometry.AuxiliaryPrice
