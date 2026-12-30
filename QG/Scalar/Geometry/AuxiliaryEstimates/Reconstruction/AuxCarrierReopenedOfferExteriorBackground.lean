import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedOfferSecondDecay
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedOfferFlightRegularity
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferEndJet
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceTameWords

/-! Scaled exterior background bounds supplied by the old flight and the rapid restart. -/

noncomputable section
open Filter Metric Set QG.ScalarModel QG.Canonical QG.Geometry QG.Geometry.Hamiltonian
open QG.Scalar.Geometry.Dirichlet
open scoped ContDiff Topology ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private endConfig endShift endLapse reducedMetric_endConfig
  from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierEndCharge
open private analyticAt_endLapse analyticAt_endShift
  from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierEndMomentumCoefficients
open private norm_le_endBracket flight_lapseJet flight_shiftJet ExteriorJet2
  from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferEndJet
open private word_norm_le_fderiv analytic_family_fderiv_bounds analytic_comp_word_tame
  from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceTameWords
open private spatialDifferentialWord_append from QG.Scalar.Geometry.MassVariation.MassRaySpatialJetSmoothing
open private spatialDifferentialWord_zero spatialDifferentialWord_const_smul
  from QG.Scalar.Geometry.MassVariation.MassRayDensitySpatialJets
open private partialD_spatialDilate
  from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceAnnular

set_option maxHeartbeats 1600000
set_option maxRecDepth 2500

private def ScaledExterior {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m n : ℕ) (f : Space3 → E) : Prop :=
  ContDiff ℝ n f ∧
    ∃ R B : ℝ, 1 ≤ R ∧ 0 ≤ B ∧ ∀ (r : ℝ) (x : Space3), R ≤ r → (1/2 : ℝ) ≤ ‖x‖ →
      ∀ w : List Axis, w.length ≤ n →
        ‖spatialDifferentialWord (fun y => r ^ m • f (r • y)) w x‖ ≤ B / r

private theorem ScaledExterior.of_weighted {m n : ℕ} {f : Function3}
    (hf : ContDiff ℝ n f)
    (h : ∀ k : ℕ, ∃ C : ℝ, ∀ x, ‖x‖ ^ (m+k+1) * ‖iteratedFDeriv ℝ k f x‖ ≤ C) :
    ScaledExterior m n f := by
  classical
  choose C hC using h
  let B := ∑ k : Fin (n+1), max 0 (C k)
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hCB (k : Fin (n+1)) : C k ≤ B :=
    (le_max_right 0 (C k)).trans (Finset.single_le_sum (f := fun i : Fin (n+1) => max 0 (C i))
      (fun _ _ => le_max_left _ _) (Finset.mem_univ k))
  refine ⟨hf, 1, (2 : ℝ) ^ (m+n+1) * B, le_rfl, by positivity, ?_⟩
  intro r x hr hx w hw
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hHalf : r / 2 ≤ ‖r • x‖ := by
    rw [norm_smul, Real.norm_of_nonneg hr₀.le]
    nlinarith only [mul_le_mul_of_nonneg_left hx hr₀.le]
  have hPos : 0 < ‖r • x‖ := (by positivity : 0 < r/2).trans_le hHalf
  have hfw : ContDiff ℝ w.length f := hf.of_le (by exact_mod_cast hw)
  have hg : ContDiff ℝ w.length (fun y => f (r • y)) := hfw.comp (contDiff_id.const_smul r)
  have hword := word_norm_le_fderiv isOpen_univ w (hg.const_smul (r ^ m)).contDiffOn
    (mem_univ x)
  have hprice : ‖iteratedFDeriv ℝ w.length f (r • x)‖ ≤ B / ‖r • x‖ ^ (m+w.length+1) := by
    rw [le_div_iff₀ (pow_pos hPos _), mul_comm]
    exact (hC _ _).trans (hCB ⟨_, Nat.lt_succ_of_le hw⟩)
  refine hword.trans ?_
  rw [iteratedFDeriv_const_smul_apply' hg.contDiffAt,
    iteratedFDeriv_comp_const_smul r hfw, smul_smul, ← pow_add, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ r ^ (m+w.length) * (B / (r/2) ^ (m+w.length+1)) := by
      refine mul_le_mul_of_nonneg_left (hprice.trans ?_) (by positivity)
      exact div_le_div_of_nonneg_left hB (by positivity)
        (pow_le_pow_left₀ (by positivity) hHalf _)
    _ = (2 : ℝ) ^ (m+w.length+1) * B / r := by
      rw [div_pow, div_div_eq_mul_div, pow_succ r]
      field_simp
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hr₀.le
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)) hB

private theorem LabDecays.scaled {m n : ℕ} {f : Function3}
    (hf : ContDiff ℝ n f) (h : Lab.decays (m+1) f) : ScaledExterior m n f := by
  apply ScaledExterior.of_weighted hf
  intro k
  obtain ⟨C,hC⟩ := h k
  refine ⟨C,fun x => ?_⟩
  rw [show m+k+1 = k+(m+1) by omega]
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_endBracket x) _) (norm_nonneg _)).trans (hC x)

private theorem rapid_scaled {f : Periodic} (h : Rapid f) (hf : SmoothPeriodic f) (m n : ℕ) :
    ScaledExterior m n (f 0) := by
  obtain ⟨u,hu⟩ := h.trace hf 0 0
  have he : alongCarrier 0 0 f = f 0 := by funext x; simp [alongCarrier]
  have hreg : ContDiff ℝ n (f 0) := by
    rw [← he, ← hu]
    exact u.smooth'.of_le (by simp)
  apply ScaledExterior.of_weighted hreg
  intro k
  obtain ⟨C,hC⟩ := h.bounds hf 0 (m+k+1) k
  exact ⟨C,fun x => by simpa only [he] using hC 0 x⟩

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem word_differentiable {f : Space3 → E} {n : ℕ} (hf : ContDiff ℝ n f)
    {w : List Axis} (hw : w.length < n) :
    Differentiable ℝ (spatialDifferentialWord f w) := by
  apply (spatialDifferentialWord_contDiff w 1 (hf.of_le ?_)).differentiable one_ne_zero
  exact_mod_cast (show 1 + w.length ≤ n by omega)

private theorem word_add {f g : Space3 → E} {n : ℕ} (hf : ContDiff ℝ n f)
    (hg : ContDiff ℝ n g) (w : List Axis) (hw : w.length ≤ n) :
    spatialDifferentialWord (f + g) w = spatialDifferentialWord f w + spatialDifferentialWord g w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have ht : w.length < n := by simp only [List.length_cons] at hw; omega
    simp only [spatialDifferentialWord_cons, ih ht.le]
    funext x
    simp only [spatialDirection, fderiv_add (word_differentiable hf ht x)
      (word_differentiable hg ht x), add_apply, Pi.add_apply]

private theorem word_prod {f : Space3 → E} {g : Space3 → F} {n : ℕ}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) (w : List Axis) (hw : w.length ≤ n) :
    spatialDifferentialWord (fun x => (f x,g x)) w =
      fun x => (spatialDifferentialWord f w x, spatialDifferentialWord g w x) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have ht : w.length < n := by simp only [List.length_cons] at hw; omega
    simp only [spatialDifferentialWord_cons, ih ht.le]
    funext x
    simp only [spatialDirection, DifferentiableAt.fderiv_prodMk
      (word_differentiable hf ht x) (word_differentiable hg ht x),
      ContinuousLinearMap.prod_apply]

private theorem word_pi {ι : Type} [Fintype ι] {f : ι → Space3 → E} {n : ℕ}
    (hf : ∀ i, ContDiff ℝ n (f i)) (w : List Axis) (hw : w.length ≤ n) :
    spatialDifferentialWord (fun x i => f i x) w = fun x i => spatialDifferentialWord (f i) w x := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have ht : w.length < n := by simp only [List.length_cons] at hw; omega
    simp only [spatialDifferentialWord_cons, ih ht.le]
    funext x j
    simp only [spatialDirection, fderiv_pi (fun j => word_differentiable (hf j) ht x),
      ContinuousLinearMap.pi_apply]

private theorem scaled_regular {n : ℕ} {f : Space3 → E} (hf : ContDiff ℝ n f)
    (a r : ℝ) : ContDiff ℝ n (fun y => a • f (r • y)) :=
  (hf.comp (contDiff_id.const_smul r)).const_smul a

private theorem ScaledExterior.add {m n : ℕ} {f g : Space3 → E}
    (hf : ScaledExterior m n f) (hg : ScaledExterior m n g) :
    ScaledExterior m n (f + g) := by
  obtain ⟨hf, R,B,hR,hB,hf'⟩ := hf
  obtain ⟨hg, T,C,_,hC,hg'⟩ := hg
  refine ⟨hf.add hg, max R T,B+C,hR.trans (le_max_left _ _),add_nonneg hB hC,?_⟩
  intro r x hr hx w hw
  have he : (fun y => r ^ m • (f + g) (r • y)) =
      (fun y => r ^ m • f (r • y)) + (fun y => r ^ m • g (r • y)) := by
    funext y
    exact smul_add _ _ _
  rw [he, word_add (scaled_regular hf _ _) (scaled_regular hg _ _) w hw]
  exact (norm_add_le _ _).trans ((add_le_add (hf' r x ((le_max_left _ _).trans hr) hx w hw)
    (hg' r x ((le_max_right _ _).trans hr) hx w hw)).trans_eq (add_div ..).symm)

private theorem ScaledExterior.prod {m n : ℕ} {f : Space3 → E} {g : Space3 → F}
    (hf : ScaledExterior m n f) (hg : ScaledExterior m n g) :
    ScaledExterior m n (fun x => (f x,g x)) := by
  obtain ⟨hf,R,B,hR,hB,hf'⟩ := hf
  obtain ⟨hg,T,C,_,_,hg'⟩ := hg
  refine ⟨hf.prodMk hg, max R T,max B C,hR.trans (le_max_left _ _),hB.trans (le_max_left _ _),?_⟩
  intro r x hr hx w hw
  have hr₀ : 0 ≤ r := (zero_le_one.trans hR).trans ((le_max_left _ _).trans hr)
  change ‖spatialDifferentialWord (fun y => (r ^ m • f (r • y), r ^ m • g (r • y))) w x‖ ≤ _
  rw [word_prod (scaled_regular hf _ _) (scaled_regular hg _ _) w hw, Prod.norm_def]
  exact max_le
    ((hf' r x ((le_max_left _ _).trans hr) hx w hw).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) hr₀))
    ((hg' r x ((le_max_right _ _).trans hr) hx w hw).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) hr₀))

private theorem ScaledExterior.finite {ι : Type} [Fintype ι] {m n : ℕ} {f : ι → Space3 → E}
    (hf : ∀ i, ScaledExterior m n (f i)) :
    ∃ R B : ℝ, 1 ≤ R ∧ 0 ≤ B ∧ ∀ i (r : ℝ) (x : Space3), R ≤ r → (1/2 : ℝ) ≤ ‖x‖ →
      ∀ w : List Axis, w.length ≤ n →
        ‖spatialDifferentialWord (fun y => r ^ m • f i (r • y)) w x‖ ≤ B / r := by
  classical
  choose hreg R B hR hB h using hf
  let T := 1 + ∑ i, R i
  let C := ∑ i, B i
  have hT : 1 ≤ T := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => zero_le_one.trans (hR i))
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => hB i
  refine ⟨T,C,hT,hC,fun i r x hr hx w hw => ?_⟩
  have hr₀ : 0 ≤ r := (zero_le_one.trans hT).trans hr
  have hi : R i ≤ T :=
    (Finset.single_le_sum (fun i _ => zero_le_one.trans (hR i)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  exact (h i r x (hi.trans hr) hx w hw).trans
    (div_le_div_of_nonneg_right (Finset.single_le_sum (fun i _ => hB i) (Finset.mem_univ i)) hr₀)

private theorem ScaledExterior.pi {ι : Type} [Fintype ι] {m n : ℕ} {f : ι → Space3 → E}
    (hf : ∀ i, ScaledExterior m n (f i)) : ScaledExterior m n (fun x i => f i x) := by
  obtain ⟨R,B,hR,hB,h⟩ := ScaledExterior.finite hf
  refine ⟨contDiff_pi.mpr (fun i => (hf i).1),R,B,hR,hB,?_⟩
  intro r x hr hx w hw
  change ‖spatialDifferentialWord (fun y i => r ^ m • f i (r • y)) w x‖ ≤ _
  rw [word_pi (fun i => scaled_regular (hf i).1 _ _) w hw]
  have hr₀ := zero_le_one.trans (hR.trans hr)
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => h i r x hr hx w hw

private theorem ScaledExterior.smul {m n : ℕ} {f : Space3 → E}
    (hf : ScaledExterior m n f) (a : ℝ) : ScaledExterior m n (a • f) := by
  obtain ⟨hf,R,B,hR,hB,h⟩ := hf
  refine ⟨hf.const_smul a, R, ‖a‖*B,hR,by positivity,?_⟩
  intro r x hr hx w hw
  rw [show (fun y => r ^ m • (a • f) (r • y)) = a • (fun y => r ^ m • f (r • y)) by
    funext y; exact smul_comm _ _ _, spatialDifferentialWord_const_smul]
  simp only [Pi.smul_apply, norm_smul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (h r x hr hx w hw) (norm_nonneg _)

private theorem scaled_zero (m n : ℕ) : ScaledExterior m n (0 : Space3 → E) := by
  refine ⟨contDiff_const,1,0,le_rfl,le_rfl,?_⟩
  intro r x hr hx w hw
  simp only [Pi.zero_apply, smul_zero, zero_div]
  change ‖spatialDifferentialWord (0 : Space3 → E) w x‖ ≤ 0
  rw [spatialDifferentialWord_zero, Pi.zero_apply, norm_zero]

private theorem ScaledExterior.direction {n : ℕ} {f : Function3}
    (hf : ScaledExterior 0 (n+1) f) (i : Axis) : ScaledExterior 1 n (partialD f i) := by
  obtain ⟨hf,R,B,hR,hB,h⟩ := hf
  refine ⟨?_, R,B,hR,hB,?_⟩
  · change ContDiff ℝ n (spatialDifferentialWord f [i])
    exact spatialDifferentialWord_contDiff [i] n (by simpa using hf)
  · intro r x hr hx w hw
    have hf₁ : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast (Nat.succ_pos n))
    simp only [pow_one]
    change ‖spatialDifferentialWord (r • (fun y => partialD f i (r • y))) w x‖ ≤ _
    rw [← partialD_spatialDilate hf₁ i]
    change ‖spatialDifferentialWord (spatialDifferentialWord (fun y => f (r • y)) [i]) w x‖ ≤ _
    rw [← spatialDifferentialWord_append]
    simpa only [pow_zero, one_smul] using h r x hr hx (w ++ [i]) (by simpa using hw)

private theorem ScaledExterior.analytic_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f : Space3 → E} {g : E → ℝ} (hf : ScaledExterior 0 n f)
    (hSmooth : ContDiff ℝ ∞ f) (hg : AnalyticAt ℝ g 0)
    (hReg : ContDiff ℝ n (g ∘ f)) (hValue : ExteriorJet2 1 (g ∘ f)) :
    ScaledExterior 0 n (g ∘ f) := by
  obtain ⟨_,R,B,hR,hB,h⟩ := hf
  obtain ⟨T,C,hT,hC,hval⟩ := hValue
  obtain ⟨δ,K,hδ,hK,hAnalytic,hBound⟩ := analytic_family_fderiv_bounds
    (fun _ : Unit => g) (fun _ => hg) n
  let P := max 1 B
  have hP : 0 < P := zero_lt_one.trans_le (le_max_left _ _)
  let A := max (2 * C) (n.factorial * K * ((3 : ℝ) ^ n * P))
  let U := max (max R (2*T)) (max ((3 : ℝ)^n * P) (P/δ + 1))
  refine ⟨hReg,U,A,hR.trans ((le_max_left _ _).trans (le_max_left _ _)),
    (by dsimp [A]; exact (by positivity : 0 ≤ 2*C).trans (le_max_left _ _)),?_⟩
  intro r x hr hx w hw
  have hr₀ : 0 < r := zero_lt_one.trans_le (hR.trans
    ((le_max_left _ _).trans ((le_max_left _ _).trans hr)))
  have hSmall : P/r < δ := by
    rw [div_lt_iff₀ hr₀]
    have ht : P/δ + 1 ≤ r := (le_max_right _ _).trans ((le_max_right _ _).trans hr)
    have ht' := (div_le_iff₀ hδ).mp (show P/δ ≤ r - 1 by linarith)
    nlinarith
  let z : Space3 → E := fun y => f (r • y)
  have hz (l : List Axis) (hl : l.length ≤ n) : ‖spatialDifferentialWord z l x‖ ≤ P/r := by
    have hz' := h r x ((le_max_left _ _).trans ((le_max_left _ _).trans hr)) hx l hl
    simp only [pow_zero, one_smul] at hz'
    exact hz'.trans (div_le_div_of_nonneg_right (le_max_right 1 B) hr₀.le)
  simp only [pow_zero, one_smul]
  change ‖spatialDifferentialWord (g ∘ z) w x‖ ≤ A / r
  by_cases he : w = []
  · subst w
    have hHalf : r / 2 ≤ ‖r • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg hr₀.le]
      nlinarith only [mul_le_mul_of_nonneg_left hx hr₀.le]
    have hTx : T ≤ ‖r • x‖ := by
      have ht : 2 * T ≤ r := (le_max_right _ _).trans ((le_max_left _ _).trans hr)
      exact (show T ≤ r / 2 by linarith).trans hHalf
    rw [spatialDifferentialWord_nil]
    calc
      _ ≤ C / ‖r • x‖ := by
        change ‖(g ∘ f) (r • x)‖ ≤ _
        simpa only [pow_one] using (hval _ hTx).2.1
      _ ≤ C / (r / 2) := div_le_div_of_nonneg_left hC (by positivity) hHalf
      _ = (2 * C) / r := by ring
      _ ≤ A / r := div_le_div_of_nonneg_right (le_max_left _ _) hr₀.le
  · have hAt : z x ∈ ball (0 : E) δ :=
      mem_ball_zero_iff.mpr ((hz [] (Nat.zero_le _)).trans_lt hSmall)
    have hG : 0 < P/r := div_pos hP hr₀
    have hPow : (3 : ℝ)^w.length ≤ 3^n := pow_le_pow_right₀ (by norm_num) hw
    have hPrice : (3 : ℝ)^n * P ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
    have hSize : (3 : ℝ)^w.length * (P/r) ≤ 1 := by
      rw [← mul_div_assoc, div_le_iff₀ hr₀, one_mul]
      exact (mul_le_mul_of_nonneg_right hPow hP.le).trans hPrice
    have hFac : (w.length.factorial : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hw
    refine (analytic_comp_word_tame (hSmooth.comp (contDiff_id.const_smul r)) hAt
      (hAnalytic ()) w he hG le_rfl hSize (fun k hk => hBound _ hAt () _ (hk.trans hw))
      (fun l hl => hz l (hl.le.trans hw)) (fun l hl => hz l (hl.trans_le hw))).trans ?_
    calc
      _ ≤ n.factorial * K * ((3 : ℝ)^n * (P/r)) := by gcongr
      _ = n.factorial * K * ((3 : ℝ)^n * P) / r := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) hr₀.le

private theorem flight_metricScaled {c : Constants} {Z : Development} {I : Set ℝ}
    {q : ScalarModel.Four} {t : ℝ} (h : Lab.Flight c Z I q) (ht : t ∈ I) (i j : Index) (n : ℕ) :
    ScaledExterior 0 n (fun x => Z.1 (t,x) i j - flat4 i j) := by
  apply LabDecays.scaled _ (h.endMetric t ht i j)
  exact contDiff_iff_contDiffAt.mpr fun x =>
    (((h.metric (t,x) ht i j n).comp x
      (contDiffAt_const.prodMk contDiffAt_id)).sub contDiffAt_const)

private theorem flight_scalarScaled {c : Constants} {Z : Development} {I : Set ℝ}
    {q : ScalarModel.Four} {t : ℝ} (h : Lab.Flight c Z I q) (ht : t ∈ I) (n : ℕ) :
    ScaledExterior 0 n (fun x => Z.2 (t,x)) := by
  apply LabDecays.scaled _ (h.matter t ht).1
  exact contDiff_iff_contDiffAt.mpr fun x =>
    (h.scalar (t,x) ht n).comp x (contDiffAt_const.prodMk contDiffAt_id)

private theorem flight_configScaled {c : Constants} {Z : Development} {I : Set ℝ}
    {q : ScalarModel.Four} {t : ℝ} (h : Lab.Flight c Z I q) (ht : t ∈ I) (n : ℕ) :
    ScaledExterior 0 n (fun x => endConfig Z (t,x)) := by
  apply ScaledExterior.pi
  intro j
  rcases j with ⟨i,j⟩ | ⟨⟩
  · exact flight_metricScaled h ht i j n
  · exact flight_scalarScaled h ht n

private theorem flight_configSmooth {c : Constants} {Z : Development} {I : Set ℝ}
    {q : ScalarModel.Four} {t : ℝ} (h : Lab.Flight c Z I q) (ht : t ∈ I) :
    ContDiff ℝ ∞ (fun x => endConfig Z (t,x)) :=
  contDiff_infty.mpr fun n => (flight_configScaled h ht n).1

private theorem flight_lapseScaled {c : Constants} {Z : Development} {I : Set ℝ}
    {q : ScalarModel.Four} {t : ℝ} (h : Lab.Flight c Z I q) (ht : t ∈ I) {n : ℕ}
    (hReg : ContDiff ℝ n (fun x => (offerDensityValues Z (t,x)).lapseCorrection)) :
    ScaledExterior 0 n (fun x => (offerDensityValues Z (t,x)).lapseCorrection) := by
  have he : (fun x => (offerDensityValues Z (t,x)).lapseCorrection) =
      (fun z => endLapse z - 1) ∘ (fun x => endConfig Z (t,x)) := by
    funext x
    simp only [offerDensityValues, Function.comp_apply, endLapse, reducedMetric_endConfig]
  have hVal := flight_lapseJet h ht
  rw [he] at hReg hVal ⊢
  exact (flight_configScaled h ht n).analytic_comp (flight_configSmooth h ht)
    (analyticAt_endLapse.fun_sub analyticAt_const) hReg hVal

private theorem flight_shiftScaled {c : Constants} {Z : Development} {I : Set ℝ}
    {q : ScalarModel.Four} {t : ℝ} (h : Lab.Flight c Z I q) (ht : t ∈ I) (i : Axis) {n : ℕ}
    (hReg : ContDiff ℝ n (fun x => (offerDensityValues Z (t,x)).shift i)) :
    ScaledExterior 0 n (fun x => (offerDensityValues Z (t,x)).shift i) := by
  have he : (fun x => (offerDensityValues Z (t,x)).shift i) =
      endShift i ∘ (fun x => endConfig Z (t,x)) := by
    funext x
    simp only [offerDensityValues, Function.comp_apply, endShift, reducedMetric_endConfig]
  have hVal := flight_shiftJet h ht i
  rw [he] at hReg hVal ⊢
  exact (flight_configScaled h ht n).analytic_comp (flight_configSmooth h ht)
    (analyticAt_endShift i) hReg hVal

private theorem flight_offerValueScaled {c : Constants} {Z : Development} {I : Set ℝ}
    {q : ScalarModel.Four} {t : ℝ} (h : Lab.Flight c Z I q) (ht : t ∈ I) (n : ℕ) :
    ScaledExterior 0 n (fun x => densityValuePerturbation (offerDensityValues Z (t,x))) :=
  (ScaledExterior.pi fun i : Axis => ScaledExterior.pi fun j : Axis =>
    flight_metricScaled h ht i.succ j.succ n).prod
      ((flight_lapseScaled h ht (flight_offerDensity_regular_orders h ht n).1).prod
        (ScaledExterior.pi fun i => flight_shiftScaled h ht i ((flight_offerDensity_regular_orders h ht n).2.1 i)))

private theorem flight_offerRateScaled {c : Constants} {Z : Development} {I : Set ℝ}
    {q : ScalarModel.Four} {t : ℝ} (h : Lab.Flight c Z I q) (ht : t ∈ I)
    (hOld : RegularOfferDensity c (fun x => offerDensityValues Z (t,x))
      (fun x => offerDensityRates c Z (t,x)) (fun x => Z.2 (t,x))) (n : ℕ) (i : RateIndex) :
    ScaledExterior 1 n (fun x => (offerDensityRates c Z (t,x)).entry i) := by
  rcases i with ⟨k,i,j⟩ | ⟨i,j⟩ | ⟨⟩ | i | i | ⟨i,j⟩
  · let f : Function3 := fun x => (offerDensityValues Z (t,x)).metric i j - (1 : Mat3) i j
    have he : partialD f k = fun x => (offerDensityRates c Z (t,x)).metricGrad k i j := by
      funext x
      rw [partialD, show f = _ from rfl, fderiv_sub_const]
      exact hOld.jets.metric x k i j
    change ScaledExterior 1 n (fun x => (offerDensityRates c Z (t,x)).metricGrad k i j)
    rw [← he]
    exact (flight_metricScaled h ht i.succ j.succ (n+1)).direction k
  · exact LabDecays.scaled ((flight_offerDensity_regular_orders h ht n).2.2.1 i j) (h.endMomentum t ht i j)
  · exact LabDecays.scaled (flight_offerDensity_regular_orders h ht n).2.2.2 (h.matter t ht).2
  · convert (flight_scalarScaled h ht (n+1)).direction i using 1
    exact funext fun x => (hOld.jets.scalar x i).symm
  · convert (flight_lapseScaled h ht (flight_offerDensity_regular_orders h ht (n+1)).1).direction i using 1
    exact funext fun x => (hOld.jets.lapse x i).symm
  · convert (flight_shiftScaled h ht j ((flight_offerDensity_regular_orders h ht (n+1)).2.1 j)).direction i using 1
    exact funext fun x => (hOld.jets.shift x i j).symm

private theorem restart_offerRateScaled {c : Constants} {S ξ : ℝ} {v : CarrierData}
    (hv : RestartInput S ξ v) (n : ℕ) (i : RateIndex) :
    ScaledExterior 1 n (fun x => (restartFreeRateIncrement c v x).entry i) := by
  have hq (j : Component) := rapid_scaled (hv.2 j).1 (v.regular j).1 0 (n+1)
  have hp (j : Component) := rapid_scaled (hv.2 j).2 (v.regular j).2 1 n
  rcases i with ⟨k,i,j⟩ | ⟨i,j⟩ | ⟨⟩ | i | i | ⟨i,j⟩
  · exact ((hq (tt i j)).direction k).smul c.kappa
  · exact (hp (tt i j)).smul c.kappa⁻¹
  · exact hp sc
  · exact (hq sc).direction i
  · exact scaled_zero 1 n
  · exact scaled_zero 1 n

private theorem flight_restartValueScaled {c : Constants} {Z : Development} {I : Set ℝ}
    {q : ScalarModel.Four} {t S ξ : ℝ} {v : CarrierData} (h : Lab.Flight c Z I q) (ht : t ∈ I)
    (hv : RestartInput S ξ v) (n : ℕ) :
    ScaledExterior 0 n (fun x => densityValuePerturbation
      ((offerDensityValues Z (t,x)).shiftBy (restartFreeValueIncrement c v x) 1)) := by
  let free : Space3 → ValueCoordinates := fun x => (fun i j => c.kappa * v.q (tt i j) 0 x, 0, 0)
  have hFree : ScaledExterior 0 n free :=
    (ScaledExterior.pi fun i => ScaledExterior.pi fun j =>
      (rapid_scaled (hv.2 (tt i j)).1 (v.regular (tt i j)).1 0 n).smul c.kappa).prod
        (scaled_zero 0 n)
  have he : (fun x => densityValuePerturbation
      ((offerDensityValues Z (t,x)).shiftBy (restartFreeValueIncrement c v x) 1)) =
      (fun x => densityValuePerturbation (offerDensityValues Z (t,x))) + free := by
    funext x
    ext i j
    · simp only [densityValuePerturbation, DensityValues.shiftBy, restartFreeValueIncrement,
        Matrix.add_apply, one_smul, Matrix.of_apply, Prod.fst_add, Pi.add_apply, free]
      ring
    · simp [densityValuePerturbation, DensityValues.shiftBy, restartFreeValueIncrement, free]
    · simp [densityValuePerturbation, DensityValues.shiftBy, restartFreeValueIncrement, free]
  rw [he]
  exact (flight_offerValueScaled h ht n).add hFree

private theorem secondJetBound_of_words {f : Space3 → E} {x : Space3} {B : ℝ}
    (hf : ContDiff ℝ 2 f)
    (h : ∀ w : List Axis, w.length ≤ 2 → ‖spatialDifferentialWord f w x‖ ≤ B) :
    ReopenedOfferSecondJetBound f x B :=
  ⟨hf,h [] (by decide),fun i => h [i] (by simp),fun i j => h [j,i] (by simp)⟩

/-- A finite-order word envelope at one exterior point. -/
def ReopenedOfferWordBound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Space3 → E) (x : Space3) (n : ℕ) (B : ℝ) : Prop :=
  ContDiff ℝ n f ∧
    ∀ w : List Axis, w.length ≤ n → ‖spatialDifferentialWord f w x‖ ≤ B

/-- Word envelopes for the two backgrounds in the physical reopened load. -/
def ReopenedOfferAnnularWordBackground (c : Constants) (v : CarrierData)
    (Z : Development) (t r : ℝ) (x : Space3) (n : ℕ) (B : ℝ) : Prop :=
  let Z₀ := fun p => densityValuePerturbation (offerDensityValues Z (t,r • p))
  let D₀ := fun p => scaleRates r (offerDensityRates c Z (t,r • p))
  let Zb := fun p => densityValuePerturbation
    ((offerDensityValues Z (t,r • p)).shiftBy (restartFreeValueIncrement c v (r • p)) 1)
  let Db := fun p => scaleRates r
    ((offerDensityRates c Z (t,r • p)).shiftBy (restartFreeRateIncrement c v (r • p)) 1)
  (ReopenedOfferWordBound Z₀ x n B ∧ ReopenedOfferWordBound Zb x n B) ∧
    ∀ i, ReopenedOfferWordBound (fun p => (D₀ p).entry i) x n B ∧
      ReopenedOfferWordBound (fun p => (Db p).entry i) x n B

/-- The canonical old slice and the actual free increment supply every fixed
finite order of scaled background words. -/
theorem exists_reopenedOffer_annularWordBackground {c : Constants} {S ξ t : ℝ} {v : CarrierData}
    {Z : Development} {I : Set ℝ} {q : ScalarModel.Four}
    (hFlight : Lab.Flight c Z I q) (ht : t ∈ I) (hv : RestartInput S ξ v)
    (hOld : RegularOfferDensity c (fun x => offerDensityValues Z (t,x))
      (fun x => offerDensityRates c Z (t,x)) (fun x => Z.2 (t,x))) (n : ℕ) :
    ∃ Rback B : ℝ, 1 ≤ Rback ∧ 0 ≤ B ∧
      ∀ (r : ℝ) (x : Space3), Rback ≤ r → (1/2 : ℝ) ≤ ‖x‖ →
        ReopenedOfferAnnularWordBackground c v Z t r x n (B / r) := by
  let V : Bool → Space3 → ValueCoordinates
    | false => fun y => densityValuePerturbation (offerDensityValues Z (t,y))
    | true => fun y => densityValuePerturbation
        ((offerDensityValues Z (t,y)).shiftBy (restartFreeValueIncrement c v y) 1)
  let D : Bool × RateIndex → Function3
    | (false,i) => fun y => (offerDensityRates c Z (t,y)).entry i
    | (true,i) => fun y => ((offerDensityRates c Z (t,y)).shiftBy (restartFreeRateIncrement c v y) 1).entry i
  have hV (b : Bool) : ScaledExterior 0 n (V b) := by
    cases b
    · exact flight_offerValueScaled hFlight ht n
    · exact flight_restartValueScaled hFlight ht hv n
  have hD (b : Bool × RateIndex) : ScaledExterior 1 n (D b) := by
    rcases b with ⟨b,i⟩
    cases b
    · exact flight_offerRateScaled hFlight ht hOld n i
    · change ScaledExterior 1 n (fun y =>
        ((offerDensityRates c Z (t,y)).shiftBy (restartFreeRateIncrement c v y) 1).entry i)
      simp only [DensityRates.entry_shiftBy, one_mul]
      exact (flight_offerRateScaled hFlight ht hOld n i).add (restart_offerRateScaled hv n i)
  obtain ⟨RV,BV,hRV,hBV,hValue⟩ := ScaledExterior.finite hV
  obtain ⟨RD,BD,_,_,hRate⟩ := ScaledExterior.finite hD
  refine ⟨max RV RD,max BV BD,hRV.trans (le_max_left _ _),hBV.trans (le_max_left _ _),?_⟩
  intro r x hr hx
  have hr₀ : 0 ≤ r := (zero_le_one.trans hRV).trans ((le_max_left _ _).trans hr)
  have hV' (b : Bool) : ReopenedOfferWordBound (fun y => V b (r • y)) x n (max BV BD / r) := by
    have hReg : ContDiff ℝ n (fun y => V b (r • y)) := (hV b).1.comp (contDiff_id.const_smul r)
    refine ⟨hReg,?_⟩
    intro w hw
    have h := (hValue b r x ((le_max_left _ _).trans hr) hx w hw).trans
      (div_le_div_of_nonneg_right (le_max_left BV BD) hr₀)
    simpa only [pow_zero, one_smul] using h
  have hD' (b : Bool × RateIndex) :
      ReopenedOfferWordBound (fun y => r * D b (r • y)) x n (max BV BD / r) := by
    refine ⟨scaled_regular (hD b).1 r r,?_⟩
    intro w hw
    have h := (hRate b r x ((le_max_right _ _).trans hr) hx w hw).trans
      (div_le_div_of_nonneg_right (le_max_right BV BD) hr₀)
    simpa only [pow_one, smul_eq_mul] using h
  unfold ReopenedOfferAnnularWordBackground
  refine ⟨⟨hV' false,hV' true⟩,fun i => ?_⟩
  simpa only [DensityRates.entry_scaleRates] using And.intro (hD' (false,i)) (hD' (true,i))

/-- At order two, the word supplier gives the directional jets of the
first differentiated equation. -/
theorem exists_reopenedOffer_annularSecondBackground {c : Constants} {S ξ t : ℝ} {v : CarrierData}
    {Z : Development} {I : Set ℝ} {q : ScalarModel.Four}
    (hFlight : Lab.Flight c Z I q) (ht : t ∈ I) (hv : RestartInput S ξ v)
    (hOld : RegularOfferDensity c (fun x => offerDensityValues Z (t,x))
      (fun x => offerDensityRates c Z (t,x)) (fun x => Z.2 (t,x))) :
    ∃ Rback B : ℝ, 1 ≤ Rback ∧ 0 ≤ B ∧
      ∀ (r : ℝ) (x : Space3), Rback ≤ r → (1/2 : ℝ) ≤ ‖x‖ →
        ReopenedOfferAnnularSecondBackground c v Z t r x (B / r) := by
  obtain ⟨R,B,hR,hB,h⟩ := exists_reopenedOffer_annularWordBackground hFlight ht hv hOld 2
  refine ⟨R,B,hR,hB,fun r x hr hx => ?_⟩
  obtain ⟨⟨hV₀,hVb⟩,hD⟩ := h r x hr hx
  exact ⟨⟨secondJetBound_of_words hV₀.1 hV₀.2, secondJetBound_of_words hVb.1 hVb.2⟩,
    fun i => ⟨secondJetBound_of_words (hD i).1.1 (hD i).1.2,
      secondJetBound_of_words (hD i).2.1 (hD i).2.2⟩⟩

/-- All eight auxiliary fields of the actual reopened graph have inverse-cubic
Cartesian Hessians at a fixed admitted phase of the old flight. -/
theorem CarrierOfferFourierReopening.auxiliary_sharp_second {c : Constants}
    {S Q η κ ξ t : ℝ} {J : ℝ≥0∞} {v : CarrierData} {Z : ℝ → Development}
    (F : CarrierOfferFourierReopening c S Q η κ J v Z t) (hJ : J < (∞ : ℝ≥0∞))
    (hv : RestartInput S ξ v) (θ : ℝ) {I : Set ℝ} {q : ScalarModel.Four}
    (hFlight : Lab.Flight c (Z θ) I q) (ht : t ∈ I)
    (hOld : RegularOfferDensity c (fun y => offerDensityValues (Z θ) (t,y))
      (fun y => offerDensityRates c (Z θ) (t,y)) (fun y => (Z θ).2 (t,y))) :
    ∃ R C : ℝ, 1 ≤ R ∧ 0 ≤ C ∧ ∀ (x : Space3), R ≤ ‖x‖ → ∀ j k l,
      ‖partialD (partialD (auxiliarySlot (F.auxiliary θ) j) k) l x‖ ≤ C / ‖x‖ ^ 3 := by
  obtain ⟨R,B,_,hB,hBack⟩ := exists_reopenedOffer_annularSecondBackground hFlight ht hv hOld
  exact F.auxiliary_sharp_second_of_background hJ hv θ hOld (Rback := R) hB hBack

end QG.Scalar.Geometry.AuxiliaryPrice
