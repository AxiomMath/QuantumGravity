import QG.Scalar.Scattering.Collision.Occupation.MarkedMeasuredExitLogJet

/-! The sharp measured coarea estimate for the differentiated added mark. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

open private unitPair from QG.Scalar.Scattering.Collision.Occupation.MarkedLogSquare
open private mul_relativeSlot_eq from QG.Scalar.Scattering.Collision.Occupation.MarkedExitLogJetBounds
open private markedExitMass markedExitMass_pos markedExitLogJet_bounded markedExitLogJet_measurable_fixed
  from QG.Scalar.Scattering.Collision.Occupation.MarkedMeasuredExitLogJet
open private weighted_lintegral_spin_eq from QG.Scalar.Scattering.Collision.Occupation.MarkedRestHilbertSchmidt

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private local instance : IsFiniteMeasure angularPhase := by unfold angularPhase; infer_instance

private theorem ennreal_norm_sum_three_sq_le (f : Fin 3 → ℂ) :
    ENNReal.ofReal (‖∑ a, f a‖^2) ≤ 3 * ∑ a, ENNReal.ofReal (‖f a‖^2) := by
  have h := (sq_le_sq₀ (norm_nonneg (∑ a, f a))
    (Finset.sum_nonneg fun a _ => norm_nonneg (f a))).mpr (norm_sum_le Finset.univ f)
  have hs : ‖∑ a, f a‖^2 ≤ 3 * ∑ a, ‖f a‖^2 := by
    simp only [Fin.sum_univ_three] at h ⊢
    nlinarith only [h, sq_nonneg (‖f 0‖ - ‖f 1‖), sq_nonneg (‖f 0‖ - ‖f 2‖),
      sq_nonneg (‖f 1‖ - ‖f 2‖)]
  simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)] using ENNReal.ofReal_le_ofReal hs

set_option maxHeartbeats 2000000 in
theorem exists_markedMeasuredExitLogJet_square_bound (A : CollisionData) (c : Constants)
    (k : ℕ) (hA : A.Rs ≤ 1/2) :
    ∃ C ≥ (0 : ℝ), ∃ b : ℕ, ∀ x : ℝ,
      let m := Real.exp (logMassOfLogCollision c x)
      let z := markedExitMass c x
      z < 1 → ENNReal.ofReal (‖markedMeasuredExitLogJet A c k x hA‖^2) ≤
        (Fintype.card Hel : ℝ≥0∞) * (Fintype.card (Spins 3) : ℝ≥0∞) *
        (9 * addedMarkSquareBound (C * m^3 * (1 + Real.log (1/z))^b) z) := by
  obtain ⟨C, hC, b, hSlot⟩ := exists_lintegral_iteratedDeriv_markedRestSlot_bound A c k hA
  refine ⟨C, hC, b, ?_⟩
  intro x m z hz
  have hm : 0 < m := Real.exp_pos _
  let K := markedExitLogJet A c k x
  have hK : Measurable K := markedExitLogJet_measurable_fixed A c k x
  let F (v : AngularIndex × MarkedRestIndex) := ENNReal.ofReal (‖K v‖^2)
  have hF : Measurable F := (hK.norm.pow_const 2).ennreal_ofReal
  let B := (markedExitLogJet_bounded A c k x hA hz).choose
  have hB : ∀ v, ‖K v‖ ≤ B := (markedExitLogJet_bounded A c k x hA hz).choose_spec
  have hi : Integrable (fun v => ‖K v‖^2) (angularPhase.prod markedRestPhase) :=
    (integrable_const (B^2)).mono' (hK.norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun v => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hB v) 2)
  have hnorm : ENNReal.ofReal (‖markedMeasuredExitLogJet A c k x hA‖^2) =
      ∫⁻ u, ∫⁻ v, F (u,v) ∂markedRestPhase ∂angularPhase := by
    rw [markedMeasuredExitLogJet, dite_eq_left hz, norm_boundedRestKernelColumn_sq,
      ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _),
      lintegral_prod _ hF.aemeasurable]
  rw [hnorm]
  have hspin := weighted_lintegral_spin_eq (μ := phaseTwo) (ν := restShapeVolume 1)
    (w := 1) ENNReal.one_ne_top hF
  simp only [one_mul] at hspin
  rw [angularPhase, markedRestPhase, hspin]
  let D := addedMarkSquareBound (C * m^3 * (1 + Real.log (1/z))^b) z
  suffices hs : ∀ (i : Hel) (j : Spins 3),
      (∫⁻ uv : Angle × RestShapes 1, F ((uv.1,i),(uv.2,j)) ∂phaseTwo.prod (restShapeVolume 1)) ≤
        9 * D by
    calc
      _ ≤ ∑ _ : Hel, ∑ _ : Spins 3, 9 * D :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hs i j
      _ = _ := by simp only [D, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  intro i j
  let S (a : Fin 3) (uv : Angle × RestShapes 1) := iteratedDeriv k (fun h : ℝ =>
    (m * Real.exp h) • addedMarkSlot A c ((m * Real.exp h) • (unitPair uv.1).val)
      ((m * Real.exp h) • uv.2.val) a ![sc, Sum.inl i] j) 0
  have hS (a : Fin 3) : Measurable (S a) := by
    have hp : Measurable (fun u : Angle => (unitPair u).val) :=
      (show Measurable (Function.uncurry boostedRestPair) from measurable_boostedRestPair).of_uncurry_left
    let M (v : Angle × RestShapes 1) : Shell 2 × Shell 3 :=
      (m • (unitPair v.1).val, m • v.2.val)
    have hM : Measurable M :=
      ((hp.comp measurable_fst).const_smul m).prodMk
        ((measurable_subtype_coe.comp measurable_snd).const_smul m)
    have h := ((measurable_addedMarkRelativeLogSlot A c k a ![sc, Sum.inl i] j).comp hM).const_smul m
    have he (v : Angle × RestShapes 1) : m • addedMarkRelativeLogSlot A c k
        (m • (unitPair v.1).val) (m • v.2.val) a ![sc, Sum.inl i] j = S a v :=
      mul_relativeSlot_eq A c hm (unitPair v.1) v.2 a _ _ k
    change Measurable (fun v : Angle × RestShapes 1 => m • addedMarkRelativeLogSlot A c k
      (m • (unitPair v.1).val) (m • v.2.val) a ![sc, Sum.inl i] j) at h
    simpa only [he] using h
  let G (a : Fin 3) (uv : Angle × RestShapes 1) := ENNReal.ofReal (‖S a uv‖^2)
  have hG (a : Fin 3) : Measurable (G a) := ((hS a).norm.pow_const 2).ennreal_ofReal
  calc
    _ ≤ ∫⁻ uv, 3 * ∑ a, G a uv ∂phaseTwo.prod (restShapeVolume 1) := by
      apply lintegral_mono
      intro uv
      dsimp only [F,K]
      rw [markedExitLogJet_eq_slots]
      refine (ennreal_norm_sum_three_sq_le _).trans ?_
      gcongr with a _
      change ENNReal.ofReal (‖(1/2 : ℝ)^k • S a uv‖^2) ≤ G a uv
      apply ENNReal.ofReal_le_ofReal
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))) _
    _ = 3 * ∑ a, ∫⁻ uv, G a uv ∂phaseTwo.prod (restShapeVolume 1) := by
      rw [lintegral_const_mul' _ _ (by finiteness), lintegral_finsetSum _ (fun a _ => hG a)]
    _ ≤ 3 * ∑ _ : Fin 3, D := by
      gcongr with a _
      rw [lintegral_prod _ (hG a).aemeasurable]
      exact hSlot a ![sc, Sum.inl i] j m hm hz
    _ = 9 * D := by simp [nsmul_eq_mul]; ring

set_option maxHeartbeats 1700000 in
/-- The measured logarithmic jet of the added-mark column keeps the
cubic small-mass factor in the exact Hilbert norm. -/
theorem exists_markedMeasuredExitLogJet_cubic (A : CollisionData) (c : Constants)
    (k : ℕ) (hA : A.Rs ≤ 1/2) :
    ∃ C ≥ (0 : ℝ), ∃ b : ℕ, ∀ x : ℝ,
      let z := markedExitMass c x
      z < 1 → ‖markedMeasuredExitLogJet A c k x hA‖ ≤ C * z^3 * (1+Real.log (1/z))^b := by
  obtain ⟨K,hK,b,hBound⟩ := exists_markedMeasuredExitLogJet_square_bound A c k hA
  let L := ((Fintype.card Hel : ℝ) * Fintype.card (Spins 3)) *
    (9 * (phaseTwo univ).toReal^2) * ((solid univ).toReal / (2*Real.pi)^3)
  let C := Real.sqrt L * K / c.vertex^3
  have hC : 0 ≤ C := div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hK) (pow_nonneg (vertex_pos c).le _)
  refine ⟨C,hC,b+1,?_⟩
  intro x z hz
  let m := Real.exp (logMassOfLogCollision c x)
  let ell := 1+Real.log (1/z)
  let Z := K * m^3 * ell^b
  have hz₀ : 0 < z := markedExitMass_pos c x
  have hℓ : 1 ≤ ell := le_add_of_nonneg_right
    (Real.log_nonneg ((le_div_iff₀ hz₀).mpr (by simpa only [one_mul] using hz.le)))
  have habs : |Real.log z| ≤ ell^2 := by
    have hl : Real.log z ≤ 0 := Real.log_nonpos hz₀.le hz.le
    rw [abs_of_nonpos hl]
    dsimp only [ell]
    rw [one_div, Real.log_inv]
    nlinarith only [hl, sq_nonneg (Real.log z)]
  have he := hBound x hz
  change ENNReal.ofReal (‖markedMeasuredExitLogJet A c k x hA‖^2) ≤
    (Fintype.card Hel : ℝ≥0∞) * (Fintype.card (Spins 3) : ℝ≥0∞) * (9 * addedMarkSquareBound Z z) at he
  have hfinite : (Fintype.card Hel : ℝ≥0∞) * (Fintype.card (Spins 3) : ℝ≥0∞) *
      (9 * addedMarkSquareBound Z z) ≠ ⊤ := by
    have hs : solid univ ≠ ⊤ := by unfold solid; exact measure_ne_top _ _
    unfold addedMarkSquareBound
    finiteness
  have h := ENNReal.toReal_mono hfinite he
  rw [ENNReal.toReal_ofReal (sq_nonneg _)] at h
  have hL : 0 ≤ L := by unfold L; positivity
  have ht : ((Fintype.card Hel : ℝ≥0∞) * (Fintype.card (Spins 3) : ℝ≥0∞) *
      (9 * addedMarkSquareBound Z z)).toReal = L * Z^2 * |Real.log z| := by
    unfold L addedMarkSquareBound
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
    rw [ENNReal.toReal_ofReal (sq_nonneg Z), ENNReal.toReal_ofReal (by positivity)]
    ring
  rw [ht] at h
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg hC (pow_nonneg hz₀.le _))
    (pow_nonneg (zero_le_one.trans hℓ) _))).mp (h.trans ?_)
  change L * Z^2 * |Real.log z| ≤ (C * z^3 * ell^(b+1))^2
  calc
    _ ≤ L * Z^2 * ell^2 := mul_le_mul_of_nonneg_left habs (by positivity)
    _ = _ := by
      dsimp only [Z, C, z, markedExitMass]
      change L * (K * m^3 * ell^b)^2 * ell^2 =
        (Real.sqrt L * K / c.vertex^3 * (c.vertex*m)^3 * ell^(b+1))^2
      rw [pow_succ ell b]
      field_simp [(vertex_pos c).ne']
      ring_nf
      rw [Real.sq_sqrt hL]
      ring

end QG.Scalar.Scattering
