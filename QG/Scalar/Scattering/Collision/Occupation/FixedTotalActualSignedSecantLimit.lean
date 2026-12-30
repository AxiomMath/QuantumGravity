import QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticWeightSum
import QG.Scalar.Scattering.Collision.Generators.FixedTotalSignedTrialWickSecant
import QG.Scalar.Scattering.Collision.Generators.FixedTotalSignedWeightedCutLimit
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalAddedMarkLogSecant
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOriginalMarkLogSecant

/-! The count limit of the actual encoded generator secant at fixed log masses. -/

noncomputable section
open Filter MeasureTheory Set NormedSpace
open scoped InnerProductSpace Interval Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private restTrialPoint quarticRestWickCut from QG.Scalar.Scattering.Collision.Generators.FixedTotalSignedTrialWickSecant
open private fixedTotalTrialQuarticBlock_sum from QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialPairCore

local notation "Fibre" => FixedTotalOccupationSum (1,0) unitOccupationTotal_future
local notation "Op₀" => Fibre →L[ℂ] Fibre
local instance : NormedSpace ℝ Op₀ := NormedSpace.restrictScalars ℝ ℂ _
local instance : ContinuousSMul ℝ Op₀ :=
  ⟨show Continuous (fun p : ℝ × Op₀ => (p.1 : ℂ) • p.2) from
    (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd⟩

private theorem quarticWickPrice_ge_linear (n : ℕ) :
    (n+1 : ℕ) ≤ (Fintype.card (Spins 2) : ℝ)^2 *
      ((Fintype.card (Fin 2 ↪ Fin (2+n)) : ℝ)/2) := by
  have hS : 1 ≤ (Fintype.card (Spins 2) : ℝ) := by exact_mod_cast Fintype.card_pos (α := Spins 2)
  rw [quarticWickCard]
  push_cast
  have hn : (n : ℝ) + 1 ≤ (2+(n : ℝ))*(1+n)/2 := by
    nlinarith only [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
  exact hn.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hS))

/-- If the other three literal rows have a weighted count limit, the
whole signed endpoint has a norm limit on the same physical rest carrier.
The quartic row is extracted from the actual cutoff, whose pairing fixes it. -/
theorem exists_actualSignedTrialWickCut_normLimit
    (A : CollisionData) (c : Constants) (profile : ℝ → ℝ)
    (hp : Measurable profile) {B : ℝ} (hB : ∀ t > 0, |profile t| ≤ B)
    (hRatio : A.ratio = ratio) (hRs : A.Rs ≤ 1/2) (hR : ∀ d, A.R d ≤ Real.exp (-2))
    (x : ℝ) {α β : ℝ} (hβ : 0 ≤ β) (hgap : β < α) :
    let P := restTrialPoint c x
    ∀ (T : ℕ → Op (fixedTotalOccupationSumHilbert P P.property))
      (_hT : ∀ N (u v : FixedTotalOccupationSum P P.property),
        ⟪v,T N u⟫_ℂ = fixedTotalLiftElement (trialPrescribedBlock A c profile) P N
          (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v)),
    (∀ M, FixedTotalCompressionIntegrable (higherOrdinaryBlock A c univ) P P.property M) →
    ∀ (V : ℕ → Op₀) (V₀ : Op₀),
      (∀ N (u v : Fibre),
        let a := fixedTotalWeightDecode α (hβ.trans hgap.le) u
        let b := fixedTotalWeightCut β hβ N v
        ⟪v,V N u⟫_ℂ = (fixedTotalOriginalMarkFiniteLogJet A c N 0 a b x +
          fixedTotalAddedMarkFiniteLogJet A c N 0 a b x) +
          fixedTotalRestOrdinaryFiniteLogJet A c univ N 0 a b x) →
      Tendsto V atTop (𝓝 V₀) →
      ∃ U : Op₀, Tendsto (fun N => fixedTotalSignedWeightedGeneratorCut α β
        (hβ.trans hgap.le) hβ N (fixedTotalWickCutToRest P P.property (T N))) atTop (𝓝 U) := by
  intro P T hT hOrd V V₀ hV hV₀
  let W (N : ℕ) : Op₀ := fixedTotalSignedWeightedGeneratorCut α β
    (hβ.trans hgap.le) hβ N (fixedTotalWickCutToRest P P.property (T N))
  let Q (N : ℕ) : Op₀ := (-Complex.I) • W N - V N
  obtain ⟨C,hC,hQuartic⟩ := fixedTotalTrialPairLifted_count_bound A c profile hp hB
    (E := P.val.1) (lt_of_le_of_lt (norm_nonneg _) P.property).le
  have hQuart (n : ℕ) (u v : FixedTotalOccupationSum P P.property) :
      ‖fixedTotalLifted (trialPrescribedBlock A c profile) P 0 0 n
        (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v)‖ ≤
        (Fintype.card (Spins 2) : ℝ)^2 * ((Fintype.card (Fin 2 ↪ Fin (2+n)) : ℝ)/2) *
          C * ‖u (0+n)‖ * ‖v (0+n)‖ := by
    refine (hQuartic P.property le_rfl n u v).trans ?_
    rw [mul_comm C]
    gcongr
    exact quarticWickPrice_ge_linear n
  have hQ (N : ℕ) (u v : Fibre) : ⟪v,Q N u⟫_ℂ =
      quarticRestWickCut A c profile N (fixedTotalWeightDecode α (hβ.trans hgap.le) u)
        (fixedTotalWeightCut β hβ N v) x := by
    dsimp only [Q]
    rw [sub_apply, inner_sub_right, smul_apply, inner_smul_right]
    change -Complex.I * ⟪v,W N u⟫_ℂ - ⟪v,V N u⟫_ℂ = _
    rw [show ⟪v,W N u⟫_ℂ = _ from fixedTotalSignedTrialWickCut_pairing A c profile hp hB
      hRatio hRs hR N x α β (hβ.trans hgap.le) hβ (T N) (hT N) hOrd u v, hV]
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul, add_assoc, add_sub_cancel_right]
  have hEntries (N : ℕ) (u v : Fibre) :
      let a := fixedTotalOccupationSumUnitary P P.property (fixedTotalWeightDecode α (hβ.trans hgap.le) u)
      let b := fixedTotalOccupationSumUnitary P P.property (fixedTotalWeightCut β hβ N v)
      ⟪v,Q N u⟫_ℂ = ∑ n ∈ Finset.range (N+1), fixedTotalLifted (trialPrescribedBlock A c profile) P 0 0 n
        (fixedTotalOccupationSumWave a) (fixedTotalOccupationSumWave b) := by
    rw [hQ, quarticRestWickCut, fixedTotalTrialQuarticBlock_sum]
  obtain ⟨U,hU,_,_⟩ := exists_fixedTotalQuartic_weightedCount_limit
    (trialPrescribedBlock A c profile) P.property hC hβ hgap hQuart Q hEntries
  refine ⟨Complex.I • (U+V₀), ?_⟩
  have h := (hU.add hV₀).const_smul Complex.I
  have hEq (N : ℕ) : Complex.I • (Q N+V N) = W N := by
    dsimp only [Q]
    rw [sub_add_cancel, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  exact h.congr' (Eventually.of_forall hEq)

/-- The ordinary and marked zeroth jets supply the three remaining actual
rows on one small physical mass interval. -/
theorem exists_actualSignedTrialWickCut_normLimit_below
    (A : CollisionData) (c : Constants) (profile : ℝ → ℝ)
    (hp : Measurable profile) {B : ℝ} (hB : ∀ t > 0, |profile t| ≤ B)
    (hRatio : A.ratio = ratio) (hRs : A.Rs ≤ 1/2)
    (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ (R : ℕ → ℝ), Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
    ∃ δ > (0 : ℝ), ∀ x : ℝ, Real.exp (logMassOfLogCollision c x) ≤ δ →
    (∀ d, A.R d ≤ R d) →
      ∀ (α β : ℝ) (hβ : 0 ≤ β) (hgap : β < α),
      let P := restTrialPoint c x
      ∀ (T : ℕ → Op (fixedTotalOccupationSumHilbert P P.property)),
        (∀ N (u v : FixedTotalOccupationSum P P.property),
          ⟪v,T N u⟫_ℂ = fixedTotalLiftElement (trialPrescribedBlock A c profile) P N
            (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v)) →
        ∃ U : Op₀, Tendsto (fun N => fixedTotalSignedWeightedGeneratorCut α β
          (hβ.trans hgap.le) hβ N (fixedTotalWickCutToRest P P.property (T N))) atTop (𝓝 U) := by
  obtain ⟨Q,_,hQp,hQc,hIntegrable⟩ := exists_fixedTotalHigherOrdinary_bounded
    (fun d => min (cap d) (Real.exp (-2))) (fun d => lt_min (hcap d) (Real.exp_pos _))
  obtain ⟨R,hRa,hRp,hRc,hOrdinary⟩ := exists_fixedTotalRestOrdinary_weightedJet_hasDerivAt A Q hQp
  obtain ⟨δ₁,hδ₁,_,_,_,hOriginal⟩ := exists_fixedTotalOriginalMark_weightedFiniteLogJet A c hRatio 0
  obtain ⟨δ₂,hδ₂,_,_,_,hAdded⟩ := exists_fixedTotalAddedMark_weightedFiniteLogJet A c hRs 0
  refine ⟨R,hRa,hRp,fun d => (hRc d).trans ((hQc d).trans (min_le_left _ _)),min δ₁ δ₂,lt_min hδ₁ hδ₂,?_⟩
  intro x hx hAr α β hβ hgap P T hT
  obtain ⟨O,O₀,hO,hO₀,_⟩ := hOrdinary A rfl hAr c univ α β hβ hgap
  obtain ⟨L,hL,_,L₀,hL₀,_⟩ := hOriginal x (hx.trans (min_le_left _ _)) α β hβ hgap
  obtain ⟨M,hM,_,M₀,hM₀⟩ := hAdded x (hx.trans (min_le_right _ _)) α β hβ hgap
  have hAQ (d : ℕ) : A.R d ≤ Q d := (hAr d).trans (hRc d)
  have hCap (d : ℕ) : A.R d ≤ Real.exp (-2) := (hAQ d).trans ((hQc d).trans (min_le_right _ _))
  have hEnergy : 0 ≤ P.val.1 := (lt_of_le_of_lt (norm_nonneg _) P.property).le
  have hOrd := (hIntegrable A hAQ c hEnergy P.property le_rfl univ).1
  exact exists_actualSignedTrialWickCut_normLimit A c profile hp hB hRatio hRs hCap
    x hβ hgap T hT hOrd (fun N => (L N+M N)+O 0 x N) ((L₀+M₀)+O₀ 0 x)
    (fun N u v => by simp only [add_apply, inner_add_right, hL, hM, hO])
    ((hL₀.add hM₀).add (hO₀ 0 x))

/-- The exact signed secants converge in norm at any two fixed log masses.
Their bound is uniform in occupation cutoff for those endpoints. -/
theorem exists_actualSignedWeightedGeneratorCut_secant_limit
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (T : ℕ → ℝ → Op₀)
    (x y : ℝ) (Uₓ Uᵧ : Op₀)
    (hx : Tendsto (fun N => fixedTotalSignedWeightedGeneratorCut α β hα hβ N (T N x)) atTop (𝓝 Uₓ))
    (hy : Tendsto (fun N => fixedTotalSignedWeightedGeneratorCut α β hα hβ N (T N y)) atTop (𝓝 Uᵧ)) :
    let B (N : ℕ) := slope (fun z => fixedTotalSignedWeightedGeneratorCut α β hα hβ N (T N z)) x y
    ∃ C ≥ (0 : ℝ), (∀ N, ‖B N‖ ≤ C) ∧ Tendsto B atTop (𝓝 ((y-x)⁻¹ • (Uᵧ-Uₓ))) := by
  intro B
  have h : Tendsto B atTop (𝓝 ((y-x)⁻¹ • (Uᵧ-Uₓ))) := by
    simpa only [B, slope_def_module] using (hy.sub hx).const_smul (y-x)⁻¹
  have hbd : Bornology.IsBounded (Set.range B) := Metric.isBounded_range_of_tendsto B h
  obtain ⟨C,hC⟩ := (isBounded_iff_forall_norm_le (s := Set.range B)).mp hbd
  exact ⟨max C 0, le_max_right _ _, fun n => (hC (B n) (mem_range_self n)).trans (le_max_left _ _), h⟩

/-- Count removal for the physical signed group secant, with the actual
encoded endpoint operators and the original oriented time integral. -/
theorem fixedTotalActualSignedWeightedGroup_slope
    (α γ β η : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hη : 0 ≤ η)
    (T : ℕ → ℝ → Op₀)
    (hT : ∀ N y (u : Fibre), fixedTotalOccupationCut N (T N y u) = T N y u)
    (L R : ℕ → ℝ → Op₀) (L₀ R₀ : ℝ → Op₀) (Uₓ Uᵧ : Op₀)
    (F : ℕ → ℝ → Fibre) (F₀ : ℝ → Fibre) (x y t : ℝ) (u : Fibre)
    {Cₗ Cᵣ : ℝ} (hCₗ : 0 ≤ Cₗ)
    (hL : ∀ N, ∀ s ∈ uIcc 0 t, ∀ v, fixedTotalWeightDecode η hη (L N s v) =
      exp (s • (Complex.I • T N x)) (fixedTotalWeightDecode β hβ v))
    (hR : ∀ N, ∀ s ∈ uIcc 0 t, ∀ v, fixedTotalWeightDecode γ hγ (R N s v) =
      exp (s • (Complex.I • T N y)) (fixedTotalWeightDecode α hα v))
    (hF : ∀ N z, fixedTotalWeightDecode η hη (F N z) =
      exp (t • (Complex.I • T N z)) (fixedTotalWeightDecode α hα u))
    (hLb : ∀ N, ∀ s ∈ uIcc 0 t, ‖L N s‖ ≤ Cₗ) (hRb : ∀ N, ∀ s ∈ uIcc 0 t, ‖R N s‖ ≤ Cᵣ)
    (hLc : ∀ N v, ContinuousOn (fun s => L N s v) (uIcc 0 t))
    (hRc : ∀ N, ContinuousOn (fun s => R N s u) (uIcc 0 t))
    (hLt : ∀ s ∈ uIcc 0 t, ∀ v, Tendsto (fun N => L N s v) atTop (𝓝 (L₀ s v)))
    (hRt : ∀ s ∈ uIcc 0 t, ∀ v, Tendsto (fun N => R N s v) atTop (𝓝 (R₀ s v)))
    (hFx : Tendsto (fun N => F N x) atTop (𝓝 (F₀ x)))
    (hFy : Tendsto (fun N => F N y) atTop (𝓝 (F₀ y)))
    (hx : Tendsto (fun N => fixedTotalSignedWeightedGeneratorCut γ β hγ hβ N (T N x)) atTop (𝓝 Uₓ))
    (hy : Tendsto (fun N => fixedTotalSignedWeightedGeneratorCut γ β hγ hβ N (T N y)) atTop (𝓝 Uᵧ)) :
    slope F₀ x y = ∫ s in 0..t, L₀ (t-s) (((y-x)⁻¹ • (Uᵧ-Uₓ)) (R₀ s u)) := by
  obtain ⟨C,hC,hBound,hConv⟩ := exists_actualSignedWeightedGeneratorCut_secant_limit
    hγ hβ T x y Uₓ Uᵧ hx hy
  exact fixedTotalSignedWeightedGroup_cutSlope_limit α γ β η hα hγ hβ hη T hT L R L₀ R₀
    ((y-x)⁻¹ • (Uᵧ-Uₓ)) F F₀ x y t u hCₗ hC hL hR hF hLb hRb hLc hRc hLt hRt hFx hFy hBound hConv

end QG.Scalar.Scattering
