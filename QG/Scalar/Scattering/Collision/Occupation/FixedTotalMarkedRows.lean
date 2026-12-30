import QG.Scalar.Scattering.Collision.Occupation.MarkedRestPointwiseSquare
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalSpectatorMeasure
import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkExactRow
import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkRelabel
import QG.Scalar.Scattering.Collision.Occupation.AddedMarkExactRow
import QG.Scalar.Scattering.Collision.Occupation.MarkedBandMass

/-! The physical two-to-three squared rows before lifting through shared spectators. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel
open private occupationFibreMeasure_finite from QG.Scalar.Scattering.Collision.Occupation.FixedTotalSpectatorMeasure

/-- The squared active row on the exact two- and three-leg occupation
measures, at every total below the lab-energy ceiling. -/
def FixedTotalMarkedSquareRow (K : Shell 2 × Shell 3 → ℂ) (D : ℝ) (C : ℝ≥0∞) : Prop :=
  ∀ Q : Four, Q.1 ≤ D → ∀ᵐ p ∂occupationFibreMeasure 0 Q,
    (∫⁻ q, ‖K (p,q)‖ₑ ^ 2 ∂occupationFibreMeasure 1 Q) ≤ C

theorem fixedTotalMarkedSquareRow_of_chart {K : Shell 2 × Shell 3 → ℂ}
    (hK : Measurable K) {D : ℝ} {C : ℝ≥0∞}
    (hrow : ∀ Q ∈ futureCone, Q.1 ≤ D → ∀ u : Angle,
      (∫⁻ k in threeBodySoftDomain Q, ∫⁻ v : Angle,
        ENNReal.ofReal (legMeasure k * ‖K (boostedRestPair Q u, markedTripleAtTotal Q k v)‖ ^ 2)
        ∂phaseTwo) ≤ C) :
    FixedTotalMarkedSquareRow K D C := by
  intro Q hQD
  by_cases hQ : Q ∈ futureCone
  · let : IsFiniteMeasure (occupationFibreMeasure 1 Q) := occupationFibreMeasure_finite 1 Q
    have hpair : Measurable (boostedRestPair Q) :=
      (show Measurable (Function.uncurry boostedRestPair) from measurable_boostedRestPair).of_uncurry_left
    have hW : Measurable (fun z : Shell 2 × Shell 3 => ‖K z‖ₑ ^ 2) := hK.enorm.pow_const 2
    rw [occupationFibreMeasure, ite_eq_left hQ]
    refine (ae_map_iff hpair.aemeasurable ?_).2 (ae_of_all _ fun u => ?_)
    · exact measurableSet_le hW.lintegral_prod_right' measurable_const
    · have hF : Measurable (fun q : Shell 3 => ‖K (boostedRestPair Q u,q)‖ₑ ^ 2) :=
        (hK.comp (measurable_prodMk_left (x := boostedRestPair Q u))).enorm.pow_const 2
      rw [lintegral_occupationFibreMeasure_one Q hF]
      have hm (k : Space3) (x : ℂ) :
          ENNReal.ofReal (legMeasure k * ‖x‖ ^ 2) = ENNReal.ofReal (legMeasure k) * ‖x‖ₑ ^ 2 := by
        rw [ENNReal.ofReal_mul (by unfold legMeasure; positivity),
          ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      simpa only [hm] using hrow Q hQ hQD u
  · simp [occupationFibreMeasure, hQ]

theorem FixedTotalMarkedSquareRow.output_permute {K : Shell 2 × Shell 3 → ℂ}
    (hK : Measurable K) {D : ℝ} {C : ℝ≥0∞} (h : FixedTotalMarkedSquareRow K D C)
    (σ : Equiv.Perm (Fin 3)) :
    FixedTotalMarkedSquareRow (fun z => K (z.1, z.2 ∘ σ)) D C := by
  intro Q hQD
  by_cases hQ : Q ∈ futureCone
  · filter_upwards [h Q hQD] with p hp
    exact (lintegral_occupationFibreMeasure_comp_perm (n := 1) hQ σ
      ((hK.comp (measurable_prodMk_left (x := p))).enorm.pow_const 2)).trans_le hp
  · simp [occupationFibreMeasure, hQ]

/-- The original normalized coefficient in its actual marked spin slot. -/
def fixedTotalOriginalMarkNormalized (A : CollisionData) (c : Constants)
    (a : Fin 3) (i j : Axis) (z : Shell 2 × Shell 3) : ℂ :=
  energyNormalizedOriginalMark A c z.1 (z.2 ∘ markedOutputPermutation a) i j

theorem measurable_fixedTotalOriginalMarkNormalized (A : CollisionData) (c : Constants)
    (a : Fin 3) (i j : Axis) :
    Measurable (fixedTotalOriginalMarkNormalized A c a i j) := by
  have hσ : Measurable (fun q : Shell 3 => q ∘ markedOutputPermutation a) := by
    rw [measurable_pi_iff]
    exact fun l => measurable_pi_apply (markedOutputPermutation a l)
  let ρ (z : Shell 2 × Shell 3) : Shell 2 × Shell 3 := (z.1, z.2 ∘ markedOutputPermutation a)
  have hρ : Measurable ρ := (measurable_fst : Measurable (Prod.fst : Shell 2 × Shell 3 → Shell 2)).prodMk
    (hσ.comp (measurable_snd : Measurable (Prod.snd : Shell 2 × Shell 3 → Shell 3)))
  let N (z : Shell 2 × Shell 3) : ℝ := energyNormalizedOriginalMark A c z.1 z.2 i j
  have hN : Measurable N := measurable_energyNormalizedOriginalMark A c i j
  change Measurable (Complex.ofReal ∘ N ∘ ρ)
  exact Complex.continuous_ofReal.measurable.comp (hN.comp hρ)

/-- The original mark has a finite squared row at every lab energy and
in every marked slot of the same-total three-leg measure. -/
theorem exists_fixedTotalOriginalMark_square_row (A : CollisionData) (c : Constants)
    (hA : A.ratio = ratio) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (D : ℝ) (a : Fin 3) (i j : Axis),
      FixedTotalMarkedSquareRow (fixedTotalOriginalMarkNormalized A c a i j) D C := by
  obtain ⟨C, _, hC⟩ := exists_energyNormalized_originalMark_square_row_bound A c hA
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun D a i j => ?_⟩
  let K (z : Shell 2 × Shell 3) : ℂ := energyNormalizedOriginalMark A c z.1 z.2 i j
  have hK : Measurable K := Complex.continuous_ofReal.measurable.comp
    (measurable_energyNormalizedOriginalMark A c i j)
  apply FixedTotalMarkedSquareRow.output_permute hK _ (markedOutputPermutation a)
  apply fixedTotalMarkedSquareRow_of_chart hK
  intro Q hQ _ u
  simpa only [K, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hC Q hQ u i j

end QG.Scalar.Scattering
