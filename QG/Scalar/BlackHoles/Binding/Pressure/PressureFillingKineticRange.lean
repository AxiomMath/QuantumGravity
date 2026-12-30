import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingNeutralOperators
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingEnergyFilter
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingSelectedRange

/-! Kinetic rank selection on the original Fock occupation columns. -/

noncomputable section

open QG.ScalarModel QG.Recognition QG.Spectral QG.Boson MeasureTheory Set
open scoped Classical FourierTransform SchwartzMap

namespace QG.Scalar.Binding.PressureFillingKineticRange

open QG.Canonical.BodyPlacement (Supported RotationSinglet)
open PressureFillingNeutralSpectral (momentumFrequency)
open PressureFillingNeutralFilter (filtered momentumRead bodyMomentum filtered_singlet)
open PressureFillingNeutralOperators
open PressureFillingEnergyFilter
open PressureFillingSelectedRange (kineticForm_retains_of_average)
open PressureFillingEnergyCentre (schwartzSquare_core_pos)

variable {c : Constants} (x : Realized c)

/-- The three original momentum graph outputs in Hilbert direct sum. -/
def momentumGraphs (r : ℝ) (η : 𝓢(ℝ, ℂ)) (A e : ℝ) :
    x.H.E →L[ℂ] PiLp 2 (fun _ : Axis => x.H.E) :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j => (energyFilter x η A e).comp (momentumOp x r A j))

theorem momentumGraphs_norm_sq (r : ℝ) (η : 𝓢(ℝ, ℂ)) (A e : ℝ) (v : x.H.E) :
    ‖momentumGraphs x r η A e v‖ ^ 2 =
      ∑ j : Axis, ‖energyFilter x η A e (momentumRead x r A j v)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  rfl

/-- Uniform contraction of the two filters after a fixed normalization
of the time profile, independent of the scale and the centre. -/
theorem kineticFilter_norm {r : ℝ} (hr : 0 < r) (η : 𝓢(ℝ, ℂ))
    (hη : ∀ t, ‖(𝓕 η : 𝓢(ℝ, ℂ)) t‖ ≤ (neutralBound hr)⁻¹) (A e : ℝ) :
    ‖(energyFilter x η A e).comp (neutralOp x r A)‖ ≤ 1 := by
  have hB : 0 < neutralBound hr := zero_lt_one.trans_le (one_le_neutralBound hr)
  have he := energyFilter_norm x η A e (inv_nonneg.mpr hB.le) hη
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact (mul_le_mul he (neutralOp_norm_le x hr A) (norm_nonneg _)
    (inv_nonneg.mpr hB.le)).trans_eq (inv_mul_cancel₀ hB.ne')

/-- A short time profile can satisfy the fixed contraction budget without
changing its time support or losing its nonzero Fourier value at zero. -/
theorem exists_normalized_time_profile {r τ : ℝ} (hr : 0 < r) (hτ : 0 < τ) :
    ∃ η : 𝓢(ℝ, ℂ), tsupport η ⊆ Icc (-τ) τ ∧ (𝓕 η : 𝓢(ℝ, ℂ)) 0 ≠ 0 ∧
      ∀ t, ‖(𝓕 η : 𝓢(ℝ, ℂ)) t‖ ≤ (neutralBound hr)⁻¹ := by
  obtain ⟨η, hSupp, hZero, hBound⟩ := exists_short_time_profile hτ
  let a := (neutralBound hr)⁻¹
  have ha : 0 < a := inv_pos.mpr (zero_lt_one.trans_le (one_le_neutralBound hr))
  refine ⟨(a : ℂ) • η, (tsupport_smul_subset_right (fun _ : ℝ => (a : ℂ)) _).trans hSupp, ?_, ?_⟩
  · simpa only [FourierTransform.fourier_smul, smul_apply, hZero,
      smul_eq_mul, mul_one, Complex.ofReal_ne_zero] using ha.ne'
  · intro t
    rw [FourierTransform.fourier_smul, smul_apply, smul_eq_mul, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg ha.le]
    exact (mul_le_mul_of_nonneg_left (hBound t) ha.le).trans_eq (mul_one a)

/-- A common body energy centre selects a large range of the same
filtered coherent superpositions. Each graph belongs to the original
joint charge resolution. The one penalty is fixed before the dimension,
body scale and energy-support width. -/
theorem exists_kinetic_range {r : ℝ} (hr : 0 < r) (η : 𝓢(ℝ, ℂ))
    (hη : (𝓕 η : 𝓢(ℝ, ℂ)) 0 ≠ 0)
    (hNorm : ∀ t, ‖(𝓕 η : 𝓢(ℝ, ℂ)) t‖ ≤ (neutralBound hr)⁻¹)
    {b M₀ : ℝ} (hb : 0 < b) (hM₀ : 0 ≤ M₀) :
    ∃ ε > 0, ∀ {ι : Type} [Fintype ι] [Nonempty ι] {A lo hi : ℝ},
      0 < A → lo ≤ hi → ∀ (W : EuclideanSpace ℂ ι →ₗᵢ[ℂ] x.H.E),
      let v i := W (EuclideanSpace.basisFun ι ℂ i)
      let mass := (Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖filtered x r A (v i)‖ ^ 2
      (∀ i, Supported x (filtered x r A (v i)) (fun _ k _ => BH.Body.energy c k ∈ Icc lo hi)) →
      0 < mass →
      (Fintype.card ι : ℝ)⁻¹ * (∑ i, ∑ j : Axis, ‖momentumRead x r A j (v i)‖ ^ 2) ≤ M₀ * mass →
      ∃ e ∈ Icc (lo - b / A) (hi + b / A),
        ∃ (E : Submodule ℂ (EuclideanSpace ℂ ι)) (S : Submodule ℂ x.H.E) (R : S ≃L[ℂ] E),
          let θ := (∫ t in Icc (-b) b, ‖(𝓕 η : 𝓢(ℝ, ℂ)) t‖ ^ 2) * mass /
            (8 * (A * (hi - lo) + 2 * b))
          θ * Fintype.card ι ≤ (Module.finrank ℂ S : ℝ) ∧
          ‖R.toContinuousLinearMap‖ ≤ (Real.sqrt θ)⁻¹ ∧
          ∀ w : S,
            let u := W (R w : EuclideanSpace ℂ ι)
            let D := energyRead x η A e (filtered x r A u)
            let P (j : Axis) := energyFilter x η A e (momentumRead x r A j u)
            energyFilter x η A e (filtered x r A u) = (w : x.H.E) ∧
            RotationSinglet x (w : x.H.E) ∧
            Graph (x.F.charge.mult (energyDeviation c A e)) (w : x.H.E) D ∧
            (∀ j, Graph (x.F.charge.mult (bodyMomentum A j ∘ momentumFrequency (c := c)))
              (w : x.H.E) (P j)) ∧
            ‖D‖ ^ 2 + ∑ j, ‖P j‖ ^ 2 ≤ ε⁻¹ * ‖w‖ ^ 2 := by
  obtain ⟨ε, hε, hCentre⟩ := exists_filtered_energy_centre x η hη hb hM₀
  refine ⟨ε, hε, ?_⟩
  intro ι instI instN A lo hi hA hWindow W v mass hw hmass hMom
  obtain ⟨e, he, htrace⟩ := hCentre hr hA hWindow v hw hmass hMom
  let F := ((energyFilter x η A e).comp (neutralOp x r A)).comp W.toContinuousLinearMap
  let D := ((energyRead x η A e).comp (neutralOp x r A)).comp W.toContinuousLinearMap
  let P := (momentumGraphs x r η A e).comp W.toContinuousLinearMap
  have hF : ‖F‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    simpa only [F, ContinuousLinearMap.comp_apply, one_mul,
      LinearIsometry.coe_toContinuousLinearMap, W.norm_map] using
      ((energyFilter x η A e).comp (neutralOp x r A)).le_of_opNorm_le
        (kineticFilter_norm x hr η hNorm A e) (W u)
  let len := A * (hi - lo) + 2 * b
  have hlen : 0 < len := add_pos_of_nonneg_of_pos
    (mul_nonneg hA.le (sub_nonneg.mpr hWindow)) (by positivity)
  have hcore := schwartzSquare_core_pos (𝓕 η : 𝓢(ℝ, ℂ)) (t := 0) ⟨neg_lt_zero.mpr hb, hb⟩ hη
  let θ := (∫ t in Icc (-b) b, ‖(𝓕 η : 𝓢(ℝ, ℂ)) t‖ ^ 2) * mass / (8 * len)
  have hθ : 0 < θ := div_pos (mul_pos hcore hmass) (by positivity)
  have hTrace : 2 * θ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i,
      (‖F (EuclideanSpace.basisFun ι ℂ i)‖ ^ 2 - ε * (‖D (EuclideanSpace.basisFun ι ℂ i)‖ ^ 2 +
        ‖P (EuclideanSpace.basisFun ι ℂ i)‖ ^ 2)) := by
    simp only [F, D, P, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      neutralOp_apply, momentumGraphs_norm_sq]
    change 2 * θ ≤ filteredKineticTrace x r η A ε e v
    have hDouble : 2 * θ = (∫ t in Icc (-b) b, ‖(𝓕 η : 𝓢(ℝ, ℂ)) t‖ ^ 2) * mass / (4 * len) := by
      dsimp only [θ]
      ring_nf
    exact hDouble.le.trans htrace.le
  obtain ⟨E, S, R, hRank, hRange, hInverse, hRead⟩ :=
    kineticForm_retains_of_average (EuclideanSpace.basisFun ι ℂ) F D P hF hε hθ hTrace
  refine ⟨e, he, E, S, R, ?_, hInverse, ?_⟩
  · rwa [← Module.finrank_eq_card_basis (EuclideanSpace.basisFun ι ℂ).toBasis]
  · intro w u De Pe
    have heq : energyFilter x η A e (filtered x r A u) = (w : x.H.E) := hRange w
    refine ⟨heq, ?_, ?_, ?_, ?_⟩
    · rw [← heq]
      exact energyFilter_singlet x η A e (filtered_singlet x hr A u)
    · rw [← heq]
      exact energyFilter_energy_graph x η A e (filtered x r A u)
    · intro j
      rw [← heq]
      exact energyFilter_momentum_graph x hr η A e j u
    · simpa only [D, P, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        neutralOp_apply, momentumGraphs_norm_sq] using hRead w

end QG.Scalar.Binding.PressureFillingKineticRange
