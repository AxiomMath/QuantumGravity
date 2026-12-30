import QG.Scalar.Integration.SlowRows.RegisteredSlowJoin
import QG.Scalar.Scattering.DatedPackets.FieldJoinProjection

/-! The count-window join rule passes through linear combinations and
dominated operator averages. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Scattering
open private fieldJoinProjection_testL fieldJoinProjection_test_bound
  from QG.Scalar.Scattering.DatedPackets.FieldJoinProjection

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {L : ℕ}

/-- Addition retains both count windows and the full class of bounded tests. -/
theorem SlowJoinRule.add {A B : Op x.H} (hA : SlowJoinRule x S L A)
    (hB : SlowJoinRule x S L B) : SlowJoinRule x S L (A + B) := by
  intro r s R hWindow hReserve u v z hu hv hBdd
  have ha := hA r s R hWindow hReserve u v z hu hv hBdd
  have hb := hB r s R hWindow hReserve u v z hu hv hBdd
  let test (t : ℝ) := fieldJoinProjection_testL S R (u t) (v t) (z t)
  change Tendsto (fun t => test t A) (cocompact ℝ) (𝓝 0) at ha
  change Tendsto (fun t => test t B) (cocompact ℝ) (𝓝 0) at hb
  change Tendsto (fun t => test t (A + B)) (cocompact ℝ) (𝓝 0)
  simpa only [map_add, add_zero] using ha.add hb

/-- Multiplication by any complex scalar retains the count-window join rule. -/
theorem SlowJoinRule.smul {A : Op x.H} (hA : SlowJoinRule x S L A) (a : ℂ) :
    SlowJoinRule x S L (a • A) := by
  intro r s R hWindow hReserve u v z hu hv hBdd
  have ha := hA r s R hWindow hReserve u v z hu hv hBdd
  let test (t : ℝ) := fieldJoinProjection_testL S R (u t) (v t) (z t)
  change Tendsto (fun t => test t A) (cocompact ℝ) (𝓝 0) at ha
  change Tendsto (fun t => test t (a • A)) (cocompact ℝ) (𝓝 0)
  simpa only [map_smul, smul_zero] using ha.const_smul a

private theorem slowJoin_average {ι : Type*} [MeasurableSpace ι] (μ : Measure ι)
    (A : Op x.H) (B : ι → Op x.H) (b : ι → ℝ)
    (hB : ∀ i, SlowJoinRule x S L (B i)) (hInt : ∀ v, Integrable (fun i => B i v) μ)
    (hb : Integrable b μ) (hBound : ∀ i, ‖B i‖ ≤ b i)
    (hA : ∀ v, A v = ∫ i, B i v ∂μ) : SlowJoinRule x S L A := by
  intro r s R hWindow hReserve u v z hu hv hBdd
  obtain ⟨U, hBu⟩ := hu.bounded
  obtain ⟨V, hBv⟩ := hv.bounded
  obtain ⟨Z, hBz⟩ := hBdd
  have hU₀ : 0 ≤ U := (norm_nonneg _).trans (hBu 0)
  have hV₀ : 0 ≤ V := (norm_nonneg _).trans (hBv 0)
  have hZ₀ : 0 ≤ Z := (norm_nonneg _).trans (hBz 0)
  let e (t : ℝ) (i : ι) := fieldJoinError S R (B i) (u t) (v t)
  let F (t : ℝ) (i : ι) := ⟪z t, e t i⟫_ℂ
  let C := 3 * ‖fieldJoin S R R‖ * (V * U) * Z
  have hScalar (t : ℝ) :
      Integrable (F t) μ ∧ ⟪z t, fieldJoinError S R A (u t) (v t)⟫_ℂ = ∫ i, F t i ∂μ := by
    let J := fieldAttach S R (v t)
    let K := fieldAttach S R (u t)
    have h₁ := hInt (J (u t))
    have h₂ := J.integrable_comp (hInt (u t))
    have h₃ := K.integrable_comp (hInt (v t))
    have hL : Integrable (e t) μ := (h₁.sub h₂).sub h₃
    refine ⟨hL.const_inner (z t), ?_⟩
    have hi : (∫ i, F t i ∂μ) = ⟪z t, ∫ i, e t i ∂μ⟫_ℂ := integral_inner hL (z t)
    rw [hi]
    congr 1
    change A (J (u t)) - J (A (u t)) - K (A (v t)) =
      ∫ i, (B i (J (u t)) - J (B i (u t)) - K (B i (v t))) ∂μ
    have hSplit :
        (∫ i, (B i (J (u t)) - J (B i (u t)) - K (B i (v t))) ∂μ) =
          (∫ i, B i (J (u t)) ∂μ) - (∫ i, J (B i (u t)) ∂μ) - (∫ i, K (B i (v t)) ∂μ) :=
      (integral_sub (h₁.sub h₂) h₃).trans
        (congrArg (· - (∫ i, K (B i (v t)) ∂μ)) (integral_sub h₁ h₂))
    have hJ : (∫ i, J (B i (u t)) ∂μ) = J (∫ i, B i (u t) ∂μ) :=
      (J.restrictScalars ℝ).integral_comp_comm (hInt (u t))
    have hK : (∫ i, K (B i (v t)) ∂μ) = K (∫ i, B i (v t) ∂μ) :=
      (K.restrictScalars ℝ).integral_comp_comm (hInt (v t))
    simp only [hSplit, hJ, hK, ← hA]
  have hDom (t : ℝ) (i : ι) : ‖F t i‖ ≤ b i * C := by
    have hBi : 0 ≤ b i := (norm_nonneg _).trans (hBound i)
    have hUV' : ‖v t‖ * ‖u t‖ ≤ V * U :=
      mul_le_mul (hBv t) (hBu t) (norm_nonneg _) hV₀
    calc
      _ ≤ 3 * ‖fieldJoin S R R‖ * (‖v t‖ * ‖u t‖) * ‖B i‖ * ‖z t‖ :=
        fieldJoinProjection_test_bound S R (B i) (u t) (v t) (z t)
      _ ≤ 3 * ‖fieldJoin S R R‖ * (V * U) * b i * Z := by
        gcongr
        · exact hBound i
        · exact hBz t
      _ = _ := by dsimp only [C]; ring
  let : (cocompact ℝ).IsCountablyGenerated := by
    rw [cocompact_eq_atBot_atTop]
    infer_instance
  have hLim : Tendsto (fun t => ∫ i, F t i ∂μ) (cocompact ℝ) (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_filter_of_dominated_convergence (F := F) (f := fun _ => (0 : ℂ))
        (fun i => b i * C) (Eventually.of_forall fun t => (hScalar t).1.aestronglyMeasurable)
        (Eventually.of_forall fun t => ae_of_all _ (hDom t)) (hb.mul_const C)
        (ae_of_all _ fun i => hB i r s R hWindow hReserve u v z hu hv ⟨Z, hBz⟩)
  exact hLim.congr fun t => (hScalar t).2.symm

end QG.Scalar.Integration.RegisteredSplitting
