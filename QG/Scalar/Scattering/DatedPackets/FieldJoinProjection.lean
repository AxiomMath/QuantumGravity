import QG.Scalar.Scattering.DatedPackets.FieldJoinRule
import QG.Scalar.Scattering.DatedPackets.FieldWindowJoin
import QG.Scalar.Scattering.DatedPackets.FieldWindowFlight
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedEvents

/-! The clipped join rule passes through the exact physical shell projection. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition Fields
open private Rotation rotationHaar from QG.Scalar.Fields.Occupation.Frames
open private wickVertexDyadic_rotation_integrable wickVertexDyadic_signConjugate
  wickVertexDyadic_mateConjugate from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicSymmetry
open private countSpectralPhase countConjugation countAverage_integrable from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountAverage

variable {H : Hilbert} {c : Constants} {x : Realized c} {S : Sectors x.H} {D : ℝ}

private def fieldJoinProjection_errorL (S : Sectors H) (R : ℕ) (u v : H.E) :
    Op H →ₗ[ℂ] H.E where
  toFun A := fieldJoinError S R A u v
  map_add' A B := by
    simp only [fieldJoinError, add_apply, map_add]
    abel
  map_smul' a A := by simp only [fieldJoinError, RingHom.id_apply, smul_apply, map_smul, smul_sub]

private def fieldJoinProjection_testL (S : Sectors H) (R : ℕ) (u v z : H.E) :
    Op H →ₗ[ℂ] ℂ :=
  (innerSL ℂ z).toLinearMap.comp (fieldJoinProjection_errorL S R u v)

theorem FieldJoinRule.add {A B : Op x.H} (hA : FieldJoinRule x S D A) (hB : FieldJoinRule x S D B) :
    FieldJoinRule x S D (A+B) := by
  intro r s R h u v z hu hv hU hV hUV hZ hBdd
  have ha := hA r s R h u v z hu hv hU hV hUV hZ hBdd
  have hb := hB r s R h u v z hu hv hU hV hUV hZ hBdd
  let L (t : ℝ) := fieldJoinProjection_testL S R (u t) (v t) (z t)
  change Tendsto (fun t => L t A) (cocompact ℝ) (𝓝 0) at ha
  change Tendsto (fun t => L t B) (cocompact ℝ) (𝓝 0) at hb
  change Tendsto (fun t => L t (A+B)) (cocompact ℝ) (𝓝 0)
  simpa only [map_add, add_zero] using ha.add hb

theorem FieldJoinRule.sub {A B : Op x.H} (hA : FieldJoinRule x S D A) (hB : FieldJoinRule x S D B) :
    FieldJoinRule x S D (A-B) := by
  intro r s R h u v z hu hv hU hV hUV hZ hBdd
  have ha := hA r s R h u v z hu hv hU hV hUV hZ hBdd
  have hb := hB r s R h u v z hu hv hU hV hUV hZ hBdd
  let L (t : ℝ) := fieldJoinProjection_testL S R (u t) (v t) (z t)
  change Tendsto (fun t => L t A) (cocompact ℝ) (𝓝 0) at ha
  change Tendsto (fun t => L t B) (cocompact ℝ) (𝓝 0) at hb
  change Tendsto (fun t => L t (A-B)) (cocompact ℝ) (𝓝 0)
  simpa only [map_sub, sub_zero] using ha.sub hb

theorem FieldJoinRule.smul {A : Op x.H} (hA : FieldJoinRule x S D A) (a : ℂ) :
    FieldJoinRule x S D (a • A) := by
  intro r s R h u v z hu hv hU hV hUV hZ hBdd
  have ha := hA r s R h u v z hu hv hU hV hUV hZ hBdd
  let L (t : ℝ) := fieldJoinProjection_testL S R (u t) (v t) (z t)
  change Tendsto (fun t => L t A) (cocompact ℝ) (𝓝 0) at ha
  change Tendsto (fun t => L t (a • A)) (cocompact ℝ) (𝓝 0)
  have hh : Tendsto (fun _ : ℝ => a) (cocompact ℝ) (𝓝 a) := tendsto_const_nhds
  simpa only [map_smul, smul_zero] using hh.smul ha

/-- The scalar join rule is closed under finite sums of bounded generators. -/
theorem FieldJoinRule.sum {ι : Type*} (I : Finset ι) (A : ι → Op x.H)
    (hA : ∀ i ∈ I, FieldJoinRule x S D (A i)) :
    FieldJoinRule x S D (∑ i ∈ I, A i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    intro r s R _ u v z _ _ _ _ _ _ _
    change Tendsto (fun t => fieldJoinProjection_testL S R (u t) (v t) (z t) 0) (cocompact ℝ) (𝓝 0)
    simp only [map_zero]
    exact tendsto_const_nhds
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact (hA i (Finset.mem_insert_self _ _)).add (ih fun j hj => hA j (Finset.mem_insert_of_mem hj))

private theorem fieldJoinProjection_transform (T : x.H.E → x.H.E) (τ : ℝ → ℝ)
    (hFlight : ∀ t v, T (fieldFlight x (τ t) v) = fieldFlight x t (T v))
    (hJoin : ∀ r s u v, T (fieldJoin S r s (orderedPure u v)) =
      fieldJoin S r s (orderedPure (T u) (T v)))
    (hLow : ∀ r v, v ∈ orderedLow S r → T v ∈ orderedLow S r)
    {r : ℕ} {u : ℝ → x.H.E} (hu : FieldFlightProduct x S r u) :
    FieldFlightProduct x S r (fun t => T (u (τ t))) := by
  induction hu with
  | flight v hv =>
    simp only [hFlight]
    exact .flight (T v) (hLow _ v hv)
  | @join r s u v _ _ ihu ihv =>
    simp only [hJoin]
    exact .join ihu ihv

private theorem fieldJoinProjection_conjugate {σ σ' : ℂ →+* ℂ}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (T : x.H.E ≃ₛₗᵢ[σ] x.H.E) (q : ℂ →+* ℂ) (hq : Continuous q)
    (hInner : ∀ u v, ⟪u, v⟫_ℂ = q ⟪T u, T v⟫_ℂ)
    (hF : x.F = S.fock c.hbar) {A B : Op x.H} (hA : FieldJoinRule x S D A)
    (hT : ∀ v, T (B v) = A (T v)) (τ : ℝ → ℝ)
    (hτ : Function.Involutive τ) (hProper : Tendsto τ (cocompact ℝ) (cocompact ℝ))
    (hFlight : ∀ t v, T (fieldFlight x (τ t) v) = fieldFlight x t (T v))
    (hJoin : ∀ r s u v, T (fieldJoin S r s (orderedPure u v)) =
      fieldJoin S r s (orderedPure (T u) (T v)))
    (hSupport : (∀ r v, v ∈ orderedLow S r → T v ∈ orderedLow S r) ∧
      ∀ E v, (S.fock c.hbar).energy.P (Iic E) v = v →
        (S.fock c.hbar).energy.P (Iic E) (T v) = T v) :
    FieldJoinRule x S D B := by
  intro r s R h u v z hu hv hU hV hUV hZ hBdd
  let a (t : ℝ) := T (u (τ t))
  let b (t : ℝ) := T (v (τ t))
  let d (t : ℝ) := T (z (τ t))
  let P := x.F.energy.P (Iic D)
  have hAttach (u v : x.H.E) : T (fieldAttach S R u v) = fieldAttach S R (T u) (T v) := by
    simp only [fieldAttach_apply, hJoin]
  have hClip (v : x.H.E) (hv : P v = v) : P (T v) = T v := by
    simpa only [P, hF] using hSupport.2 D v (by simpa only [P, hF] using hv)
  have hTest : ∃ C : ℝ, ∀ t, ‖d t‖ ≤ C := by
    obtain ⟨C, hC⟩ := hBdd
    exact ⟨C, fun t => by simpa only [d, T.norm_map] using hC (τ t)⟩
  have hAB (t : ℝ) : P (fieldAttach S R (b t) (a t)) = fieldAttach S R (b t) (a t) := by
    dsimp only [a, b]
    rw [← hAttach]
    exact hClip _ (hUV (τ t))
  have hBase := hA r s R h a b d
    (fieldJoinProjection_transform T τ hFlight hJoin hSupport.1 hu)
    (fieldJoinProjection_transform T τ hFlight hJoin hSupport.1 hv)
    (fun t => hClip _ (hU (τ t))) (fun t => hClip _ (hV (τ t))) hAB
    (fun t => hClip _ (hZ (τ t))) hTest
  have hError (v u : x.H.E) :
      T (fieldJoinError S R B v u) = fieldJoinError S R A (T v) (T u) := by
    simp only [fieldJoinError, map_sub, hT, hAttach]
  have hLim := (hq.continuousAt.tendsto.comp hBase).comp hProper
  rw [map_zero] at hLim
  refine hLim.congr fun t => ?_
  simp only [Function.comp_apply, a, b, d, hτ t, ← hError, ← hInner]

private theorem fieldJoinProjection_unitary (T : Unitary x.H x.H)
    (hF : x.F = S.fock c.hbar) {A B : Op x.H} (hA : FieldJoinRule x S D A)
    (hT : ∀ v, T (B v) = A (T v))
    (hFlight : ∀ t v, T (fieldFlight x t v) = fieldFlight x t (T v))
    (hJoin : ∀ r s u v, T (fieldJoin S r s (orderedPure u v)) =
      fieldJoin S r s (orderedPure (T u) (T v)))
    (hSupport : (∀ r v, v ∈ orderedLow S r → T v ∈ orderedLow S r) ∧
      ∀ E v, (S.fock c.hbar).energy.P (Iic E) v = v →
        (S.fock c.hbar).energy.P (Iic E) (T v) = T v) :
    FieldJoinRule x S D B :=
  fieldJoinProjection_conjugate T (RingHom.id ℂ) continuous_id
    (fun u v => (T.inner_map_map u v).symm) hF hA hT id
    (fun _ => rfl) tendsto_id hFlight hJoin hSupport

private theorem fieldJoinProjection_test_bound (S : Sectors H) (R : ℕ)
    (A : Op H) (u v z : H.E) :
    ‖⟪z, fieldJoinError S R A u v⟫_ℂ‖ ≤
      3 * ‖fieldJoin S R R‖ * (‖v‖ * ‖u‖) * ‖A‖ * ‖z‖ := by
  let K := ‖fieldJoin S R R‖ * (‖v‖ * ‖u‖) * ‖A‖
  have h₁ : ‖A (fieldAttach S R v u)‖ ≤ K :=
    (A.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (fieldAttach_bound S R v u) (norm_nonneg _)).trans_eq
      (mul_comm _ _))
  have h₂ : ‖fieldAttach S R v (A u)‖ ≤ K := by
    refine (fieldAttach_bound S R v (A u)).trans ?_
    calc
      _ ≤ ‖fieldJoin S R R‖ * (‖v‖ * (‖A‖ * ‖u‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _))
          (norm_nonneg (fieldJoin S R R))
      _ = K := by dsimp only [K]; ring
  have h₃ : ‖fieldAttach S R u (A v)‖ ≤ K := by
    refine (fieldAttach_bound S R u (A v)).trans ?_
    calc
      _ ≤ ‖fieldJoin S R R‖ * (‖u‖ * (‖A‖ * ‖v‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _))
          (norm_nonneg (fieldJoin S R R))
      _ = K := by dsimp only [K]; ring
  have hE : ‖fieldJoinError S R A u v‖ ≤ 3*K := by
    unfold fieldJoinError
    have hSub := norm_sub_le (A (fieldAttach S R v u)) (fieldAttach S R v (A u))
    exact (norm_sub_le ..).trans (by linarith only [h₁, h₂, h₃, hSub])
  exact (norm_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left hE (norm_nonneg _)).trans_eq (by dsimp only [K]; ring))

private theorem fieldJoinProjection_average {ι : Type*} [MeasurableSpace ι] (μ : Measure ι)
    (A : Op x.H) (B : ι → Op x.H) (b : ι → ℝ)
    (hB : ∀ i, FieldJoinRule x S D (B i)) (hInt : ∀ v, Integrable (fun i => B i v) μ)
    (hb : Integrable b μ) (hBound : ∀ i, ‖B i‖ ≤ b i)
    (hA : ∀ v, A v = ∫ i, B i v ∂μ) : FieldJoinRule x S D A := by
  intro r s R h u v z hu hv hU hV hUV hZ hBdd
  obtain ⟨U, hBu⟩ := hu.bounded
  obtain ⟨V, hBv⟩ := hv.bounded
  obtain ⟨Z, hBz⟩ := hBdd
  have hU₀ : 0 ≤ U := (norm_nonneg _).trans (hBu 0)
  have hV₀ : 0 ≤ V := (norm_nonneg _).trans (hBv 0)
  have hZ₀ : 0 ≤ Z := (norm_nonneg _).trans (hBz 0)
  let L (t : ℝ) (i : ι) := fieldJoinError S R (B i) (u t) (v t)
  let F (t : ℝ) (i : ι) := ⟪z t, L t i⟫_ℂ
  let C := 3 * ‖fieldJoin S R R‖ * (V * U) * Z
  have hScalar (t : ℝ) :
      Integrable (F t) μ ∧ ⟪z t, fieldJoinError S R A (u t) (v t)⟫_ℂ = ∫ i, F t i ∂μ := by
    let J := fieldAttach S R (v t)
    let K := fieldAttach S R (u t)
    have h₁ := hInt (J (u t))
    have h₂ := J.integrable_comp (hInt (u t))
    have h₃ := K.integrable_comp (hInt (v t))
    have hL : Integrable (L t) μ := (h₁.sub h₂).sub h₃
    refine ⟨hL.const_inner (z t), ?_⟩
    have hi : (∫ i, F t i ∂μ) = ⟪z t, ∫ i, L t i ∂μ⟫_ℂ := integral_inner hL (z t)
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
        (ae_of_all _ fun i => hB i r s R h u v z hu hv hU hV hUV hZ ⟨Z, hBz⟩)
  exact hLim.congr fun t => (hScalar t).2.symm

private theorem fieldJoinProjection_pull_norm (U : Unitary H H) (A : Op H) :
    ‖pullOp U A‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  change ‖U.symm (A (U v))‖ ≤ ‖A‖ * ‖v‖
  simpa only [LinearIsometryEquiv.norm_map] using A.le_opNorm (U v)

private theorem fieldJoinProjection_Haar (hF : x.F = S.fock c.hbar) {A : Op x.H}
    (hA : FieldJoinRule x S D A) :
    FieldJoinRule x S D (wickVertexDyadic_rotationAverage (wickVertexDyadic_physicalRotation S)
      (wickVertexDyadic_physicalRotation_continuous S) (wickVertexDyadic_physicalRotation_inv_continuous S) A) := by
  let V := wickVertexDyadic_physicalRotation S
  let B (g : Rotation) := pullOp (V g).symm A
  have hOrbit (g : Rotation) (u : x.H.E) : B g u = wickVertexDyadic_rotationOrbit V A u g := rfl
  have hB (g : Rotation) : FieldJoinRule x S D (B g) := by
    apply fieldJoinProjection_unitary (V g).symm hF hA
    · intro v
      rw [hOrbit]
      exact (V g).symm_apply_apply _
    · intro t v
      simpa only [V, wickVertexDyadic_physicalRotation_symm] using
        (fieldWindowFlight_rotation S hF t g⁻¹ v).symm
    · intro r s u v
      simpa only [V, wickVertexDyadic_physicalRotation_symm] using
        fieldWindowJoin_rotation S g⁻¹ r s u v
    · simpa only [V, wickVertexDyadic_physicalRotation_symm] using
        fieldWindowJoin_rotation_support S c.hbar g⁻¹
  refine fieldJoinProjection_average rotationHaar _ B (fun _ => ‖A‖) hB ?_ (integrable_const _) ?_ ?_
  · intro v
    simpa only [hOrbit] using wickVertexDyadic_rotation_integrable V
      (wickVertexDyadic_physicalRotation_continuous S) (wickVertexDyadic_physicalRotation_inv_continuous S) A v
  · exact fun g => fieldJoinProjection_pull_norm (V g).symm A
  · exact fun v => rfl

private theorem fieldJoinProjection_sign (hF : x.F = S.fock c.hbar) {A : Op x.H}
    (hA : FieldJoinRule x S D A) : FieldJoinRule x S D (wickVertexDyadic_signConjugate S A) :=
  fieldJoinProjection_unitary S.sign hF hA (fun v => S.sign_sq (A (S.sign v)))
    (fun t v => (fieldWindowFlight_sign S hF t v).symm)
    (fieldWindowJoin_sign S) (fieldWindowJoin_sign_support S c.hbar)

private theorem fieldJoinProjection_mate (hF : x.F = S.fock c.hbar) {A : Op x.H}
    (hA : FieldJoinRule x S D A) : FieldJoinRule x S D (wickVertexDyadic_mateConjugate S A) :=
  fieldJoinProjection_conjugate S.mateEquiv (starRingEnd ℂ) continuous_star
    (fun u v => by change _ = conj ⟪S.mate u, S.mate v⟫_ℂ; rw [S.anti, Complex.conj_conj])
    hF hA (fun v => S.mate_sq (A (S.mate v))) (fun t => -t) neg_neg
    (Homeomorph.neg ℝ).isClosedEmbedding.tendsto_cocompact
    (fun t v => (fieldWindowFlight_mate S hF t v).symm)
    (fieldWindowJoin_mate S) (fieldWindowJoin_mate_support S c.hbar)

private theorem fieldJoinProjection_countAverage (hF : x.F = S.fock c.hbar) {A : Op x.H}
    (hA : FieldJoinRule x S D A) (E : Spectrum x.H)
    (hE : E = (S.fock c.hbar).energy ∨ E = (relativeEntry_countSquareEnergy c.hbar).spectral S)
    (w : ℝ) {ψ : ℝ → ℂ} (hψ : Integrable ψ) :
    FieldJoinRule x S D (relativeEntry_countAverage E w A hψ) := by
  let U (a : ℝ) := countSpectralPhase E (-a/w)
  let B (a : ℝ) := pullOp (U a) A
  have hB (a : ℝ) : FieldJoinRule x S D (B a) := by
    exact fieldJoinProjection_unitary (U a) hF hA (fun v => (U a).apply_symm_apply _)
      (fun t v => (fieldWindowFlight_phase S hF E hE (-a/w) t v).symm)
      (fieldWindowJoin_phase S c.hbar E hE (-a/w))
      (fieldWindowJoin_phase_support S c.hbar E hE (-a/w))
  have hOrbit (a : ℝ) (v : x.H.E) : B a v = countConjugation E w A v a := by
    change E.bounded (star (wave (-a/w))) (A (E.bounded (wave (-a/w)) v)) =
      E.bounded (wave (a/w)) (A (E.bounded (wave (-a/w)) v))
    rw [← waveNeg, neg_div, neg_neg]
  let F (a : ℝ) := ψ a • B a
  refine fieldJoinProjection_average volume _ F (fun a => ‖ψ a‖ * ‖A‖)
    (fun a => (hB a).smul (ψ a)) ?_ (hψ.norm.mul_const _) ?_ ?_
  · intro v
    simpa only [F, smul_apply, hOrbit] using countAverage_integrable E w A hψ v
  · intro a
    change ‖ψ a • B a‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (fieldJoinProjection_pull_norm (U a) A) (norm_nonneg _)
  · intro v
    simp only [F, smul_apply, hOrbit, relativeEntry_countAverage_apply, countConjugation]
    rfl

/-- The join rule holds after normalized Haar conjugation, scalar-even
and mate-odd projection, and the two ordered spectral averages. -/
theorem FieldJoinRule.projectedShell (hF : x.F = S.fock c.hbar)
    {A : Op x.H} (h : FieldJoinRule x S D A) (wE wSq : ℝ) :
    FieldJoinRule x S D (wickVertexDyadic_projectedShell S c.hbar wE wSq A) := by
  have hR := fieldJoinProjection_Haar hF h
  have hEven := (hR.add (fieldJoinProjection_sign hF hR)).smul (2⁻¹ : ℂ)
  have hOdd := (hEven.sub (fieldJoinProjection_mate hF hEven)).smul (2⁻¹ : ℂ)
  exact fieldJoinProjection_countAverage hF
    (fieldJoinProjection_countAverage hF hOdd _ (Or.inl rfl) wE wickVertexPlateauWindow_integrable)
    _ (Or.inr rfl) wSq wickVertexPlateauWindow_integrable

end QG.Scalar.Scattering
