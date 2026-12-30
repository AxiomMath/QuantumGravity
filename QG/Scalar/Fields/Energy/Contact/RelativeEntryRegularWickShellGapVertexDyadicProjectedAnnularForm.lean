import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicAnnularWeight
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicAnnularShellForm
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedAdjoint

/-! The physical projections preserve the two shell half-count weights. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Classical ContDiff ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

open private Rotation rotationHaar from QG.Scalar.Fields.Occupation.Frames
open private wickVertexDyadic_rotation_integrable wickVertexDyadic_signConjugate
  wickVertexDyadic_mateConjugate from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicSymmetry
open private countSpectralPhase countConjugation countAverage_integrable from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountAverage
open private wickVertexDyadic_spectralPhase_inverse from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedAdjoint

private theorem wickVertexDyadic_symmetry_halfCount {H : Hilbert} (S : Sectors H)
    (T B : Op H) {K : ℝ}
    (hT : ∀ u v : H.E, ‖⟪u, T v⟫_ℂ‖ ≤ K * (‖B u‖ * ‖B v‖))
    (hRot : ∀ g u, ‖B ((wickVertexDyadic_physicalRotation S g).symm u)‖ = ‖B u‖)
    (hSign : ∀ u, ‖B (S.sign u)‖ = ‖B u‖) (hMate : ∀ u, ‖B (S.mate u)‖ = ‖B u‖)
    (u v : H.E) : ‖⟪u, wickVertexDyadic_physicalSymmetry S T v⟫_ℂ‖ ≤ K * (‖B u‖ * ‖B v‖) := by
  let V := wickVertexDyadic_physicalRotation S
  let A := wickVertexDyadic_rotationAverage V (wickVertexDyadic_physicalRotation_continuous S)
    (wickVertexDyadic_physicalRotation_inv_continuous S) T
  let F := (2⁻¹ : ℂ) • (A + wickVertexDyadic_signConjugate S A)
  have hA (x y : H.E) : ‖⟪x, A y⟫_ℂ‖ ≤ K * (‖B x‖ * ‖B y‖) := by
    change ‖⟪x, ∫ g, wickVertexDyadic_rotationOrbit V T y g ∂rotationHaar⟫_ℂ‖ ≤ _
    have hInt := wickVertexDyadic_rotation_integrable V (wickVertexDyadic_physicalRotation_continuous S)
      (wickVertexDyadic_physicalRotation_inv_continuous S) T y
    rw [← integral_inner hInt]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_ae ((innerSL ℂ x).integrable_comp hInt).norm
      (integrable_const (K * (‖B x‖ * ‖B y‖))) (ae_of_all _ fun g => ?_)).trans_eq (by simp)
    change ‖⟪x, V g (T ((V g).symm y))⟫_ℂ‖ ≤ _
    have he : ⟪x, V g (T ((V g).symm y))⟫_ℂ = ⟪(V g).symm x, T ((V g).symm y)⟫_ℂ := by
      simpa only [(V g).apply_symm_apply] using
        (V g).inner_map_map ((V g).symm x) (T ((V g).symm y))
    rw [he]
    change ∀ g x, ‖B ((V g).symm x)‖ = ‖B x‖ at hRot
    simpa only [hRot] using hT ((V g).symm x) ((V g).symm y)
  have hF (x y : H.E) : ‖⟪x, F y⟫_ℂ‖ ≤ K * (‖B x‖ * ‖B y‖) := by
    change ‖⟪x, (2⁻¹ : ℂ) • (A y + S.sign (A (S.sign y)))⟫_ℂ‖ ≤ _
    have he : ⟪x, S.sign (A (S.sign y))⟫_ℂ = ⟪S.sign x, A (S.sign y)⟫_ℂ := by
      rw [← S.sign.inner_map_map, S.sign_sq]
    rw [inner_smul_right, inner_add_right, he, norm_mul, show ‖(2⁻¹ : ℂ)‖ = 2⁻¹ by norm_num [norm_inv]]
    have hSignBound := hA (S.sign x) (S.sign y)
    rw [hSign, hSign] at hSignBound
    linarith [mul_le_mul_of_nonneg_left (norm_add_le ⟪x, A y⟫_ℂ ⟪S.sign x, A (S.sign y)⟫_ℂ)
      (show 0 ≤ (2 : ℝ)⁻¹ by norm_num), hA x y]
  change ‖⟪u, (2⁻¹ : ℂ) • (F v - S.mate (F (S.mate v)))⟫_ℂ‖ ≤ _
  have he : ⟪u, S.mate (F (S.mate v))⟫_ℂ = conj ⟪S.mate u, F (S.mate v)⟫_ℂ := by
    simpa only [S.mate_sq u] using S.anti (S.mate u) (F (S.mate v))
  rw [inner_smul_right, inner_sub_right, he, norm_mul, show ‖(2⁻¹ : ℂ)‖ = 2⁻¹ by norm_num [norm_inv]]
  have hMateBound := hF (S.mate u) (S.mate v)
  rw [hMate, hMate] at hMateBound
  have hSub := norm_sub_le ⟪u, F v⟫_ℂ (conj ⟪S.mate u, F (S.mate v)⟫_ℂ)
  rw [Complex.norm_conj] at hSub
  linarith [mul_le_mul_of_nonneg_left hSub (show 0 ≤ (2 : ℝ)⁻¹ by norm_num), hF u v]

private theorem wickVertexDyadic_countAverage_halfCount {H : Hilbert} (E : Spectrum H)
    (w : ℝ) (T B : Op H) {K : ℝ} {ψ : ℝ → ℂ} (hψ : Integrable ψ)
    (hT : ∀ u v : H.E, ‖⟪u, T v⟫_ℂ‖ ≤ K * (‖B u‖ * ‖B v‖))
    (hPhase : ∀ t u, ‖B (E.bounded (wave t) u)‖ = ‖B u‖) (u v : H.E) :
    ‖⟪u, relativeEntry_countAverage E w T hψ v⟫_ℂ‖ ≤
      ((∫ t, ‖ψ t‖) * K) * (‖B u‖ * ‖B v‖) := by
  rw [relativeEntry_countAverage_apply]
  change ‖⟪u, ∫ t, ψ t • countConjugation E w T v t⟫_ℂ‖ ≤ _
  rw [← integral_inner (countAverage_integrable E w T hψ v)]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_ae ((innerSL ℂ u).integrable_comp (countAverage_integrable E w T hψ v)).norm
    (hψ.norm.mul_const (K * (‖B u‖ * ‖B v‖))) (ae_of_all _ fun t => ?_)).trans_eq ?_
  · let V := countSpectralPhase E (t/w)
    change ‖⟪u, ψ t • V (T (countSpectralPhase E (-t/w) v))⟫_ℂ‖ ≤ _
    have he : ⟪u, V (T (countSpectralPhase E (-t/w) v))⟫_ℂ =
        ⟪countSpectralPhase E (-t/w) u, T (countSpectralPhase E (-t/w) v)⟫_ℂ := by
      have hu : countSpectralPhase E (-t/w) u = V.symm u := by
        rw [show -t/w = -(t/w) by ring, wickVertexDyadic_spectralPhase_inverse]
      rw [hu]
      simpa only [V.apply_symm_apply] using
        V.inner_map_map (V.symm u) (T (countSpectralPhase E (-t/w) v))
    rw [inner_smul_right, norm_mul, he]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have h := hT (countSpectralPhase E (-t/w) u) (countSpectralPhase E (-t/w) v)
    change ‖⟪_, _⟫_ℂ‖ ≤ K * (‖B (E.bounded (wave (-t/w)) u)‖ * ‖B (E.bounded (wave (-t/w)) v)‖) at h
    simpa only [hPhase] using h
  · rw [integral_mul_const, mul_assoc]

/-- The literal signed Haar, parity, mate, and ordered spectral averages
carry the two physical active half-count weights with the same two
window L¹ costs as for the unweighted shell. -/
theorem wickVertexDyadic_projectedWindow_annularBound {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {s ℓ : ℝ}, 0 < s → 1 ≤ ℓ →
    ∀ (I : Finset (WickVertexShellCell N)),
      (∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ) →
    ∀ {H : Hilbert} (S : Sectors H) {D : ℝ}, 0 ≤ D →
    ∀ (cap : ℕ) (F : ℕ → ℝ), (∀ a, |F a| ≤ 1) → ∀ (U : Op H),
    (∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v) →
    ∀ wE wSq (u v : H.E),
      let ann := {k : Space3 | ‖k‖ ∈ Icc (1 / (24*s*ℓ)) (6/s)}
      let ha : MeasurableSet ann := measurableSet_Icc.preimage continuous_norm.measurable
      let Q := (S.fock c.hbar).energy.P (Iic D)
      let B (x : H.E) := Real.sqrt (wickVertexDyadic_annularMass S ha (Q x))
      ‖⟪u, wickVertexDyadic_projectedShell S c.hbar wE wSq (U + U.adjoint) v⟫_ℂ‖ ≤
        K * ℓ^120 * s⁻¹ * Real.sqrt ((cap : ℝ)+1) * (B u * B v) := by
  obtain ⟨K, hK, hBound⟩ := wickVertexDyadic_windowForm_annularBound C c R hρ hρ₀ hρ₁
  let W := ∫ t, ‖wickVertexPlateauWindow t‖
  have hW : 0 ≤ W := integral_nonneg fun _ => norm_nonneg _
  refine ⟨W^2 * (2*K), by positivity, ?_⟩
  intro s ℓ hs hℓ I hI H S D hD cap F hF U hU wE wSq u v ann ha Q B
  let e := c.hbar/(24*s*ℓ)
  have hPos : 0 < e := by have := c.quantum; unfold e; positivity
  have hAnn : ∀ k ∈ ann, e ≤ c.hbar * ‖k‖ := by
    intro k hk
    have h := hk.1
    change 1 / (24*s*ℓ) ≤ ‖k‖ at h
    rw [show e = c.hbar * (1 / (24*s*ℓ)) by unfold e; ring]
    exact mul_le_mul_of_nonneg_left h c.quantum.le
  let A := relativeEntry_countBandNumber ann ha
  let f := wickVertexDyadic_annularWeightSymbol (D/e)
  let P := (A.spectral S).bounded f
  let T := P.comp Q
  have hB (x : H.E) : ‖T x‖ = B x := wickVertexDyadic_annularWeight_norm S c.quantum.le hPos ha hAnn x
  have hPrice (x y : H.E) : ‖⟪x, U y⟫_ℂ‖ ≤ K * ℓ^120 * s⁻¹ * Real.sqrt ((cap : ℝ)+1) *
      (‖T x‖ * ‖T y‖) := by
    rw [hU, hB, hB]
    exact hBound hs hℓ I hI S hD cap F hF x y
  let k := K * ℓ^120 * s⁻¹ * Real.sqrt ((cap : ℝ)+1)
  have hSigned (x y : H.E) : ‖⟪x, (U + U.adjoint) y⟫_ℂ‖ ≤ (2*k) * (‖T x‖ * ‖T y‖) := by
    rw [add_apply, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
      ← inner_conj_symm (U x) y]
    have h := norm_add_le ⟪x, U y⟫_ℂ (conj ⟪y, U x⟫_ℂ)
    rw [Complex.norm_conj] at h
    exact h.trans ((add_le_add (hPrice x y) (hPrice y x)).trans_eq (by unfold k; ring))
  obtain ⟨hPR, hPS, hPM⟩ := wickVertexDyadic_realRadialMultiplier_commutes S A
    (wickVertexDyadic_annularWeightSymbol_borel (D/e)) (fun n x y h => by
      have hCount : A.value n x = A.value n y := by
        simp only [A, relativeEntry_countBandNumber]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : x i ∈ ann ↔ y i ∈ ann := by
          change ‖x i‖ ∈ Icc _ _ ↔ ‖y i‖ ∈ Icc _ _
          rw [h i]
        split_ifs <;> tauto
      rw [hCount])
  have hRadial (n : ℕ) (x y : Shell n) (h : ∀ i, ‖x i‖ = ‖y i‖) :
      (ShellObservable.charge c.hbar).value n x ∈ Prod.fst ⁻¹' Iic D ↔
      (ShellObservable.charge c.hbar).value n y ∈ Prod.fst ⁻¹' Iic D := by
    change (freeTotal c.hbar x).1 ≤ D ↔ (freeTotal c.hbar y).1 ≤ D
    simp only [freeTotal_time, h]
  obtain ⟨_, hQR, hQS, hQM⟩ := wickVertexDyadic_radialEvent_commutes S
    (ShellObservable.charge c.hbar) (measurable_fst measurableSet_Iic) hRadial
  change ∀ g x, P (wickVertexDyadic_physicalRotation S g x) = wickVertexDyadic_physicalRotation S g (P x) at hPR
  change ∀ x, P (S.sign x) = S.sign (P x) at hPS
  change ∀ x, P (S.mate x) = S.mate (P x) at hPM
  change ∀ g x, (wickVertexDyadic_physicalRotation S g).symm (Q x) =
    Q ((wickVertexDyadic_physicalRotation S g).symm x) at hQR
  change ∀ x, Q (S.sign x) = S.sign (Q x) at hQS
  change ∀ x, Q (S.mate x) = S.mate (Q x) at hQM
  have hRot (g : Rotation) (x : H.E) : ‖T ((wickVertexDyadic_physicalRotation S g).symm x)‖ = ‖T x‖ := by
    change ‖P (Q ((wickVertexDyadic_physicalRotation S g).symm x))‖ = _
    rw [← hQR, wickVertexDyadic_physicalRotation_symm, hPR, LinearIsometryEquiv.norm_map]
    rfl
  have hSign (x : H.E) : ‖T (S.sign x)‖ = ‖T x‖ := by
    change ‖P (Q (S.sign x))‖ = _
    rw [hQS, hPS, S.sign.norm_map]
    rfl
  have hMate (x : H.E) : ‖T (S.mate x)‖ = ‖T x‖ := by
    change ‖P (Q (S.mate x))‖ = _
    rw [hQM, hPM]
    exact S.mateEquiv.norm_map _
  have hSym := wickVertexDyadic_symmetry_halfCount S (U + U.adjoint) T hSigned hRot hSign hMate
  let E := (S.fock c.hbar).energy
  let Sq := (relativeEntry_countSquareEnergy c.hbar).spectral S
  have hQPhase (E' : Spectrum H) (h : E' = E ∨ E' = Sq) (t : ℝ) (x : H.E) :
      Q (E'.bounded (wave t) x) = E'.bounded (wave t) (Q x) := by
    rcases h with rfl | rfl
    · change E.P (Iic D) (E.bounded (wave t) x) = E.bounded (wave t) (E.P (Iic D) x)
      rw [← boundedInd E measurableSet_Iic, boundedMul E (indBB measurableSet_Iic) (waveBB t),
        boundedMul E (waveBB t) (indBB measurableSet_Iic), mul_comm]
    · exact relativeEntry_countEnergySquare_commutes S measurableSet_Iic t x
  have hPPhase (E' : Spectrum H) (h : E' = E ∨ E' = Sq) (t : ℝ) (x : H.E) :
      P (E'.bounded (wave t) x) = E'.bounded (wave t) (P x) := by
    rcases h with rfl | rfl
    · have he : E.bounded (wave t) = (S.fock c.hbar).charge.bounded (wave t ∘ Prod.fst) :=
        marginalBounded (S.fock c.hbar).charge measurable_fst (waveBB t)
      rw [he]
      exact DFunLike.congr_fun (wickVertexDyadic_shellMultipliers_commute S A (ShellObservable.charge c.hbar)
        (wickVertexDyadic_annularWeightSymbol_borel (D/e)) ⟨(waveBB t).1.comp measurable_fst, 1,
          fun z => (waveNorm t z.1).le⟩).eq x
    · exact DFunLike.congr_fun (wickVertexDyadic_shellMultipliers_commute S A
        (relativeEntry_countSquareEnergy c.hbar) (wickVertexDyadic_annularWeightSymbol_borel (D/e)) (waveBB t)).eq x
  have hPhase (E' : Spectrum H) (h : E' = E ∨ E' = Sq) (t : ℝ) (x : H.E) :
      ‖T (E'.bounded (wave t) x)‖ = ‖T x‖ := by
    change ‖P (Q (E'.bounded (wave t) x))‖ = _
    rw [hQPhase E' h, hPPhase E' h]
    exact (countSpectralPhase E' t).norm_map _
  have hEA := wickVertexDyadic_countAverage_halfCount E wE _ T wickVertexPlateauWindow_integrable
    hSym (hPhase E (Or.inl rfl))
  have hSA := wickVertexDyadic_countAverage_halfCount Sq wSq _ T wickVertexPlateauWindow_integrable
    hEA (hPhase Sq (Or.inr rfl)) u v
  refine hSA.trans_eq ?_
  rw [hB, hB]
  unfold W k
  ring

end QG.Scalar.Fields
