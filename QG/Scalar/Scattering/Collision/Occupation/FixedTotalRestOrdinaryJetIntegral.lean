import QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryJetEnvelope
import QG.Scalar.Scattering.Collision.Generators.OrdinaryDerivativeMassReserve
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiation of each physical ordinary Wick integral on the rest chart. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate Topology

namespace QG.Scalar.Scattering
open ScalarModel

local notation "RestSector" n => fixedTotalOccupation n (1,0) unitOccupationTotal_future
local notation "μ[" a "," b "," n "]" => fixedTotalSpectatorMeasure a b n (1,0)

private theorem integrable_envelope_waveProduct (a b n : ℕ)
    (l : Spins (2+(a+n))) (r : Spins (2+(b+n)))
    (u : RestSector (a+n)) (v : RestSector (b+n)) {C : ℝ} (hC : 0 ≤ C) :
    Integrable (fun z : SpectatorShells a b n =>
      ‖fixedTotalOccupationWave v z.2 r‖ *
        fixedTotalOrdinaryEnvelope a b C (spectatorActiveShell a n z.1, spectatorActiveShell b n z.2) *
        ‖fixedTotalOccupationWave u z.1 l‖) (μ[a,b,n]) := by
  let ξ (z : SpectatorShells a b n) :=
    (spectatorActiveShell a n z.1, spectatorActiveShell b n z.2)
  let σ (z : SpectatorShells a b n) := ordinaryMassBalance a b (ξ z)
  let J (z : SpectatorShells a b n) := fixedTotalOrdinaryEnvelope a b C (ξ z)
  let U (z : SpectatorShells a b n) := fixedTotalOccupationWave u z.1 l
  let V (z : SpectatorShells a b n) := fixedTotalOccupationWave v z.2 r
  let M (z : SpectatorShells a b n) : ℂ := J z
  let X (z : SpectatorShells a b n) := ENNReal.ofReal (Real.sqrt (J z * σ z)) * ‖U z‖ₑ
  let Y (z : SpectatorShells a b n) := ENNReal.ofReal (Real.sqrt (J z * (σ z)⁻¹)) * ‖V z‖ₑ
  have hσ (z) : 0 < σ z := positive_ordinaryMassBalance a b (ξ z)
  have hJ (z) : 0 ≤ J z := div_nonneg hC (pow_nonneg (Real.sqrt_nonneg _) _)
  have hξ : Measurable ξ :=
    ((measurable_spectatorActiveShell a n).comp measurable_fst).prodMk
      ((measurable_spectatorActiveShell b n).comp measurable_snd)
  have hσm : Measurable σ := (measurable_ordinaryMassBalance a b).comp hξ
  have hJm : Measurable J := (measurable_fixedTotalOrdinaryEnvelope a b C).comp hξ
  have hm : Measurable M := Complex.measurable_ofReal.comp hJm
  have hU : Measurable U := (measurable_fixedTotalOccupationWave u l).comp measurable_fst
  have hV : Measurable V := (measurable_fixedTotalOccupationWave v r).comp measurable_snd
  have hX : Measurable X := ((hJm.mul hσm).sqrt.ennreal_ofReal).mul hU.enorm
  have hY : Measurable Y := ((hJm.mul hσm.inv).sqrt.ennreal_ofReal).mul hV.enorm
  have hf : Measurable (fun z => conj (V z) * M z * U z) :=
    ((Complex.continuous_conj.measurable.comp hV).mul hm).mul hU
  have hInt : Integrable (fun z => conj (V z) * M z * U z) (μ[a,b,n]) := by
    refine ⟨hf.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    have hprod : (fun z => ‖conj (V z) * M z * U z‖ₑ) ≤ᵐ[μ[a,b,n]] (fun z => X z * Y z) := by
      filter_upwards with z
      have he : ENNReal.ofReal (Real.sqrt (J z * σ z)) *
          ENNReal.ofReal (Real.sqrt (J z * (σ z)⁻¹)) = ENNReal.ofReal (J z) := by
        rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul (mul_nonneg (hJ z) (hσ z).le),
          show J z * σ z * (J z * (σ z)⁻¹) = (J z)^2 from by field_simp [(hσ z).ne'],
          Real.sqrt_sq (hJ z)]
      have hMz : ‖M z‖ₑ ≤ ENNReal.ofReal (J z) := by
        rw [← ofReal_norm]
        change ENNReal.ofReal ‖(J z : ℂ)‖ ≤ _
        rw [Complex.norm_real, Real.norm_of_nonneg (hJ z)]
      rw [enorm_mul, enorm_mul, RCLike.enorm_conj]
      calc
        _ ≤ ‖V z‖ₑ * ENNReal.ofReal (J z) * ‖U z‖ₑ :=
          mul_le_mul' (mul_le_mul' le_rfl hMz) le_rfl
        _ = _ := by rw [← he]; dsimp only [X, Y]; ac_rfl
    refine lt_of_le_of_lt (lintegral_mono_ae hprod) ?_
    have hHolder : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq (μ[a,b,n]) hHolder hX.aemeasurable hY.aemeasurable)
      |>.trans_lt ?_
    apply lt_top_iff_ne_top.mpr
    apply ENNReal.mul_ne_top <;> apply ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    · have hx : (∫⁻ z, X z ^ (2 : ℝ) ∂μ[a,b,n]) ≤
          (ENNReal.ofReal C * occupationRestMeasure b univ) * ENNReal.ofReal (‖u‖ ^ 2) := by
        simp only [ENNReal.rpow_two, X, mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
          Real.sq_sqrt (mul_nonneg (hJ _) (hσ _).le), J, σ, U]
        exact (fixedTotalRestOrdinaryEnvelope_moments a b n hC u v l r).1
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) ENNReal.ofReal_ne_top) hx
    · have hy : (∫⁻ z, Y z ^ (2 : ℝ) ∂μ[a,b,n]) ≤
          (ENNReal.ofReal C * occupationRestMeasure a univ) * ENNReal.ofReal (‖v‖ ^ 2) := by
        simp only [ENNReal.rpow_two, Y, mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
          Real.sq_sqrt (mul_nonneg (hJ _) (inv_nonneg.mpr (hσ _).le)), J, σ, V]
        exact (fixedTotalRestOrdinaryEnvelope_moments a b n hC u v l r).2
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) ENNReal.ofReal_ne_top) hy
  convert hInt.norm using 1
  ext z
  simp only [norm_mul, Complex.norm_conj, M, Complex.norm_real, Real.norm_of_nonneg (hJ z)]
  rfl

/-- One scalar Wick integrand on the common unit-rest shape measure. -/
def fixedTotalOrdinaryWickLogJet (A : CollisionData) (c : Constants) (S : Set ℕ)
    (a b n order : ℕ) (i : Spins (2+a)) (j : Spins (2+b)) (k : Spins n)
    (l : Spins (2+(a+n))) (r : Spins (2+(b+n)))
    (u : RestSector (a+n)) (v : RestSector (b+n)) (x : ℝ) (z : SpectatorShells a b n) : ℂ :=
  conj (fixedTotalOccupationWave v z.2 r) *
    iteratedDeriv order (fun y => fixedTotalOrdinaryCoeff A c S a b n i j k l r
      (Real.exp (logMassOfLogCollision c y),0) z) x *
    fixedTotalOccupationWave u z.1 l

private theorem integrable_fixedTotalOrdinaryWickLogJet_of_pointwise
    (A : CollisionData) (c : Constants) (S : Set ℕ)
    (a b n order : ℕ) (i : Spins (2+a)) (j : Spins (2+b)) (k : Spins n)
    (l : Spins (2+(a+n))) (r : Spins (2+(b+n))) (u : RestSector (a+n)) (v : RestSector (b+n))
    (anchor : ℝ) {B : ℝ} (hB : 0 ≤ B) (hR : A.R (2+a+(2+b)) ≤ Real.exp (-2))
    (hPrice : ∀ (p : Shell (2+a)) (q : Shell (2+b)), total p = total q →
        (total p).1 ≤ Real.exp anchor → ∀ t ∈ Icc (-1 : ℝ) 1,
          ‖energyNormalizedOrdinaryDerivative A c (2+a+(2+b)) order t p q i j‖ *
            invariantMass (total p)^(a+b) ≤ B)
    {x : ℝ} (hx : logMassOfLogCollision c x-anchor ∈ Icc (-1 : ℝ) 1) :
    Integrable (fixedTotalOrdinaryWickLogJet A c S a b n order i j k l r u v x) (μ[a,b,n]) := by
  let C := B * Real.sqrt ((Real.exp anchor)^(2+a)) * Real.sqrt ((Real.exp anchor)^(2+b))
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg hB (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hU := (measurable_fixedTotalOccupationWave u l).comp
    (measurable_fst : Measurable (Prod.fst : SpectatorShells a b n → _))
  have hV := (measurable_fixedTotalOccupationWave v r).comp
    (measurable_snd : Measurable (Prod.snd : SpectatorShells a b n → _))
  have hM := measurable_iteratedDeriv_fixedTotalOrdinaryCoeff_logCollision A c S a b n i j k l r order x
  have hMeas : Measurable (fixedTotalOrdinaryWickLogJet A c S a b n order i j k l r u v x) :=
    ((Complex.continuous_conj.measurable.comp hV).mul hM).mul hU
  refine (integrable_envelope_waveProduct a b n l r u v hC).mono' hMeas.aestronglyMeasurable ?_
  filter_upwards [ae_fixedTotalRestOrdinaryJet_bound A c S a b n order i j k l r anchor
    hB hR hPrice] with z hz
  simp only [fixedTotalOrdinaryWickLogJet,norm_mul,Complex.norm_conj]
  gcongr
  exact hz x hx

/-- Under the two compensated active bounds, a derivative passes through
the exact Wick integral on the common fixed-total spectator measure.
The packet waves and spin slots do not depend on the logarithmic mass. -/
theorem hasDerivAt_integral_fixedTotalOrdinaryWickLogJet
    (A : CollisionData) (c : Constants) (S : Set ℕ)
    (a b n order : ℕ) (i : Spins (2+a)) (j : Spins (2+b)) (k : Spins n)
    (l : Spins (2+(a+n))) (r : Spins (2+(b+n))) (u : RestSector (a+n)) (v : RestSector (b+n))
    (anchor : ℝ) {B : ℝ} (hB : 0 ≤ B) (hR : A.R (2+a+(2+b)) ≤ Real.exp (-2))
    (hPrice : ∀ j₀ ∈ ({order,order+1} : Set ℕ),
      ∀ (p : Shell (2+a)) (q : Shell (2+b)), total p = total q →
        (total p).1 ≤ Real.exp anchor → ∀ t ∈ Icc (-1 : ℝ) 1,
          ‖energyNormalizedOrdinaryDerivative A c (2+a+(2+b)) j₀ t p q i j‖ *
            invariantMass (total p)^(a+b) ≤ B)
    {x : ℝ} (hx : logMassOfLogCollision c x-anchor ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt
      (fun y => ∫ z, fixedTotalOrdinaryWickLogJet A c S a b n order i j k l r u v y z ∂μ[a,b,n])
      (∫ z, fixedTotalOrdinaryWickLogJet A c S a b n (order+1) i j k l r u v x z ∂μ[a,b,n]) x := by
  let V := (fun y => logMassOfLogCollision c y - anchor) ⁻¹' Ioo (-1 : ℝ) 1
  have hV : IsOpen V := by
    apply isOpen_Ioo.preimage
    unfold logMassOfLogCollision
    fun_prop
  let F (j₀ : ℕ) := fixedTotalOrdinaryWickLogJet A c S a b n j₀ i j k l r u v
  let C := B * Real.sqrt ((Real.exp anchor)^(2+a)) * Real.sqrt ((Real.exp anchor)^(2+b))
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg hB (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  let J (z : SpectatorShells a b n) :=
    ‖fixedTotalOccupationWave v z.2 r‖ *
      fixedTotalOrdinaryEnvelope a b C (spectatorActiveShell a n z.1, spectatorActiveShell b n z.2) *
      ‖fixedTotalOccupationWave u z.1 l‖
  have hJ : Integrable J (μ[a,b,n]) := integrable_envelope_waveProduct a b n l r u v hC
  have hMeas (j₀ : ℕ) (y : ℝ) : Measurable (F j₀ y) := by
    have hU := (measurable_fixedTotalOccupationWave u l).comp
      (measurable_fst : Measurable (Prod.fst : SpectatorShells a b n → _))
    have hV := (measurable_fixedTotalOccupationWave v r).comp
      (measurable_snd : Measurable (Prod.snd : SpectatorShells a b n → _))
    have hM := measurable_iteratedDeriv_fixedTotalOrdinaryCoeff_logCollision
      A c S a b n i j k l r j₀ y
    exact ((Complex.continuous_conj.measurable.comp hV).mul hM).mul hU
  have hBd (j₀ : ℕ) (hj₀ : j₀ ∈ ({order,order+1} : Set ℕ)) :
      ∀ᵐ z ∂μ[a,b,n], ∀ y ∈ V, ‖F j₀ y z‖ ≤ J z := by
    filter_upwards [ae_fixedTotalRestOrdinaryJet_bound A c S a b n j₀ i j k l r anchor
      hB hR (hPrice j₀ hj₀)] with z hz
    intro y hy
    have hy' : logMassOfLogCollision c y-anchor ∈ Icc (-1 : ℝ) 1 :=
      Ioo_subset_Icc_self hy
    simp only [F,fixedTotalOrdinaryWickLogJet,norm_mul,Complex.norm_conj,J]
    gcongr
    exact hz y hy'
  have hBd₀ := hBd order (by simp)
  have hBd₁ := hBd (order+1) (by simp)
  have hInt : Integrable (F order x) (μ[a,b,n]) :=
    hJ.mono' (hMeas _ _).aestronglyMeasurable (hBd₀.mono fun z hz => hz x hx)
  have hd : ∀ᵐ z ∂μ[a,b,n], ∀ y ∈ V, HasDerivAt (fun t => F order t z) (F (order+1) y z) y := by
    filter_upwards with z
    intro y _
    have h := contDiff_fixedTotalOrdinaryCoeff_logCollision A c S a b n i j k l r (order+1) z
    rw [Nat.cast_succ] at h
    have hDeriv := (h.differentiable_iteratedDeriv' order y).hasDerivAt
    have hDeriv' := (hDeriv.const_mul (conj (fixedTotalOccupationWave v z.2 r))).mul_const
      (fixedTotalOccupationWave u z.1 l)
    simpa only [F,fixedTotalOrdinaryWickLogJet,iteratedDeriv_succ] using hDeriv'
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (hV.mem_nhds hx)
    (Filter.Eventually.of_forall fun y => (hMeas order y).aestronglyMeasurable)
    hInt (hMeas (order+1) x).aestronglyMeasurable hBd₁ hJ hd).2

/-- A common mass reserve for two successive orders supplies
differentiation of their physical Wick integrals at every positive
collision parameter, with no separately assumed pointwise bounds. -/
theorem exists_hasDerivAt_integral_fixedTotalOrdinaryWickLogJet
    (A : CollisionData) (a b order : ℕ) (hd : 5 ≤ 2+a+(2+b)) :
    ∃ R : ℝ, 0 < R ∧ R ≤ Real.exp (-2) ∧
      ∀ (A' : CollisionData), A'.χ = A.χ → A'.R (2+a+(2+b)) ≤ R →
      ∀ (c : Constants) (S : Set ℕ) (n : ℕ)
        (i : Spins (2+a)) (j : Spins (2+b)) (k : Spins n)
        (l : Spins (2+(a+n))) (r : Spins (2+(b+n))) (u : RestSector (a+n)) (v : RestSector (b+n))
        (x : ℝ),
        HasDerivAt (fun y => ∫ z, fixedTotalOrdinaryWickLogJet A' c S a b n order i j k l r u v y z
          ∂μ[a,b,n])
          (∫ z, fixedTotalOrdinaryWickLogJet A' c S a b n (order+1) i j k l r u v x z ∂μ[a,b,n]) x := by
  obtain ⟨R₀,hR₀,hCap₀,hOrd₀⟩ :=
    exists_ordinaryDerivative_compensated_massReserve A a b order hd zero_lt_one
  obtain ⟨R₁,hR₁,_,hOrd₁⟩ :=
    exists_ordinaryDerivative_compensated_massReserve A a b (order+1) hd zero_lt_one
  refine ⟨min R₀ R₁,lt_min hR₀ hR₁,(min_le_left _ _).trans hCap₀,?_⟩
  intro A' hχ hA' c S n i j k l r u v x
  let anchor := logMassOfLogCollision c x
  let D := Real.exp anchor
  let d := 2+a+(2+b)
  let B := 1 * c.vertex^((d : ℝ)/2) * (c.vertex*D)^((d : ℝ)/2-9/4)
  have hD : 0 ≤ D := Real.exp_nonneg _
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg zero_le_one (Real.rpow_nonneg (vertex_pos c).le _))
    (Real.rpow_nonneg (mul_nonneg (vertex_pos c).le hD) _)
  apply hasDerivAt_integral_fixedTotalOrdinaryWickLogJet A' c S a b n order i j k l r u v
    anchor hB (hA'.trans ((min_le_left _ _).trans hCap₀))
  · intro j₀ hj₀ p q hcon hE t ht
    rcases (by simpa only [mem_insert_iff, mem_singleton_iff] using hj₀ :
      j₀ = order ∨ j₀ = order+1) with h | h
    · subst j₀
      exact hOrd₀ A' hχ (hA'.trans (min_le_left _ _)) c hD p q i j hcon hE t ht
    · subst j₀
      exact hOrd₁ A' hχ (hA'.trans (min_le_right _ _)) c hD p q i j hcon hE t ht
  · change logMassOfLogCollision c x-logMassOfLogCollision c x ∈ Ioo (-1 : ℝ) 1
    rw [sub_self]
    exact ⟨by norm_num, by norm_num⟩

end QG.Scalar.Scattering
