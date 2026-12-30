import QG.Scalar.Scattering.LowerClock.LiftIntegrability
import QG.Scalar.Scattering.PhaseSpace.PairConservation

/-! The canonical two-body coarea disintegration turns rest-fibre Schur
bounds into weighted Cartesian shell marginal bounds. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

private abbrev PairState := Shell 2 × Shell 2
private abbrev PairAngles := Angle × Angle

local instance pairLiftIntegrabilityInstance0 : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private abbrev cartMomentum (c : Constants) (p : Shell 2) : Shell 2 := c.hbar⁻¹ • p

private theorem norm_jac_nonneg (c : Constants) (p : Shell 2) : 0 ≤ jac c p := by
  exact Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _

private theorem shell_jac_square_bound (c : Constants) (p : Shell 2) :
    (2 * Real.pi)^4 * onShell p * ‖jac c p‖^2 ≤
      (2 * Real.pi)^4 * ((c.hbar ^ 3)⁻¹)^2 := by
  rw [Real.norm_of_nonneg (norm_jac_nonneg c p)]
  unfold jac onShell
  rw [← Finset.prod_pow, mul_assoc, ← Finset.prod_mul_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hp (i : Fin 2) : legMeasure (p i) *
      (Real.sqrt ((2 * Real.pi)^3 * 2 * ‖p i‖ / c.hbar^3))^2 ≤ (c.hbar^3)⁻¹ := by
    let w := (2 * Real.pi)^3 * 2 * ‖p i‖
    have hw : 0 ≤ w := by unfold w; positivity
    change w⁻¹ * (Real.sqrt (w / c.hbar^3))^2 ≤ (c.hbar^3)⁻¹
    rw [Real.sq_sqrt (div_nonneg hw (pow_nonneg c.quantum.le _))]
    by_cases h : w = 0
    · rw [h, inv_zero, zero_mul]
      exact inv_nonneg.mpr (pow_nonneg c.quantum.le _)
    · rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ h, one_mul]
  rw [Fin.prod_univ_two, pow_two ((c.hbar^3)⁻¹)]
  exact mul_le_mul (hp 0) (hp 1) (by unfold legMeasure; positivity) (inv_nonneg.mpr (pow_nonneg c.quantum.le _))

private theorem weighted_pairSpectral_cart_le (c : Constants) (S : Set (Shell 2))
    (hS : MeasurableSet S) :
    (∫⁻ p in cartMomentum c ⁻¹' S, ‖jac c p‖ₑ ^ 2 ∂pairSpectral) ≤
      ENNReal.ofReal ((2 * Real.pi)^4 * ((c.hbar ^ 3)⁻¹)^2) *
        (Measure.map (cartMomentum c) volume) S := by
  have hcart : Measurable (cartMomentum c) := measurable_const_smul _
  have hJ : Measurable (fun p : Shell 2 => ‖jac c p‖ₑ ^ 2) := by unfold jac; fun_prop
  have hW : Measurable (fun p : Shell 2 => ENNReal.ofReal ((2 * Real.pi)^4 * onShell p)) := by
    unfold onShell legMeasure
    fun_prop
  let T := cartMomentum c ⁻¹' S
  have hT : MeasurableSet T := hcart hS
  change (∫⁻ p in T, ‖jac c p‖ₑ ^ 2 ∂pairSpectral) ≤ _
  rw [pairSpectral, setLIntegral_withDensity_eq_setLIntegral_mul _ hW hJ hT,
    Measure.map_apply hcart hS]
  calc
    _ ≤ ∫⁻ p in T, ENNReal.ofReal ((2 * Real.pi)^4 * ((c.hbar ^ 3)⁻¹)^2) ∂volume.restrict pairTimelike := by
      apply lintegral_mono
      intro p
      dsimp only [Pi.mul_apply]
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (mul_nonneg (by positivity : 0 ≤ (2 * Real.pi)^4) (onShell_nonneg p))]
      exact ENNReal.ofReal_le_ofReal (shell_jac_square_bound c p)
    _ ≤ _ := by
      rw [lintegral_const, Measure.restrict_apply_univ]
      gcongr
      exact Measure.restrict_le_self

/-- On a common total with energy at most `D`, both rows of the absolute
two-body entry have a uniform rest-fibre integral bound. -/
def PairFibreSchurBound (M : KernelRS 2 2) (D : ℝ) : Prop :=
  ∀ i j, ∃ C : ℝ, 0 ≤ C ∧ ∀ P ∈ futureCone, P.1 ≤ D → ∀ a : Angle,
    (∫⁻ b, ‖M (boostedRestPair P a) (boostedRestPair P b) i j‖ₑ ∂phaseTwo) ≤ ENNReal.ofReal C ∧
    (∫⁻ b, ‖M (boostedRestPair P b) (boostedRestPair P a) i j‖ₑ ∂phaseTwo) ≤ ENNReal.ofReal C

private def pairEnergyCut (D : ℝ) : Set PairState :=
  {z | (total z.1).1 ≤ D ∧ (total z.2).1 ≤ D}

private theorem measurableSet_pairEnergyCut (D : ℝ) : MeasurableSet (pairEnergyCut D) := by
  have ht : Continuous (total (n := 2)) := by unfold total nullVec; fun_prop
  exact (measurableSet_le (ht.measurable.comp measurable_fst).fst measurable_const).inter
    (measurableSet_le (ht.measurable.comp measurable_snd).fst measurable_const)

private def pairJacWeightLeft (c : Constants) (k : PairState → ℂ) (z : PairState) : ℝ≥0∞ :=
  ‖k z‖ₑ * ‖jac c z.1‖ₑ ^ 2

private def pairJacWeightRight (c : Constants) (k : PairState → ℂ) (z : PairState) : ℝ≥0∞ :=
  ‖k z‖ₑ * ‖jac c z.2‖ₑ ^ 2

private theorem measurable_pairJacWeightLeft (c : Constants) {k : PairState → ℂ} (hk : Measurable k) :
    Measurable (pairJacWeightLeft c k) := by
  unfold pairJacWeightLeft jac
  fun_prop

private theorem measurable_pairJacWeightRight (c : Constants) {k : PairState → ℂ} (hk : Measurable k) :
    Measurable (pairJacWeightRight c k) := by
  unfold pairJacWeightRight jac
  fun_prop

/-- Conversion of a two-body angular Schur constant to the Cartesian
marginal constant with the exact coarea and Jacobian normalization. -/
def pairSchurCartesianBound (c : Constants) (C : ℝ) : ℝ :=
  ((2 * Real.pi)^4)⁻¹ * C * (((2 * Real.pi)^4) * ((c.hbar ^ 3)⁻¹)^2) *
    |(c.hbar⁻¹ ^ Module.finrank ℝ (Shell 2))⁻¹|

theorem pairSchurCartesianBound_nonneg (c : Constants) {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ pairSchurCartesianBound c C := by
  unfold pairSchurCartesianBound
  positivity

theorem pairSchurCartesianBound_mul (c : Constants) (C : ℝ) :
    pairSchurCartesianBound c C = pairSchurCartesianBound c 1 * C := by
  unfold pairSchurCartesianBound
  ring

private theorem pair_weighted_left_le (c : Constants) {k : PairState → ℂ} (hk : Measurable k)
    (D : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hrow : ∀ P ∈ futureCone, P.1 ≤ D → ∀ a : Angle,
      (∫⁻ b, ‖k (boostedRestPair P a, boostedRestPair P b)‖ₑ ∂phaseTwo) ≤ ENNReal.ofReal C) :
    ((pairRestConservingMeasure.restrict (pairEnergyCut D)).withDensity
      (pairJacWeightLeft c k)).map (cartMomentum c ∘ Prod.fst) ≤
        ENNReal.ofReal (pairSchurCartesianBound c C) • volume := by
  let μ := pairRestConservingMeasure
  let L := ((2 * Real.pi)^4)⁻¹
  let J := (2 * Real.pi)^4 * ((c.hbar ^ 3)⁻¹)^2
  let H := |(c.hbar⁻¹ ^ Module.finrank ℝ (Shell 2))⁻¹|
  have hL : 0 ≤ L := by unfold L; positivity
  have hJ : 0 ≤ J := by unfold J; positivity
  have hH : 0 ≤ H := by unfold H; positivity
  change _ ≤ ENNReal.ofReal (L * C * J * H) • volume
  refine Measure.le_iff.mpr fun S hS => ?_
  let T := cartMomentum c ⁻¹' S
  have hcart : Measurable (cartMomentum c) := measurable_const_smul _
  have hT : MeasurableSet T := hcart hS
  let F (p : Shell 2) := T.indicator (fun p => ‖jac c p‖ₑ ^ 2) p
  have hF : Measurable F := by unfold F jac; fun_prop
  let Z := pairEnergyCut D
  have hZ : MeasurableSet Z := measurableSet_pairEnergyCut _
  let sel : Set PairState := (cartMomentum c ∘ Prod.fst) ⁻¹' S
  have hsel : MeasurableSet sel := hT.preimage measurable_fst
  let g (z : PairState) := Z.indicator (fun z => ‖k z‖ₑ * F z.1) z
  have hg : Measurable g := (hk.enorm.mul (hF.comp measurable_fst)).indicator hZ
  have hbase :
      ((μ.restrict Z).withDensity (pairJacWeightLeft c k)).map (cartMomentum c ∘ Prod.fst) S =
        ∫⁻ z, g z ∂μ := by
    rw [Measure.map_apply (hcart.comp measurable_fst) hS, withDensity_apply _ hsel,
      Measure.restrict_restrict hsel, ← lintegral_indicator (hsel.inter hZ)]
    apply lintegral_congr
    intro z
    by_cases hz : z ∈ Z <;> by_cases ht : z ∈ sel
    · simp [g, hz, F, show z.1 ∈ T from ht, pairJacWeightLeft, ht]
    · simp [g, hz, F, show z.1 ∉ T from ht, ht]
    · simp [g, hz]
    · simp [g, hz]
  rw [hbase]
  have hangular :
      (∫⁻ z, g z ∂μ) ≤ ENNReal.ofReal L * ENNReal.ofReal C *
        ∫⁻ p, F p ∂pairSpectral := by
    rw [show μ = ENNReal.ofReal L • Measure.map pairConservationMap
        ((volume.restrict futureCone).prod (phaseTwo.prod phaseTwo)) from rfl,
      lintegral_smul_measure, smul_eq_mul, lintegral_map hg measurable_pairConservationMap,
      lintegral_prod _ (show AEMeasurable (fun z => g (pairConservationMap z)) _
        from (hg.comp measurable_pairConservationMap).aemeasurable),
      mul_assoc, lintegral_pairSpectral hF]
    have hFsum : AEMeasurable (fun P : Four => ∫⁻ b : Angle, F (boostedRestPair P b) ∂phaseTwo)
        (volume.restrict futureCone) := by
      have h' : Measurable (fun z : Four × Angle => F (boostedRestPair z.1 z.2)) :=
        hF.comp measurable_boostedRestPair
      exact h'.lintegral_prod_right'.aemeasurable
    rw [← lintegral_const_mul'' _ hFsum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem isOpen_futureCone.measurableSet] with P hP
    have hG : Measurable (fun z : PairAngles => g (pairConservationMap (P,z))) :=
      (hg.comp measurable_pairConservationMap).comp (measurable_const.prodMk measurable_id)
    have hFA : AEMeasurable (fun b : Angle => F (boostedRestPair P b)) phaseTwo :=
      (hF.comp (measurable_boostedRestPair.comp (measurable_const.prodMk measurable_id))).aemeasurable
    rw [lintegral_prod _ hG.aemeasurable, ← lintegral_const_mul'' _ hFA]
    apply lintegral_mono
    intro a
    by_cases he : P.1 ≤ D
    · have hz (b : Angle) : pairConservationMap (P, a, b) ∈ Z := by
        change (total (boostedRestPair P a)).1 ≤ D ∧ (total (boostedRestPair P b)).1 ≤ D
        rw [total_boostedRestPair P hP, total_boostedRestPair P hP]
        exact ⟨he, he⟩
      simp_rw [g, indicator_of_mem (hz _)]
      change (∫⁻ b, ‖k (boostedRestPair P a, boostedRestPair P b)‖ₑ *
        F (boostedRestPair P a) ∂phaseTwo) ≤ _
      have hka : AEMeasurable (fun b : Angle => ‖k (boostedRestPair P a, boostedRestPair P b)‖ₑ) phaseTwo :=
        ((hk.comp (measurable_const.prodMk
          (measurable_boostedRestPair.comp (measurable_const.prodMk measurable_id)))).enorm).aemeasurable
      rw [lintegral_mul_const'' _ hka]
      exact mul_le_mul_of_nonneg_right (hrow P hP he a) (by positivity)
    · have hz (b : Angle) : pairConservationMap (P, a, b) ∉ Z := by
        intro h
        apply he
        have h' : (total (boostedRestPair P a)).1 ≤ D := h.1
        rwa [total_boostedRestPair P hP] at h'
      simp_rw [g, indicator_of_notMem (hz _), lintegral_zero]
      exact zero_le
  refine hangular.trans ?_
  rw [show (∫⁻ p, F p ∂pairSpectral) = ∫⁻ p in T, ‖jac c p‖ₑ ^ 2 ∂pairSpectral from lintegral_indicator hT _]
  have hh : ENNReal.ofReal L * ENNReal.ofReal C * (∫⁻ p in T, ‖jac c p‖ₑ ^ 2 ∂pairSpectral) ≤
      ENNReal.ofReal L * ENNReal.ofReal C * (ENNReal.ofReal J * (Measure.map (cartMomentum c) volume) S) := by
    gcongr
    exact weighted_pairSpectral_cart_le c S hS
  refine hh.trans_eq ?_
  rw [show Measure.map (cartMomentum c) (volume : Measure (Shell 2)) = ENNReal.ofReal H • volume from
    Measure.map_addHaar_smul volume (inv_ne_zero c.quantum.ne')]
  simp only [Measure.smul_apply, smul_eq_mul, mul_assoc, ENNReal.ofReal_mul hL,
    ENNReal.ofReal_mul hC, ENNReal.ofReal_mul hJ]

private theorem pairEnergyCut_swap (D : ℝ) :
    Prod.swap ⁻¹' pairEnergyCut D = pairEnergyCut D := by
  ext z
  exact and_comm

private theorem pair_cut_swap_preserving (D : ℝ) :
    MeasurePreserving Prod.swap (pairRestConservingMeasure.restrict (pairEnergyCut D))
      (pairRestConservingMeasure.restrict (pairEnergyCut D)) := by
  have hs := conservation_swap_preserving pairRestConservingMeasure_spec pairRestConservingMeasure_spec
  refine ⟨measurable_swap, ?_⟩
  have he := Measure.restrict_map (μ := pairRestConservingMeasure) measurable_swap
    (measurableSet_pairEnergyCut D)
  rw [hs.map_eq, pairEnergyCut_swap D] at he
  exact he.symm

private theorem pair_weight_swap (c : Constants) {k : PairState → ℂ} (hk : Measurable k) (D : ℝ) :
    ((pairRestConservingMeasure.restrict (pairEnergyCut D)).withDensity
      (pairJacWeightLeft c (k ∘ Prod.swap))).map Prod.swap =
      (pairRestConservingMeasure.restrict (pairEnergyCut D)).withDensity (pairJacWeightRight c k) := by
  let ρ := pairRestConservingMeasure.restrict (pairEnergyCut D)
  have hs := pair_cut_swap_preserving D
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf measurable_swap]
  change (∫⁻ a, (f ∘ Prod.swap) a ∂ρ.withDensity (pairJacWeightLeft c (k ∘ Prod.swap))) =
    ∫⁻ a, f a ∂ρ.withDensity (pairJacWeightRight c k)
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_pairJacWeightLeft c (hk.comp measurable_swap))
      (hf.comp measurable_swap),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_pairJacWeightRight c hk) hf]
  have h := hs.lintegral_comp ((measurable_pairJacWeightRight c hk).mul hf)
  exact h

/-- Transfer two named angular Schur constants without losing their
dependence on the energy cut. -/
theorem pairWeightedMarginalAt_of_fibreSchur {c : Constants} {x : Realized c} (p : Packets x)
    (M : KernelRS 2 2) {D : ℝ} (i j : Spins 2) {C : ℝ} (hC : 0 ≤ C)
    (hm : Measurable (fun z : PairState => M z.1 z.2 i j))
    (hrow : ∀ P ∈ futureCone, P.1 ≤ D → ∀ a : Angle,
      (∫⁻ b, ‖M (boostedRestPair P a) (boostedRestPair P b) i j‖ₑ ∂phaseTwo) ≤ ENNReal.ofReal C ∧
      (∫⁻ b, ‖M (boostedRestPair P b) (boostedRestPair P a) i j‖ₑ ∂phaseTwo) ≤ ENNReal.ofReal C) :
    ShellWeightedMarginalAt p M D i j (pairSchurCartesianBound c C) (pairSchurCartesianBound c C) := by
  let k (z : PairState) := M z.1 z.2 i j
  have hk : Measurable k := hm
  have hL := pair_weighted_left_le c hk D hC fun P hP hD a => (hrow P hP hD a).1
  have hR := pair_weighted_left_le c (hk.comp measurable_swap) D hC
    fun P hP hD a => (hrow P hP hD a).2
  have hμ : p.measure 2 2 = pairRestConservingMeasure :=
    conservation_unique (p.coarea 2 2 (by decide) (by decide)) pairRestConservingMeasure_spec
  let ρ := (p.measure 2 2).restrict (pairEnergyCut D)
  constructor
  · change (ρ.withDensity (pairJacWeightLeft c k)).map (cartMomentum c ∘ Prod.fst) ≤ _
    simpa only [ρ, hμ] using hL
  · change (ρ.withDensity (pairJacWeightRight c k)).map (cartMomentum c ∘ Prod.snd) ≤ _
    rw [show ρ = pairRestConservingMeasure.restrict (pairEnergyCut D) from congrArg (fun (μ : Measure PairState) => μ.restrict (pairEnergyCut D)) hμ,
      ← pair_weight_swap c hk D, Measure.map_map (by fun_prop) measurable_swap]
    exact hR

/-- The two-body angular Schur condition supplies both weighted shell
marginals for the actual normalized conserving measure in `p`. -/
theorem pairWeightedMarginals_of_fibreSchur {c : Constants} {x : Realized c} (p : Packets x)
    (M : KernelRS 2 2) (hm : ∀ i j, Measurable (fun z : PairState => M z.1 z.2 i j))
    {D : ℝ} (h : PairFibreSchurBound M D) : ShellWeightedMarginals p M D := by
  intro i j
  obtain ⟨C, hC, hrow⟩ := h i j
  exact ⟨_, _, pairWeightedMarginalAt_of_fibreSchur p M i j hC (hm i j) hrow⟩

/-- A uniformly bounded measurable two-body entry satisfies the rest-fibre
Schur condition at every energy cutoff. -/
theorem pairFibreSchurBound_of_entry_le (M : KernelRS 2 2) (D : ℝ)
    (h : ∀ i j, ∃ B : ℝ, 0 ≤ B ∧ ∀ P ∈ futureCone, P.1 ≤ D →
      ∀ a b : Angle, ‖M (boostedRestPair P a) (boostedRestPair P b) i j‖ ≤ B) :
    PairFibreSchurBound M D := by
  intro i j
  obtain ⟨B, hB, hb⟩ := h i j
  let C := B * (phaseTwo univ).toReal
  refine ⟨C, by unfold C; positivity, fun P hP hD a => ?_⟩
  have hC : ENNReal.ofReal C = ENNReal.ofReal B * phaseTwo univ := by
    dsimp only [C]
    rw [ENNReal.ofReal_mul hB, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  constructor <;> rw [hC, ← lintegral_const]
  · exact lintegral_mono fun b => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hb P hP hD a b)
  · exact lintegral_mono fun b => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hb P hP hD b a)

end QG.Scalar.Scattering
