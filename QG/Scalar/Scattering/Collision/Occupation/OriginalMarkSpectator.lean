import QG.Scalar.Scattering.LowerClock.LiftIntegrability
import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkAllSlots
import QG.Scalar.Scattering.Collision.Occupation.Symmetrized

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c}
private theorem weighted_square_lintegral_lt_top {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {κ : Measure X} {ν : Measure Y} {ρ : Measure Z} [SFinite κ] [SFinite ν] [SFinite ρ]
    {w : Z → ℝ≥0∞} (hw : Measurable w)
    {b : Z → Y} (hb : Measurable b) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hdom : (ρ.withDensity w).map b ≤ C • ν)
    {F : X × Y → ℂ} (hF : MemLp F 2 (κ.prod ν)) :
    (∫⁻ z, w z.2 * ‖F (z.1, b z.2)‖ₑ ^ 2 ∂κ.prod ρ) < ∞ := by
  let ρw := ρ.withDensity w
  have : SFinite ρw := inferInstanceAs (SFinite (ρ.withDensity w))
  have hmap : (κ.prod ρw).map (Prod.map id b) ≤ C • (κ.prod ν) := by
    rw [← Measure.map_prod_map _ _ measurable_id hb, Measure.map_id, ← Measure.prod_smul_right]
    exact Measure.prod_mono le_rfl hdom
  have hf := (hF.of_measure_le_smul hC hmap).comp_of_map
    (measurable_id.prodMap hb).aemeasurable
  have hfin : (∫⁻ z : X × Z, ‖F (z.1, b z.2)‖ₑ ^ 2 ∂κ.prod ρw) < ∞ := by
    have he : Prod.map id b = (fun z : X × Z => (z.1, b z.2)) := by
      funext z
      cases z
      rfl
    simpa only [enorm_eq_self, Function.comp_apply, he] using
      hasFiniteIntegral_iff_enorm.mp ((hf.integrable_enorm_pow (by decide : 2 ≠ 0)).hasFiniteIntegral)
  have hae : AEMeasurable (fun z : X × Z => ‖F (z.1, b z.2)‖ₑ ^ 2) (κ.prod ρw) :=
    hf.aestronglyMeasurable.enorm.pow_const 2
  have he : κ.prod ρw = (κ.prod ρ).withDensity (fun z => w z.2) :=
    prod_withDensity_right hw
  rw [he] at hae hfin
  rw [lintegral_withDensity_eq_lintegral_mul₀' (show AEMeasurable (fun z : X × Z => w z.2) _
    from (hw.comp measurable_snd).aemeasurable) hae] at hfin
  exact hfin

private theorem wave_append_memLp {n r : ℕ} (u : x.H.E) (i : Spins (r + n)) :
    MemLp (fun z : Shell n × Shell r => x.F.wave (r + n) u (Fin.append z.2 z.1) i) 2
      ((volume : Measure (Shell n)).prod volume) := by
  have hswap : MeasurePreserving (Prod.swap : Shell n × Shell r → Shell r × Shell n)
      ((volume : Measure (Shell n)).prod volume) ((volume : Measure (Shell r)).prod volume) :=
    Measure.measurePreserving_swap
  exact ((x.F.valid (r + n) u).1 i).comp_measurePreserving
    ((fin_append_volume_preserving (V := Space3) r n).comp hswap)

/-- The asymmetric squared-left/chart-right estimates prove absolute
integrability of the actual original marked spectator contraction. -/
theorem integrable_originalMark_spectator (p : Packets x) (A : CollisionData)
    (hA : A.ratio = ratio) (u v : x.H.E) {n : ℕ} (b : Spins n) :
    Integrable (fun z : Shell n × (Shell 2 × Shell 3) =>
      contraction (marked A c false) (spectator x u z.1 b) (spectator x v z.1 b) z.2)
      ((volume : Measure (Shell n)).prod (p.measure 2 3)) := by
  let ν : Measure (Shell n) := volume
  let μ := conservingMeasure 2 3
  have hp : p.measure 2 3 = μ := conservation_unique (p.coarea 2 3 (by decide) (by decide))
    (conservingMeasure_spec 2 3)
  rw [hp]
  have : SigmaFinite μ := conservation_sigmaFinite (conservingMeasure_spec 2 3)
  obtain ⟨hL, hR⟩ := ae_shell_projections (conservingMeasure_spec 2 3)
    (local_marginals (conservingMeasure_spec 2 3))
  let l (z : Shell 2 × Shell 3) := c.hbar⁻¹ • z.1
  let r (z : Shell 2 × Shell 3) := c.hbar⁻¹ • z.2
  have hlQ : Measure.QuasiMeasurePreserving l μ volume :=
    (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell 2)) (inv_ne_zero c.quantum.ne')).comp hL
  have hrQ : Measure.QuasiMeasurePreserving r μ volume :=
    (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell 3)) (inv_ne_zero c.quantum.ne')).comp hR
  let νid := (MeasurePreserving.id ν).quasiMeasurePreserving
  obtain ⟨C, D, hC, hD, hM⟩ := exists_originalMark_all_slot_cartesian_marginal_bounds A c hA
  unfold contraction
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  obtain hz | ⟨a, I, J, ha⟩ := marked_false_eq_zero_or_originalMark A c i j
  · simp only [hz, mul_zero, zero_mul]
    exact integrable_zero _ ℂ _
  let F (z : Shell n × Shell 2) := x.F.wave (2 + n) u (Fin.append z.2 z.1) (Fin.append i b)
  let G (z : Shell n × Shell 3) := x.F.wave (3 + n) v (Fin.append z.2 z.1) (Fin.append j b)
  let k (z : Shell 2 × Shell 3) := originalMark A c z.1 z.2 a I J
  let f (z : Shell n × (Shell 2 × Shell 3)) :=
    conj (spectator x v z.1 b z.2.2 j) * (k z.2 : ℂ) * spectator x u z.1 b z.2.1 i
  simp only [ha]
  change Integrable f (ν.prod μ)
  have hF : MemLp F 2 (ν.prod volume) := wave_append_memLp u _
  have hG : MemLp G 2 (ν.prod volume) := wave_append_memLp v _
  have hFa := hF.aestronglyMeasurable.comp_quasiMeasurePreserving (QuasiMeasurePreserving.prodMap νid hlQ)
  have hGa := hG.aestronglyMeasurable.comp_quasiMeasurePreserving (QuasiMeasurePreserving.prodMap νid hrQ)
  have hjac (m : ℕ) : Measurable (jac c (n := m)) := by unfold jac; fun_prop
  have hjL := Complex.continuous_ofReal.measurable.comp
    ((hjac 2).comp (measurable_snd.fst : Measurable fun z : Shell n × (Shell 2 × Shell 3) => z.2.1))
  have hjR := Complex.continuous_ofReal.measurable.comp
    ((hjac 3).comp (measurable_snd.snd : Measurable fun z : Shell n × (Shell 2 × Shell 3) => z.2.2))
  have hk : Measurable k := measurable_originalMark A c a I J
  have hfa : AEStronglyMeasurable f (ν.prod μ) :=
    (((hjR.aestronglyMeasurable.mul hGa).star).mul
      (Complex.continuous_ofReal.measurable.comp (hk.comp measurable_snd)).aestronglyMeasurable).mul
      (hjL.aestronglyMeasurable.mul hFa)
  let U := pairTripleBranchAt a
  have hU : MeasurableSet U := by
    have hq : Measurable (fun q : Shell 3 => q ∘ markedOutputPermutation a) := by
      rw [measurable_pi_iff]
      intro j
      exact measurable_pi_apply _
    exact isOpen_pairTripleBranch.measurableSet.preimage (measurable_fst.prodMk (hq.comp measurable_snd))
  let wL (z : Shell 2 × Shell 3) := ENNReal.ofReal ((k z)^2) * ‖jac c z.1‖ₑ^2
  let wR : Shell 2 × Shell 3 → ℝ≥0∞ := U.indicator (fun z => ‖jac c z.2‖ₑ^2)
  have hwL : Measurable wL := (hk.pow_const 2).ennreal_ofReal.mul
    (((hjac 2).comp measurable_fst).enorm.pow_const 2)
  have hwR : Measurable wR := (((hjac 3).comp measurable_snd).enorm.pow_const 2).indicator hU
  have hdR : (μ.withDensity wR).map r ≤ D • volume := by
    unfold wR
    rw [withDensity_indicator hU]
    exact (hM a).2
  have hleft := weighted_square_lintegral_lt_top (κ := ν) (ρ := μ) hwL hlQ.measurable hC
    ((hM a).1 I J) hF
  have hright := weighted_square_lintegral_lt_top (κ := ν) (ρ := μ) hwR hrQ.measurable hD hdR hG
  let X (z : Shell n × (Shell 2 × Shell 3)) := wL z.2 * ‖F (z.1, l z.2)‖ₑ ^ 2
  let Y (z : Shell n × (Shell 2 × Shell 3)) := wR z.2 * ‖G (z.1, r z.2)‖ₑ ^ 2
  have hXa : AEMeasurable X (ν.prod μ) :=
    (hwL.comp measurable_snd).aemeasurable.mul (hFa.enorm.pow_const 2)
  refine ⟨hfa, hasFiniteIntegral_iff_enorm.mpr ?_⟩
  have hpoint : ∀ᵐ z ∂ν.prod μ, ‖f z‖ₑ ≤ X z + Y z := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := ν) (ν := μ)).ae
      (ae_originalMark_eq_zero_off_pairTripleBranchAt A c a I J)] with z hz
    by_cases hs : z.2 ∈ U
    · let q := ‖jac c z.2.1‖ * ‖F (z.1, l z.2)‖
      let p := ‖jac c z.2.2‖ * ‖G (z.1, r z.2)‖
      have hq₀ : 0 ≤ q := by unfold q; positivity
      have hp₀ : 0 ≤ p := by unfold p; positivity
      have hy : |k z.2| * q * p ≤ (k z.2)^2 * q^2 + p^2 := by
        have he : (|k z.2| * q)^2 = (k z.2)^2 * q^2 := by rw [mul_pow, sq_abs]
        rw [← he]
        nlinarith only [sq_nonneg (|k z.2| * q - p),
          mul_nonneg (mul_nonneg (abs_nonneg (k z.2)) hq₀) hp₀]
      have h := ENNReal.ofReal_le_ofReal hy
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (sq_nonneg _),
        ENNReal.ofReal_pow hq₀, ENNReal.ofReal_pow hp₀] at h
      have hl : ENNReal.ofReal q = ‖jac c z.2.1‖ₑ * ‖F (z.1, l z.2)‖ₑ := by
        unfold q
        rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
      have hr : ENNReal.ofReal p = ‖jac c z.2.2‖ₑ * ‖G (z.1, r z.2)‖ₑ := by
        unfold p
        rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
      rw [hl, hr, mul_pow, mul_pow] at h
      change ‖f z‖ₑ ≤ (ENNReal.ofReal ((k z.2)^2) * ‖jac c z.2.1‖ₑ^2) *
        ‖F (z.1, l z.2)‖ₑ^2 + wR z.2 * ‖G (z.1, r z.2)‖ₑ^2
      rw [show wR z.2 = ‖jac c z.2.2‖ₑ^2 from indicator_of_mem hs _]
      simp only [mul_assoc] at h ⊢
      convert h using 1
      rw [← ofReal_norm]
      simp only [f, spectator, invariant, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
      dsimp only [q, p, F, G, l, r]
      simp only [Real.norm_eq_abs]
      congr 1
      ring
    · have hk0 : k z.2 = 0 := hz hs
      simp [f, hk0]
  refine (lintegral_mono_ae hpoint).trans_lt ?_
  change (∫⁻ z, X z + Y z ∂ν.prod μ) < ∞
  rw [lintegral_add_left' hXa]
  exact ENNReal.add_lt_top.mpr ⟨hleft, hright⟩

/-- Exchange of the conserving measures supplies the reverse marked
spectator contraction for the conjugate-transposed block. -/
theorem integrable_originalMark_adjoint_spectator (p : Packets x) (A : CollisionData)
    (hA : A.ratio = ratio) (u v : x.H.E) {n : ℕ} (b : Spins n) :
    Integrable (fun z : Shell n × (Shell 3 × Shell 2) =>
      contraction (fun q p j i => conj (marked A c false p q i j))
        (spectator x u z.1 b) (spectator x v z.1 b) z.2)
      ((volume : Measure (Shell n)).prod (p.measure 3 2)) := by
  let ν := (volume : Measure (Shell n))
  let e : Shell n × (Shell 3 × Shell 2) → Shell n × (Shell 2 × Shell 3) :=
    Prod.map id Prod.swap
  have : SigmaFinite (p.measure 3 2) :=
    conservation_sigmaFinite (p.coarea 3 2 (by decide) (by decide))
  have : SigmaFinite (p.measure 2 3) :=
    conservation_sigmaFinite (p.coarea 2 3 (by decide) (by decide))
  have hs := conservation_swap_preserving (p.coarea 2 3 (by decide) (by decide))
    (p.coarea 3 2 (by decide) (by decide))
  have he : MeasurePreserving e (ν.prod (p.measure 3 2)) (ν.prod (p.measure 2 3)) :=
    (MeasurePreserving.id ν).prod hs
  let f (z : Shell n × (Shell 2 × Shell 3)) :=
    contraction (marked A c false) (spectator x v z.1 b) (spectator x u z.1 b) z.2
  have hf : Integrable f (ν.prod (p.measure 2 3)) := integrable_originalMark_spectator p A hA v u b
  let g := fun z => conj (f z)
  have hg : Integrable g (ν.prod (p.measure 2 3)) := by
    refine ⟨hf.aestronglyMeasurable.star, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    have hnorm (z : Shell n × (Shell 2 × Shell 3)) : ‖g z‖ₑ = ‖f z‖ₑ := by
      unfold g
      rw [← ofReal_norm, Complex.norm_conj, ofReal_norm]
    simp_rw [hnorm]
    exact hasFiniteIntegral_iff_enorm.mp hf.hasFiniteIntegral
  rw [← he.map_eq] at hg
  refine ((integrable_map_measure hg.aestronglyMeasurable he.measurable.aemeasurable).mp hg).congr ?_
  apply Eventually.of_forall
  intro z
  exact (contraction_adjoint (M := marked A c false)
    (N := fun q p j i => conj (marked A c false p q i j)) (fun _ _ _ _ => rfl)
    (spectator x v z.1 b) (spectator x u z.1 b) z.2.swap).symm

end QG.Scalar.Scattering
