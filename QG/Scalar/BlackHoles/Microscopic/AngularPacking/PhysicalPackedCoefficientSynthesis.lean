import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonResidualCoefficients
import QG.Scalar.BlackHoles.Records.Outgoing.RotorFubini
import Mathlib.MeasureTheory.Function.Holder

/-! Whole-section Hilbert-valued synthesis for the physical packed clock. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw (Shape41 clockLeave)
open QG.Canonical QG.Canonical.PolygonView
open QG.Canonical.BH.IdleLaw
  (Opening Feed RecoilSpace polygonMeasure fieldContinued waveCoefficient clockRadial)
open scoped Classical ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalPackedCoefficientSynthesis

open private eLpNorm_two_pow memLp_two_iff from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceFubini
open QG.Scalar.Records.RotorFubini (ae_memLp_fibreSection productFubini ae_productFubini_coe)

private abbrev positiveMeasure : Measure ℝ := volume.restrict (Ioi 0)

private theorem conj_memLp {key : Wave} (hk : MemLp key 2 positiveMeasure) :
    MemLp (fun η => conj (key η)) 2 positiveMeasure := by
  apply hk.congr_norm
    (Complex.continuous_conj.comp_aestronglyMeasurable hk.aestronglyMeasurable)
  exact Eventually.of_forall fun η => (Complex.norm_conj (key η)).symm

section Key

variable {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Integrate a Hilbert-valued section against a single original radial key. -/
def keyIntegral (key : Wave) (f : ℝ → E) : E :=
  ∫ η in Ioi (0 : ℝ), conj (key η) • f η

theorem keyIntegral_probe {key : Wave} (hk : MemLp key 2 positiveMeasure)
    {f : ℝ → E} (hf : MemLp f 2 positiveMeasure) (w : E) :
    ⟪w,keyIntegral key f⟫_ℂ = waveGram key (fun η => ⟪w,f η⟫_ℂ) := by
  have hi : Integrable (fun η => conj (key η) • f η) positiveMeasure :=
    memLp_one_iff_integrable.mp ((conj_memLp hk).smul hf)
  change (innerSL ℂ w) (∫ η, conj (key η) • f η ∂positiveMeasure) =
    ∫ η, conj (key η) * ⟪w,f η⟫_ℂ ∂positiveMeasure
  rw [← (innerSL ℂ w).integral_comp_comm hi]
  simp only [innerSL_apply_apply, inner_smul_right]

omit [CompleteSpace E] in
theorem keyIntegral_enorm_le {key : Wave} (hk : MemLp key 2 positiveMeasure)
    {f : ℝ → E} (hf : MemLp f 2 positiveMeasure) :
    ‖keyIntegral key f‖ₑ ≤ eLpNorm key 2 positiveMeasure * eLpNorm f 2 positiveMeasure := by
  let k : ℝ → ℂ := fun η => conj (key η)
  have hC : eLpNorm k 2 positiveMeasure = eLpNorm key 2 positiveMeasure :=
    eLpNorm_congr_norm_ae (conj_memLp hk).aestronglyMeasurable hk.aestronglyMeasurable
      (Eventually.of_forall fun η => Complex.norm_conj (key η))
  calc
    ‖keyIntegral key f‖ₑ ≤ ∫⁻ η, ‖k η • f η‖ₑ ∂positiveMeasure :=
      enorm_integral_le_lintegral_enorm _
    _ = eLpNorm (k • f) 1 positiveMeasure :=
      (eLpNorm_one_eq_lintegral_enorm
        ((conj_memLp hk).aestronglyMeasurable.smul hf.aestronglyMeasurable)).symm
    _ ≤ eLpNorm k 2 positiveMeasure * eLpNorm f 2 positiveMeasure :=
      eLpNorm_smul_le_mul_eLpNorm (conj_memLp hk).aestronglyMeasurable hf.aestronglyMeasurable
    _ = _ := by rw [hC]

omit [CompleteSpace E] in
/-- The square of the one-key bound integrated over the external section variables. -/
theorem keyIntegral_energy_le {μ : Measure A} {key : Wave} (hk : MemLp key 2 positiveMeasure)
    {F : A × ℝ → E} (hF : MemLp F 2 (μ.prod positiveMeasure)) :
    (∫⁻ a, ‖keyIntegral key (fun η => F (a, η))‖ₑ ^ (2 : ℕ) ∂μ) ≤
      eLpNorm key 2 positiveMeasure ^ (2 : ℕ) *
        (∫⁻ q, ‖F q‖ₑ ^ (2 : ℕ) ∂μ.prod positiveMeasure) := by
  have hbound : ∀ᵐ a ∂μ, ‖keyIntegral key (fun η => F (a, η))‖ₑ ^ (2 : ℕ) ≤
      eLpNorm key 2 positiveMeasure ^ (2 : ℕ) *
        (∫⁻ η, ‖F (a, η)‖ₑ ^ (2 : ℕ) ∂positiveMeasure) := by
    filter_upwards [ae_memLp_fibreSection hF] with a ha
    rw [← eLpNorm_two_pow ha.aestronglyMeasurable, ← mul_pow]
    exact pow_le_pow_left' (keyIntegral_enorm_le hk ha) 2
  calc
    _ ≤ ∫⁻ a, eLpNorm key 2 positiveMeasure ^ (2 : ℕ) *
          (∫⁻ η, ‖F (a, η)‖ₑ ^ (2 : ℕ) ∂positiveMeasure) ∂μ :=
      lintegral_mono_ae hbound
    _ = _ := by
      rw [lintegral_const_mul' _ _ (by finiteness),
        lintegral_prod _ (hF.aestronglyMeasurable.enorm.pow_const _)]

omit [CompleteSpace E] in
theorem keyIntegral_memLp {μ : Measure A} {key : Wave} (hk : MemLp key 2 positiveMeasure)
    {F : A × ℝ → E} (hF : MemLp F 2 (μ.prod positiveMeasure)) :
    MemLp (fun a => keyIntegral key (fun η => F (a, η))) 2 μ := by
  have hm : AEStronglyMeasurable (fun a => keyIntegral key (fun η => F (a, η))) μ :=
    (((conj_memLp hk).aestronglyMeasurable.comp_snd (μ := μ)).smul
      hF.aestronglyMeasurable).integral_prod_right'
  exact (memLp_two_iff hm).mpr ((keyIntegral_energy_le hk hF).trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top hk.eLpNorm_lt_top)
      ((memLp_two_iff hF.aestronglyMeasurable).mp hF)))

end Key

private theorem tensor_memLp {A C E : Type*} [MeasurableSpace A] [MeasurableSpace C]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {μ : Measure A} {ν : Measure C}
    [SFinite μ] [SFinite ν] {U : A → E} {v : C → ℂ}
    (hU : MemLp U 2 μ) (hv : MemLp v 2 ν) :
    MemLp (fun q : A × C => v q.2 • U q.1) 2 (μ.prod ν) := by
  have hm : AEStronglyMeasurable (fun q : A × C => v q.2 • U q.1) (μ.prod ν) :=
    hv.aestronglyMeasurable.comp_snd.smul hU.aestronglyMeasurable.comp_fst
  apply (memLp_two_iff hm).mpr
  simp only [enorm_smul, mul_pow, mul_comm (‖v _‖ₑ ^ (2 : ℕ))]
  rw [lintegral_prod_mul (hU.aestronglyMeasurable.enorm.pow_const _)
    (hv.aestronglyMeasurable.enorm.pow_const _)]
  exact ENNReal.mul_lt_top ((memLp_two_iff hU.aestronglyMeasurable).mp hU)
    ((memLp_two_iff hv.aestronglyMeasurable).mp hv)

section Physical

open PhysicalPolygonRead (Coefficients)
open PhysicalPolygonResidualCoefficients (CoefficientIdentity)
open private polygon_nested_of_ae from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonResidualSupport

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {s : QG.ScalarModel.BH.IdleLaw.Setting}
  {P : Opening B s} {b : Radius} {p : Body.Calibration b}

private abbrev frameMomentum (μ : Measure Mat3) := μ.prod (volume : Measure Space3)

private theorem reorderRecoil_preserving (μ : Measure Mat3) [SFinite μ] :
    MeasurePreserving (fun q : (Mat3 × Space3) × ℝ => (q.1.1, q.2, q.1.2))
      ((frameMomentum μ).prod (volume : Measure ℝ)) (μ.prod (volume : Measure Four)) :=
  ((MeasurePreserving.id μ).prod (Measure.measurePreserving_swap
    (μ := (volume : Measure Space3)) (ν := (volume : Measure ℝ)))).comp
    (measurePreserving_prodAssoc μ (volume : Measure Space3) (volume : Measure ℝ))

private def guarded (s : QG.ScalarModel.BH.IdleLaw.Setting) (R : Mat3 × Four → x.H.E) (q : (Mat3 × Space3) × ℝ) : x.H.E :=
  if ‖q.1.2‖ ≤ r s.1 ^ (3/4 : ℝ) then R (q.1.1, q.2, q.1.2) else 0

private theorem guarded_memLp {μ : Measure Mat3} [SFinite μ] {R : Mat3 × Four → x.H.E}
    (hR : MemLp R 2 (μ.prod volume)) :
    MemLp (guarded s R) 2 ((frameMomentum μ).prod positiveMeasure) := by
  have h := (hR.comp_measurePreserving (reorderRecoil_preserving μ)).indicator
    (((measurable_fst.snd.norm) measurableSet_Iic).nullMeasurableSet :
      NullMeasurableSet {q : (Mat3 × Space3) × ℝ | ‖q.1.2‖ ≤ r s.1 ^ (3/4 : ℝ)}
        ((frameMomentum μ).prod (volume : Measure ℝ)))
  have h' : MemLp (guarded s R) 2 ((frameMomentum μ).prod (volume : Measure ℝ)) := h
  have he := Measure.prod_restrict (μ := frameMomentum μ) (ν := (volume : Measure ℝ))
    univ (Ioi (0 : ℝ))
  rw [Measure.restrict_univ] at he
  exact he ▸ h'.restrict _

/-- The Hilbert-valued coefficient of one radial key with the physical recoil cut. -/
def recoilKey (P : Opening B s) (R : Mat3 × Four → x.H.E) (j : Fin P.packed.n)
    (gk : Mat3 × Space3) : x.H.E :=
  keyIntegral (P.packed.key j) (fun η => guarded s R (gk, η))

theorem recoilKey_memLp (P : Opening B s) {R : Mat3 × Four → x.H.E}
    (hR : MemLp R 2 (P.frame.μ.prod volume)) (j : Fin P.packed.n)
    (hkey : MemLp (P.packed.key j) 2 positiveMeasure) :
    MemLp (recoilKey P R j) 2 (frameMomentum P.frame.μ) := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  exact keyIntegral_memLp hkey (guarded_memLp hR)

/-- The Haar-and-momentum squared norm costs at most the squared norm of
the original key times that of the full recoil field. -/
theorem recoilKey_energy_le (P : Opening B s) {R : Mat3 × Four → x.H.E}
    (hR : MemLp R 2 (P.frame.μ.prod volume)) (j : Fin P.packed.n)
    (hkey : MemLp (P.packed.key j) 2 positiveMeasure) :
    (∫⁻ gk, ‖recoilKey P R j gk‖ₑ ^ (2 : ℕ) ∂frameMomentum P.frame.μ) ≤
      eLpNorm (P.packed.key j) 2 positiveMeasure ^ (2 : ℕ) *
        (∫⁻ q, ‖R q‖ₑ ^ (2 : ℕ) ∂P.frame.μ.prod volume) := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  let μ := frameMomentum P.frame.μ
  let reorder (q : (Mat3 × Space3) × ℝ) : Mat3 × Four := (q.1.1,q.2,q.1.2)
  have hp : MeasurePreserving reorder (μ.prod (volume : Measure ℝ)) (P.frame.μ.prod volume) :=
    reorderRecoil_preserving P.frame.μ
  have hMap : (∫⁻ q, ‖R (reorder q)‖ₑ ^ (2 : ℕ) ∂μ.prod volume) =
      ∫⁻ q, ‖R q‖ₑ ^ (2 : ℕ) ∂P.frame.μ.prod volume := by
    have hm : AEMeasurable (fun q => ‖R q‖ₑ ^ (2 : ℕ)) (Measure.map reorder (μ.prod volume)) :=
      hp.map_eq.symm ▸ hR.aestronglyMeasurable.enorm.pow_const _
    have hEq := lintegral_map' hm hp.measurable.aemeasurable
    rw [hp.map_eq] at hEq
    exact hEq.symm
  have hCut : (∫⁻ q, ‖guarded s R q‖ₑ ^ (2 : ℕ) ∂μ.prod positiveMeasure) ≤
      ∫⁻ q, ‖R q‖ₑ ^ (2 : ℕ) ∂P.frame.μ.prod volume := by
    rw [← hMap]
    apply lintegral_mono' (Measure.prod_mono (le_refl μ) Measure.restrict_le_self)
    intro q
    by_cases hq : ‖q.1.2‖ ≤ r s.1 ^ (3/4 : ℝ)
    · simp [guarded, hq, reorder]
    · simp [guarded, hq]
  apply (keyIntegral_energy_le hkey (guarded_memLp (s := s) hR)).trans
  gcongr

private theorem shape_memLp {a : Shape41 → ℂ} {ρ : ℝ}
    (h : Continuous a) (hS : ∃ y, tsupport a ⊆ Metric.ball y ρ) : MemLp a 2 volume := by
  obtain ⟨y, hy⟩ := hS
  exact h.memLp_of_hasCompactSupport
    ((isCompact_closedBall y ρ).of_isClosed_subset (isClosed_tsupport _) (hy.trans Metric.ball_subset_closedBall))

/-- The scalar response of one packed key, with the original live pulses
and shape digits or the departed phase and shape. -/
def keyShape (P : Opening B s) (z : Slot) (e : PartnerFrame.Signs) (j : Fin P.packed.n)
    (ζ : ℝ) (y : Shape41) : ℂ :=
  match z with
  | .resident axis _ _ => P.polygonShapes.liveWave axis e (P.packed.key j) ζ y
  | .departed axis a => clockLeave P.d a ζ * P.packed.key j ζ * P.polygonShapes.spent axis e a y

theorem keyShape_memLp (P : Opening B s) (z : Slot) (e : PartnerFrame.Signs) (j : Fin P.packed.n)
    (hkey : MemLp (P.packed.key j) 2 volume) :
    MemLp (fun q : ℝ × Shape41 => keyShape P z e j q.1 q.2) 2 (volume.prod volume) := by
  cases z with
  | resident axis n l =>
    change MemLp (fun q : ℝ × Shape41 =>
      ∑ k, ∑ i, waveGram (P.packed.v k i) (P.packed.key j) * P.packed.pulse k q.1 *
        P.polygonShapes.live axis e k i q.2) 2 (volume.prod volume)
    refine memLp_finsetSum Finset.univ fun k _ => memLp_finsetSum Finset.univ fun i _ => ?_
    have hp := (P.packed.middle k).1.1
    have hPulse : MemLp (P.packed.pulse k) 2 volume :=
      (hp.1 0).continuous.memLp_of_hasCompactSupport hp.2.1
    have hLive := P.polygonShapes.liveLaw axis e k i
    have hShape := shape_memLp (hLive.1 0).continuous hLive.2.2.1
    have h := tensor_memLp (hPulse.const_smul (waveGram (P.packed.v k i) (P.packed.key j))) hShape
    exact h.ae_eq (Eventually.of_forall fun q => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  | departed axis a =>
    have hSpent := P.polygonShapes.spentLaw axis e a
    have hShape := shape_memLp (hSpent.1 0).continuous hSpent.2.2.1
    have hPhase : Continuous (clockLeave P.d a) := by
      unfold clockLeave cis
      fun_prop
    have hRad : MemLp (fun ζ => clockLeave P.d a ζ * P.packed.key j ζ) 2 volume := by
      apply hkey.congr_norm (hPhase.aestronglyMeasurable.mul hkey.aestronglyMeasurable)
      exact Eventually.of_forall fun ζ => by
        change ‖P.packed.key j ζ‖ = ‖clockLeave P.d a ζ * P.packed.key j ζ‖
        rw [norm_mul, show ‖clockLeave P.d a ζ‖ = 1 from Complex.norm_exp_I_mul_ofReal _, one_mul]
    exact (tensor_memLp hRad hShape).ae_eq
      (Eventually.of_forall fun q => by simp only [keyShape, smul_eq_mul]; ring)

private theorem gram_sum {ι : Type*} [Fintype ι] {W : Wave} {K : ι → Wave}
    (hW : MemLp W 2 positiveMeasure) (hK : ∀ i, MemLp (K i) 2 positiveMeasure)
    (a : ι → ℂ) :
    waveGram W (∑ i, a i • K i) = ∑ i, a i * waveGram W (K i) := by
  have h (i : ι) : Integrable (fun η => conj (W η) * K i η) positiveMeasure :=
    memLp_one_iff_integrable.mp ((conj_memLp hW).fun_mul (hK i))
  change (∫ η, conj (W η) * (∑ i, a i • K i) η ∂positiveMeasure) = _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [Finset.mul_sum, mul_left_comm (conj (W _))]
  rw [integral_finsetSum _ (fun i _ => (h i).const_mul (a i))]
  simp only [integral_const_mul, waveGram]

/-- The original packed projection expands into the same one-key responses
on both branches of `clockRadial`. -/
theorem clockRadial_eq_sum (P : Opening B s) (z : Slot) (e : PartnerFrame.Signs)
    (hkey : ∀ j, MemLp (P.packed.key j) 2 positiveMeasure) (u : Wave) (ζ : ℝ) (y : Shape41) :
    clockRadial P z e u ζ y =
      ∑ j, keyShape P z e j ζ y * waveGram (P.packed.key j) u := by
  cases z with
  | resident axis n l =>
    simp only [clockRadial, keyShape, Shapes.liveWave]
    have hGram (k : Fin P.packed.bins) (i : Fin (P.packed.size k)) :
        waveGram (P.packed.v k i) (∑ j, waveGram (P.packed.key j) u • P.packed.key j) =
          ∑ j, waveGram (P.packed.key j) u * waveGram (P.packed.v k i) (P.packed.key j) :=
      gram_sum (((P.packed.columns k).2.1 i).1.restrict (Ioi 0)) hkey _
    simp_rw [hGram, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  | departed axis a =>
    simp only [clockRadial, keyShape, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

/-- A joint representative of the Fourier-transformed continuations in the
same `RecoilSpace` classes as the actual incoming sections. -/
structure JointContinuation (G : Feed p P) (v : x.H.E) (z : Slot) where
  input : Mat3 → PartnerFrame.Signs → RecoilSpace x.H
  transform : PartnerFrame.Signs → Mat3 × Four → x.H.E
  square : ∀ a, MemLp (transform a) 2 (P.frame.μ.prod (volume : Measure Four))
  section_ae : ∀ᵐ g ∂P.frame.μ, ∀ a, ⇑(input g a) =ᵐ[volume] fieldContinued G v g a z
  transform_ae : ∀ᵐ g ∂P.frame.μ, ∀ a,
    (fun q => transform a (g,q)) =ᵐ[volume] G.recoil.fourier (input g a)

set_option maxHeartbeats 700000 in
/-- Joint square integrability of the actual input continuation gives a
joint representative of its exact fibrewise unitary recoil transform. -/
def jointContinuation (G : Feed p P) (v : x.H.E) (z : Slot)
    (h : ∀ a : PartnerFrame.Signs,
      MemLp (fun q : Mat3 × Four => fieldContinued G v q.1 a z q.2) 2
        (P.frame.μ.prod (volume : Measure Four))) : JointContinuation G v z := by
  let ν : Measure Four := volume
  let : IsSeparable ν := isSeparable_of_sigmaFinite _
  let T := productFubini (V := x.H.E) P.frame.μ ν
  let S (a : PartnerFrame.Signs) : Lp x.H.E 2 (P.frame.μ.prod ν) := (h a).toLp _
  let U (a : PartnerFrame.Signs) : Lp (RecoilSpace x.H) 2 P.frame.μ := T (S a)
  let L : RecoilSpace x.H →L[ℂ] RecoilSpace x.H :=
    G.recoil.fourier.toLinearIsometry.toContinuousLinearMap
  let W (a : PartnerFrame.Signs) : Lp (RecoilSpace x.H) 2 P.frame.μ :=
    L.compLpL 2 P.frame.μ (U a)
  let R (a : PartnerFrame.Signs) : Lp x.H.E 2 (P.frame.μ.prod ν) := T.symm (W a)
  refine ⟨fun g a => U a g, fun a => ⇑(R a), fun a => Lp.memLp (R a), ?_, ?_⟩
  · apply ae_all_iff.mpr
    intro a
    filter_upwards [ae_productFubini_coe (S a),
      Measure.ae_ae_eq_curry_of_prod ((h a).coeFn_toLp)] with g hg hs
    exact hg.trans hs
  · apply ae_all_iff.mpr
    intro a
    have hR := ae_productFubini_coe (R a)
    change ∀ᵐ g ∂P.frame.μ, ⇑(T (R a) g) =ᵐ[ν] fun q => R a (g,q) at hR
    rw [show T (R a) = W a from T.apply_symm_apply _] at hR
    filter_upwards [hR, L.coeFn_compLpL (U a)] with g hg hw
    change W a g = L (U a g) at hw
    rw [hw] at hg
    exact hg.symm

private theorem recoilKey_probe (G : Feed p P) {v : x.H.E} {z : Slot}
    (U : JointContinuation G v z) (a : PartnerFrame.Signs) (j : Fin P.packed.n)
    (hkey : MemLp (P.packed.key j) 2 positiveMeasure) :
    ∀ᵐ g ∂P.frame.μ, ∀ᵐ k : Space3 ∂volume, ∀ w : x.H.E,
      ⟪w,recoilKey P (U.transform a) j (g,k)⟫_ℂ =
        waveGram (P.packed.key j) (waveCoefficient G w (U.input g a) k) := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  have hSlice := Measure.ae_ae_of_ae_prod (ae_memLp_fibreSection (guarded_memLp (s := s) (U.square a)))
  filter_upwards [hSlice, U.transform_ae] with g hg hR
  have h := (Measure.measurePreserving_swap (μ := (volume : Measure Space3))
    (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae (hR a)
  filter_upwards [hg, Measure.ae_ae_of_ae_prod h] with k hk hm w
  rw [recoilKey, keyIntegral_probe hkey hk]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hm] with η hη
  change U.transform a (g,η,k) = G.recoil.fourier (U.input g a) (η,k) at hη
  by_cases hc : ‖k‖ ≤ r s.1 ^ (3/4 : ℝ)
  · simp only [guarded, waveCoefficient, hc, ite_true, hη]
  · simp only [guarded, waveCoefficient, hc, ite_false, inner_zero_right]

/-- The finite signed synthesis on the original polygon coordinates. -/
def synthesis (P : Opening B s) (z : Slot) (R : PartnerFrame.Signs → Mat3 × Four → x.H.E)
    (q : PhysicalPolygonRead.Base) : x.H.E :=
  ∑ e : PartnerFrame.Signs, ∑ b : Bool, PartnerEntry.scalarFourier e b •
    ∑ j, keyShape P z e j q.2.2.1 q.2.2.2 • recoilKey P (R (e.1,b)) j (q.1,q.2.1)

set_option maxHeartbeats 500000 in
theorem synthesis_memLp (P : Opening B s) (z : Slot)
    {R : PartnerFrame.Signs → Mat3 × Four → x.H.E}
    (hR : ∀ a, MemLp (R a) 2 (P.frame.μ.prod volume))
    (hkey : ∀ j, MemLp (P.packed.key j) 2 volume) :
    MemLp (synthesis P z R) 2 (polygonMeasure P.frame.μ) := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  let μk := frameMomentum P.frame.μ
  let ν : Measure (ℝ × Shape41) := volume.prod volume
  let m := polygonMeasure P.frame.μ
  let regroup (q : PhysicalPolygonRead.Base) : (Mat3 × Space3) × (ℝ × Shape41) :=
    ((q.1,q.2.1),q.2.2)
  have hp : MeasurePreserving regroup m (μk.prod ν) :=
    (measurePreserving_prodAssoc P.frame.μ (volume : Measure Space3) ν).symm
  let term (e : PartnerFrame.Signs) (b : Bool) (j : Fin P.packed.n)
      (q : (Mat3 × Space3) × (ℝ × Shape41)) : x.H.E :=
    keyShape P z e j q.2.1 q.2.2 • recoilKey P (R (e.1,b)) j q.1
  have hTerm (e : PartnerFrame.Signs) (b : Bool) (j : Fin P.packed.n) :
      MemLp (term e b j ∘ regroup) 2 m := by
    have hProd : MemLp (term e b j) 2 (μk.prod ν) :=
      tensor_memLp (recoilKey_memLp P (hR (e.1,b)) j ((hkey j).restrict (Ioi 0)))
        (keyShape_memLp P z e j (hkey j))
    exact hProd.comp_measurePreserving hp
  let bySign (e : PartnerFrame.Signs) (b : Bool) (q : PhysicalPolygonRead.Base) : x.H.E :=
    PartnerEntry.scalarFourier e b • ∑ j, term e b j (regroup q)
  have hSign (e : PartnerFrame.Signs) (b : Bool) : MemLp (bySign e b) 2 m := by
    have hSum : MemLp (fun q => ∑ j, term e b j (regroup q)) 2 m :=
      memLp_finsetSum (f := fun j => term e b j ∘ regroup) Finset.univ (fun j _ => hTerm e b j)
    exact hSum.const_smul (PartnerEntry.scalarFourier e b)
  have hSignSum (e : PartnerFrame.Signs) : MemLp (fun q => ∑ b, bySign e b q) 2 m :=
    memLp_finsetSum (f := bySign e) Finset.univ (fun b _ => hSign e b)
  have hAll : MemLp (fun q => ∑ e, ∑ b, bySign e b q) 2 m :=
    memLp_finsetSum (f := fun e q => ∑ b, bySign e b q) Finset.univ (fun e _ => hSignSum e)
  exact hAll

/-- The synthesized whole-section coefficient in the physical polygon Hilbert space. -/
def coefficient (G : Feed p P) {v : x.H.E} {z : Slot} (U : JointContinuation G v z)
    (hkey : ∀ j, MemLp (P.packed.key j) 2 volume) : Coefficients P :=
  (synthesis_memLp P z U.square hkey).toLp (synthesis P z U.transform)

/-- The physical packed coefficient satisfies the exact canonical probe clause
before any comparison with the row Gram or installed insertion. -/
theorem coefficient_identity (G : Feed p P) {v : x.H.E} {z : Slot}
    (U : JointContinuation G v z) (hkey : ∀ j, MemLp (P.packed.key j) 2 volume) :
    CoefficientIdentity G v z (coefficient G U hkey) := by
  have hK : ∀ᵐ g ∂P.frame.μ, ∀ a j, ∀ᵐ k : Space3 ∂volume, ∀ w : x.H.E,
      ⟪w,recoilKey P (U.transform a) j (g,k)⟫_ℂ =
        waveGram (P.packed.key j) (waveCoefficient G w (U.input g a) k) := by
    exact ae_all_iff.mpr fun a => ae_all_iff.mpr fun j =>
      recoilKey_probe G U a j ((hkey j).restrict (Ioi 0))
  have hRep := polygon_nested_of_ae (synthesis_memLp P z U.square hkey).coeFn_toLp
  filter_upwards [U.section_ae, hK, hRep] with g hg hKg hV
  refine ⟨U.input g, hg, fun w => ?_⟩
  have hKeys := ae_all_iff.mpr fun a => ae_all_iff.mpr (hKg a)
  filter_upwards [hV, hKeys] with k hk hKk
  filter_upwards [hk] with ζ hζ
  filter_upwards [hζ] with y hy
  rw [show coefficient G U hkey (g,k,ζ,y) = synthesis P z U.transform (g,k,ζ,y) from hy]
  simp only [synthesis, inner_sum, inner_smul_right]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun b _ => ?_
  rw [clockRadial_eq_sum P z e (fun j => (hkey j).restrict (Ioi 0))]
  exact congrArg (PartnerEntry.scalarFourier e b * ·)
    (Finset.sum_congr rfl fun j _ => congrArg (keyShape P z e j ζ y * ·) (hKk (e.1,b) j w))

/-- The bare physical coefficient identity follows from joint square
integrability of the actual continuations and the packed keys. -/
theorem exists_coefficient (G : Feed p P) (v : x.H.E) (z : Slot)
    (h : ∀ a : PartnerFrame.Signs,
      MemLp (fun q : Mat3 × Four => fieldContinued G v q.1 a z q.2) 2
        (P.frame.μ.prod (volume : Measure Four)))
    (hkey : ∀ j, MemLp (P.packed.key j) 2 volume) :
    ∃ V : Coefficients P, CoefficientIdentity G v z V :=
  ⟨coefficient G (jointContinuation G v z h) hkey,
    coefficient_identity G (jointContinuation G v z h) hkey⟩

end Physical

end QG.Scalar.Microscopic.PhysicalPackedCoefficientSynthesis
