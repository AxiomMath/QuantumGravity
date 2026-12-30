import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledRawSpectatorRow
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledProfileBounds

/-! Fixed-anchor integrability in the original raw mode measure. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Recognition FittedCartesianSymmetry Boson Removal
open private stageLegSet_finite from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledProfileBounds
open private norm_cis_delay measurable_cis_delay from QG.Scalar.Scattering.Delay.DelayPairPosition
open private fourierNormalization from QG.Scalar.Geometry.Dirichlet.Fourier

private theorem raw_memLp {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    (p m : ℕ) (v : H.E) :
    MemLp (fun z : Modes p × Modes m => raw (F.wave (p+m) v) z.1 z.2)
      2 ((dm p).prod (dm m)) :=
  ((sector_memLp (F.valid (p+m) v)).comp_measurePreserving (join_preserving p m)).const_mul _

private abbrev rawActiveCut (j p : ℕ) : Set (Modes p) :=
  Prod.fst ⁻¹' trialLegSet (unitBand j) p

private theorem rawActiveCut_finite (j p : ℕ) : dm p (rawActiveCut j p) < ⊤ := by
  rw [show rawActiveCut j p = trialLegSet (unitBand j) p ×ˢ (univ : Set (Spins p)) by
      ext z; simp [rawActiveCut], dm, prod_prod]
  exact ENNReal.mul_lt_top (stageLegSet_finite (j := j) p) (measure_lt_top _ _)

private theorem installedRawLift {A B S : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace S]
    {α : Measure A} {β : Measure B} {τ : Measure S}
    [SFinite α] [IsFiniteMeasure β] [SFinite τ] {f : A × S → ℂ}
    (hf : MemLp f 2 (α.prod τ)) :
    MemLp (fun z : (A × B) × S => f (z.1.1,z.2)) 2 ((α.prod β).prod τ) := by
  have h := ((measurePreserving_prodAssoc α τ β).symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id α).prod (measurePreserving_swap (μ := β) (ν := τ))).comp
      (measurePreserving_prodAssoc α β τ))
  exact (hf.comp_fst β).comp_measurePreserving h

private theorem boundedSupportedPair_integrable {A B S : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace S]
    {α : Measure A} {β : Measure B} {τ : Measure S}
    [SFinite α] [SFinite β] [SFinite τ]
    {U : Set A} {V : Set B} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hu : α U < ⊤) (hv : β V < ⊤)
    {f : A × S → ℂ} {g : B × S → ℂ}
    (hf : MemLp f 2 (α.prod τ)) (hg : MemLp g 2 (β.prod τ))
    {K : A × B → ℂ} {C : ℝ} (hm : Measurable K) (hb : ∀ z, ‖K z‖ ≤ C)
    (hs : ∀ z, K z ≠ 0 → z ∈ U ×ˢ V) :
    Integrable (fun z : (A × B) × S => K z.1 * conj (f (z.1.1,z.2)) * g (z.1.2,z.2))
      ((α.prod β).prod τ) := by
  let αU := α.restrict U
  let βV := β.restrict V
  let D := (U ×ˢ V) ×ˢ (univ : Set S)
  let F (z : (A × B) × S) := f (z.1.1,z.2)
  let G (z : (A × B) × S) := g (z.1.2,z.2)
  have hD : MeasurableSet D := (hU.prod hV).prod MeasurableSet.univ
  let : IsFiniteMeasure αU := ⟨by rw [Measure.restrict_apply_univ]; exact hu⟩
  let : IsFiniteMeasure βV := ⟨by rw [Measure.restrict_apply_univ]; exact hv⟩
  have hF : MemLp F 2 ((αU.prod βV).prod τ) :=
    installedRawLift (hf.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl))
  let J : (A × B) × S ≃ᵐ (B × A) × S :=
    MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl S)
  have hJ : MeasurePreserving J ((αU.prod βV).prod τ) ((βV.prod αU).prod τ) :=
    (measurePreserving_swap (μ := αU) (ν := βV)).prod (MeasurePreserving.id τ)
  have hg' : MemLp g 2 (βV.prod τ) :=
    hg.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hG' : MemLp (fun z : (B × A) × S => g (z.1.1,z.2)) 2 ((βV.prod αU).prod τ) :=
    installedRawLift hg'
  have hG : MemLp G 2 ((αU.prod βV).prod τ) := by
    change MemLp ((fun z : (B × A) × S => g (z.1.1,z.2)) ∘ J) 2 ((αU.prod βV).prod τ)
    exact hG'.comp_measurePreserving hJ
  have hp : Integrable (fun z => conj (F z) * G z) ((αU.prod βV).prod τ) :=
    hF.star.integrable_mul hG
  have hI : Integrable (fun z => K z.1 * conj (F z) * G z) ((αU.prod βV).prod τ) := by
    have h := hp.bdd_mul (hm.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun z => hb z.1)
    exact h.congr (ae_of_all _ fun z => (mul_assoc (K z.1) (conj (F z)) (G z)).symm)
  have he : ((α.prod β).prod τ).restrict D = (αU.prod βV).prod τ := by
    change ((α.prod β).prod τ).restrict ((U ×ˢ V) ×ˢ univ) = _
    rw [← prod_restrict, ← prod_restrict, restrict_univ]
  rw [← he] at hI
  exact ((integrable_indicator_iff hD).2 hI).congr (ae_of_all _ fun z => by
    by_cases hz : z ∈ D
    · exact indicator_of_mem hz _
    · rw [indicator_of_notMem hz]
      have hzero : K z.1 = 0 := by
        by_contra hn
        exact hz ⟨hs _ hn, mem_univ _⟩
      change 0 = K z.1 * conj (F z) * G z
      rw [hzero, zero_mul, zero_mul])

/-- A bounded measurable coefficient supported on the finite band of all
active modes has an absolutely integrable fixed-anchor raw pairing. -/
theorem installedRawRow_integrable {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    (j p n m : ℕ) {K : Modes p → Modes n → ℂ} (v w : H.E) {C : ℝ}
    (hm : Measurable (Function.uncurry K))
    (hb : ∀ a b, ‖K a b‖ ≤ C)
    (hs : ∀ a b, K a b ≠ 0 → a ∈ rawActiveCut j p ∧ b ∈ rawActiveCut j n) :
    Integrable (installedRawRowIntegrand (m := m) F K v w)
      (((dm p).prod (dm n)).prod (dm m)) :=
  boundedSupportedPair_integrable
    (measurable_fst (trialLegSet_measurable (unitBand_measurable j) p))
    (measurable_fst (trialLegSet_measurable (unitBand_measurable j) n))
    (rawActiveCut_finite j p) (rawActiveCut_finite j n)
    (raw_memLp F p m w) (raw_memLp F n m v) hm (fun z => hb z.1 z.2)
    (fun z => hs z.1 z.2)

variable {c : Constants} {j : ℕ} (B : Assignment j) {L : ℝ} (e : {e // e ∈ terms c B})

local notation "o" => Fintype.card (TrialNegativeSlots (Prod.fst (Subtype.val e)))
local notation "i" => Fintype.card (TrialPositiveSlots (Prod.fst (Subtype.val e)))

/-- The exact selected scattering position coefficient in the raw active mode order. -/
def einsteinRawPositionKernel (b : Space3) (u : Modes (o+2)) (v : Modes (i+2)) : ℂ :=
  einsteinPositionCoefficient c B (L := L) e b u.2 v.2 u.1 v.1

private theorem installedRawSpinKernel_measurable (p n : ℕ)
    (K : Spins p → Spins n → Shell p × Shell n → ℂ)
    (hm : ∀ a b, Measurable (K a b)) :
    Measurable (fun z : Modes p × Modes n => K z.1.2 z.2.2 (z.1.1,z.2.1)) := by
  let S (t : Spins p × Spins n) : Set (Modes p × Modes n) :=
    (fun z => (z.1.2,z.2.2)) ⁻¹' {t}
  have hSm (t : Spins p × Spins n) : MeasurableSet (S t) :=
    (measurable_fst.snd.prodMk measurable_snd.snd) (measurableSet_singleton t)
  have he (z : Modes p × Modes n) :
      (∑ t : Spins p × Spins n, (S t).indicator (fun z => K t.1 t.2 (z.1.1,z.2.1)) z) =
      K z.1.2 z.2.2 (z.1.1,z.2.1) := by
    rw [Finset.sum_eq_single (z.1.2,z.2.2)]
    · exact indicator_of_mem (show z ∈ S (z.1.2,z.2.2) from rfl) _
    · intro t _ ht
      have hn : z ∉ S t := fun h => ht (Eq.symm h)
      exact indicator_of_notMem hn _
    · simp
  simp_rw [← he]
  exact Finset.measurable_sum _ fun t _ =>
    ((hm t.1 t.2).comp (measurable_fst.fst.prodMk measurable_snd.fst)).indicator (hSm t)

private def BandKernel.rawPhaseKernel (P : BandKernel c j) (b : Space3)
    (u : Modes (P.o+2)) (v : Modes (P.i+2)) : ℂ :=
  (fourierNormalization : ℂ)^2 *
    cis ⟪b,(∑ t, v.1 t) - ∑ t, u.1 t⟫_ℝ * P.K u.2 v.2 (u.1,v.1)

private theorem installedShellSum_measurable (n : ℕ) :
    Measurable (fun u : Shell n => ∑ t, u t) :=
  Finset.measurable_sum _ fun t _ => measurable_pi_apply t

private theorem BandKernel.rawPhaseKernel_measurable (P : BandKernel c j) (b : Space3) :
    Measurable (fun z : Modes (P.o+2) × Modes (P.i+2) => P.rawPhaseKernel b z.1 z.2) := by
  let Z := Modes (P.o+2) × Modes (P.i+2)
  have hOut : Measurable (fun z : Z => ∑ t, z.1.1 t) :=
    (installedShellSum_measurable (P.o+2)).comp measurable_fst.fst
  have hIn : Measurable (fun z : Z => ∑ t, z.2.1 t) :=
    (installedShellSum_measurable (P.i+2)).comp measurable_snd.fst
  have hPhase := measurable_cis_delay (measurable_const.inner (hIn.sub hOut) :
    Measurable (fun z : Z => ⟪b,(∑ t, z.2.1 t) - ∑ t, z.1.1 t⟫_ℝ))
  exact (hPhase.const_mul ((fourierNormalization : ℂ)^2)).mul
    (installedRawSpinKernel_measurable (P.o+2) (P.i+2) P.K P.measurable)

private theorem BandKernel.rawPhaseKernel_support (P : BandKernel c j) (b : Space3)
    (u : Modes (P.o+2)) (v : Modes (P.i+2)) (h : P.rawPhaseKernel b u v ≠ 0) :
    u.1 ∈ trialLegSet (unitBand j) (P.o+2) ∧ v.1 ∈ trialLegSet (unitBand j) (P.i+2) := by
  have hn : P.K u.2 v.2 (u.1,v.1) ≠ 0 := fun hz =>
    h (by rw [BandKernel.rawPhaseKernel, hz, mul_zero])
  change (∀ t, u.1 t ∈ unitBand j) ∧ ∀ t, v.1 t ∈ unitBand j
  exact P.support u.2 v.2 (z := (u.1,v.1)) hn

private theorem BandKernel.rawPhaseKernel_integrable (P : BandKernel c j) (x : Realized c)
    (m : ℕ) (v w : x.H.E) (b : Space3) :
    Integrable (installedRawRowIntegrand (m := m) x.F (P.rawPhaseKernel b) v w)
      (((dm (P.o+2)).prod (dm (P.i+2))).prod (dm m)) := by
  let C := ‖((fourierNormalization : ℂ)^2)‖ * P.C
  refine installedRawRow_integrable x.F j (P.o+2) (P.i+2) m
    (K := P.rawPhaseKernel b) v w (C := C) (P.rawPhaseKernel_measurable b) ?_ (P.rawPhaseKernel_support b)
  intro u t
  rw [BandKernel.rawPhaseKernel, norm_mul, norm_mul, norm_cis_delay, mul_one]
  exact mul_le_mul_of_nonneg_left (P.bound u.2 t.2 (u.1,t.1)) (norm_nonneg _)

private theorem einsteinRawPositionKernel_eq (hL : 0 < L) (b : Space3) :
    einsteinRawPositionKernel B (L := L) e b = (einsteinKernel c B hL e).rawPhaseKernel b := by
  funext u t
  exact einsteinPositionCoefficient_eq c B e hL b u.2 t.2 u.1 t.1

theorem einsteinRawPositionKernel_support (hL : 0 < L) (b : Space3)
    (u : Modes (o+2)) (v : Modes (i+2)) (h : einsteinRawPositionKernel B (L := L) e b u v ≠ 0) :
    u.1 ∈ trialLegSet (unitBand j) (o+2) ∧ v.1 ∈ trialLegSet (unitBand j) (i+2) := by
  rw [einsteinRawPositionKernel_eq B e hL b] at h
  exact BandKernel.rawPhaseKernel_support (einsteinKernel c B hL e) b u v h

theorem einsteinRawPositionKernel_integrable (hL : 0 < L) (x : Realized c)
    (m : ℕ) (v w : x.H.E) (b : Space3) :
    Integrable (installedRawRowIntegrand (m := m) x.F
      (einsteinRawPositionKernel B (L := L) e b) v w)
      (((dm (o+2)).prod (dm (i+2))).prod (dm m)) := by
  rw [einsteinRawPositionKernel_eq B e hL b]
  exact (einsteinKernel c B hL e).rawPhaseKernel_integrable x m v w b

end QG.Scalar.Scattering.ParticleCalibration
