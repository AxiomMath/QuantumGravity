import QG.ScalarModel.BlackHoles.Harvest
import QG.Witness.Global
import QG.Witness.Amplification
import QG.Spectral.Forms

/-! Exchange conditions for Theorem 16(v). The ordinary exchange and its Wick conjugate
keep the field and the memory in one output. Each setting bills the actual input and a
separate vacuum input using the same free charge on the complete apparatus. -/

noncomputable section

open MeasureTheory
open scoped Classical ENNReal InnerProductSpace

namespace QG.Canonical.ExchangeAdmission

open QG.ScalarModel QG.ScalarModel.BH.Body QG.ScalarModel.Null
open QG.Recognition QG.Witness

variable {c : Constants} {x : Realized c} {F : BH.Barrier} {R T a₁ a₂ : ℝ}
  {s : Span F} {l : Catch s R T a₁ a₂} {H : Harmonics}
  (W : Swap x H l)

private theorem startInner (u v : x.H.E) : ⟪W.start u, W.start v⟫_ℂ = ⟪u,v⟫_ℂ := by
  rw [Swap.start, Swap.start, W.kit.split.inner, W.unit, ite_eq_left rfl, mul_one]

private theorem startInnerExt {u v : W.kit.H.E}
    (h : ∀ a b, ⟪u, W.kit.split.pair a b⟫_ℂ = ⟪v, W.kit.split.pair a b⟫_ℂ) : u = v := by
  have eq : innerSL ℂ u = innerSL ℂ v := by
    apply ContinuousLinearMap.ext_on W.kit.split.full
    rintro _ ⟨a, b, rfl⟩
    exact h a b
  exact ext_inner_right ℂ fun z => DFunLike.congr_fun eq z

/-- Put the field beside this exchange's number vacuum. -/
def startIso : Iso x.H W.kit.H where
  toFun := W.start
  map_add' u v := by
    apply startInnerExt W
    intro a b
    simp [Swap.start, W.kit.split.inner, add_mul]
  map_smul' k v := by
    apply startInnerExt W
    intro a b
    simp only [RingHom.id_apply, Swap.start, W.kit.split.inner, inner_smul_left, mul_assoc]
  norm_map' v := by
    change ‖W.start v‖ = ‖v‖
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (W.start v), norm_eq_sqrt_re_inner (𝕜 := ℂ) v,
      startInner]

private theorem liftPhaseAdjoint {A B K : Hilbert} (S : Split A B K) (U : Unitary A A) :
    (S.left.pull (unitaryOp U)).adjoint = S.left.pull (unitaryOp U.symm) := by
  rw [← pullAdjoint S.left.toOperation]
  exact congrArg S.left.pull U.adjoint_eq_symm

private def liftPhase {A B K : Hilbert} (S : Split A B K) (U : Unitary A A) : Iso K K where
  toLinearMap := (S.left.pull (unitaryOp U)).toLinearMap
  norm_map' := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mpr (by
    rw [liftPhaseAdjoint]
    apply ContinuousLinearMap.ext_on S.full
    rintro _ ⟨a, b, rfl⟩
    simp only [ContinuousLinearMap.comp_apply, S.first, one_apply_eq_self]
    exact congrArg (fun v => S.pair v b) (U.symm_apply_apply a))

/-- Both branches act coherently on all inputs to the fixed memory vacuum. -/
def finishIso (physical : Bool) : Iso x.H W.kit.H :=
  if physical then
    (liftPhase W.kit.split W.phase).comp
      (W.W.toLinearIsometry.comp ((liftPhase W.kit.split W.phase.symm).comp (startIso W)))
  else W.W.toLinearIsometry.comp (startIso W)

theorem finishIso_apply (physical : Bool) (v : x.H.E) :
    finishIso W physical v = W.finish physical v := by
  cases physical
  · rfl
  · simp only [finishIso, Swap.finish, ite_true, liftPhaseAdjoint]
    rfl

theorem startNorm (v : x.H.E) : ‖W.start v‖ = ‖v‖ :=
  (startIso W).norm_map v

theorem finishNorm (physical : Bool) (v : x.H.E) : ‖W.finish physical v‖ = ‖v‖ := by
  rw [← finishIso_apply]
  exact (finishIso W physical).norm_map v

abbrev History := ℕ × (ℕ → ℝ)

/-- One outcome and the whole apparatus as its output, before either marginal. -/
def instrument (physical : Bool) : Instrument x.H W.kit.H History Unit :=
  channelFamily (fun _ => inclusionChannel (finishIso W physical)) fun _ _ => measurable_const

theorem instrumentPull (physical : Bool) (h : History) (X : Op W.kit.H) :
    ((instrument W physical).event h Set.univ).pull X = isometry (finishIso W physical) X := by
  rw [instrument, channelPull]
  change (sandwich (finishIso W physical).toContinuousLinearMap +
    sandwich (0 : Between x.H W.kit.H)) X = _
  rw [add_apply, sandwichZero, add_zero]
  rfl

theorem instrumentRead (physical : Bool) (h : History) (v : x.H.E) (hv : ‖v‖ = 1)
    (X : Op W.kit.H) :
    (Density.pure v hv).read (((instrument W physical).event h Set.univ).pull X) =
      ev (W.finish physical v) X := by
  rw [instrumentPull, pureRead, isometry, oneKraus, ← finishIso_apply]
  exact sandwichEntry _ _ _ _

/-- All blocks, including the off-diagonal blocks of a countable spectator,
are the blocks of the same output isometry. -/
theorem spectatorRead (physical : Bool) (h : History) (I : Type) [Countable I]
    (ρ : Density (Idle x.H I)) (i j : I) (X : Op W.kit.H) :
    (includeDensity (finishIso W physical) ρ).read (unitBlock i j X) =
      ρ.read (((extendInstrument I (instrument W physical)).event h Set.univ).pull
        (unitBlock i j X)) := by
  change _ = ρ.read ((extendOp I ((instrument W physical).event h Set.univ)).pull _)
  rw [extendedBlock, instrumentPull]
  simp only [unitBlock, readBlock]
  exact includeBlocks (finishIso W physical) ρ i j X

/-- The free generator on the actual kit, with both marginal charges. -/
structure FreeCharge where
  total : Spectrum W.kit.H
  nonnegative : total.nonnegative
  free : ∀ t, total.bounded (forward c.hbar t) = unitaryOp (W.kit.free t)
  mean : ∀ (σ : State W.kit.H) (ρ : State x.H) (τ : State W.kit.equipment),
    Reduced W.kit.split.left.pull σ ρ → Reduced W.kit.split.right.pull σ τ →
      σ.mean total = ρ.mean x.D.energy + τ.mean W.kit.A

private theorem pureMean {K : Hilbert} (A : Spectrum K) (v : K.E) (hv : ‖v‖ = 1) :
    (Density.pure v hv).mean A = ∫⁻ e, ENNReal.ofReal e ∂A.law v := by
  have hz : A.law 0 = 0 := by
    apply Measure.measure_univ_eq_zero.mp
    exact (lawZero A .univ 0).mpr (map_zero _)
  rw [trueMean, stateLaw, lintegral_sum_measure, tsum_eq_single 0]
  · simp [Density.pure]
  · intro n hn
    simp [Density.pure, hn, hz]

private theorem finitePureMean {K : Hilbert} {A : Spectrum K} (ha : A.nonnegative)
    (v : K.E) (hv : ‖v‖ = 1) :
    (Density.pure v hv).mean A ≠ ⊤ ↔ Integrable id (A.law v) := by
  rw [pureMean]
  exact lintegral_ofReal_ne_top_iff_integrable aestronglyMeasurable_id (positiveAE ha v)

private theorem pureStateMean {K : Hilbert} {A : Spectrum K} (ha : A.nonnegative)
    (v : K.E) (hv : ‖v‖ = 1) (h : Integrable id (A.law v)) :
    stateMean (Density.pure v hv) A = rawMean A v := by
  change Integrable (fun e : ℝ => e) (A.law v) at h
  change ((Density.pure v hv).mean A).toReal = ∫ e, e ∂A.law v
  rw [pureMean, ← ofReal_integral_eq_lintegral_ofReal h (positiveAE ha v),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae (positiveAE ha v))]

/-- The endpoint price includes both reductions of the same joint vector. -/
theorem energyMarginals (Q : FreeCharge W) (v : W.kit.H.E) (hv : ‖v‖ = 1)
    (h : Integrable id (Q.total.law v)) :
    ∃ (ρ : State x.H) (τ : State W.kit.equipment),
      VectorInput W.kit.split.left.pull v ρ ∧ VectorInput W.kit.split.right.pull v τ ∧
      ρ.mean x.D.energy ≠ ⊤ ∧ τ.mean W.kit.A ≠ ⊤ ∧
      rawMean Q.total v = stateMean ρ x.D.energy + stateMean τ W.kit.A := by
  let σ : State W.kit.H := Density.pure v hv
  obtain ⟨ρ, hρ⟩ := channelState W.kit.split.left σ
  obtain ⟨τ, hτ⟩ := channelState W.kit.split.right σ
  have hm := Q.mean σ ρ τ (fun B => (hρ B).symm) (fun B => (hτ B).symm)
  have hfin : ρ.mean x.D.energy + τ.mean W.kit.A ≠ ⊤ :=
    hm ▸ (finitePureMean Q.nonnegative v hv).mpr h
  have hρfin := ne_top_of_le_ne_top hfin le_self_add
  have hτfin := ne_top_of_le_ne_top hfin le_add_self
  refine ⟨ρ, τ, ⟨hv, fun B => (hρ B).symm.trans (pureRead v hv _)⟩,
    ⟨hv, fun B => (hτ B).symm.trans (pureRead v hv _)⟩, hρfin, hτfin, ?_⟩
  rw [← pureStateMean Q.nonnegative v hv h]
  change (σ.mean Q.total).toReal = _
  rw [hm, ENNReal.toReal_add hρfin hτfin]
  rfl

/-- The exact endpoint energies, in the units of the clock spectrum. -/
def startEnergy (Q : FreeCharge W) (v : x.H.E) : ℝ :=
  rawMean Q.total (W.start v)

def finishEnergy (Q : FreeCharge W) (physical : Bool) (v : x.H.E) : ℝ :=
  rawMean Q.total (W.finish physical v)

def FiniteBill (Q : FreeCharge W) (physical : Bool) (v : x.H.E) : Prop :=
  Integrable id (Q.total.law (W.start v)) ∧
    Integrable id (Q.total.law (W.finish physical v))

/-- The endpoint peak and signed energy change are quoted on the actual stock.
The bare exchange supplies an endpoint operation with an empty control list. -/
def request (Q : FreeCharge W) (physical : Bool) (v : x.H.E) (hv : ‖v‖ = 1) : Request x.H where
  port := W.kit.H
  outcome := Unit
  background := 0
  stock := Density.pure v hv
  history := (0, 0)
  clock := Q.total
  controls := []
  peak := max (startEnergy W Q v) (finishEnergy W Q physical v)
  work := finishEnergy W Q physical v - startEnergy W Q v
  proposed := instrument W physical

theorem pressureRead (Q : FreeCharge W) (u : x.H.E) (hu : ‖u‖ = 1)
    (P : Op x.H) (physical : Bool) :
    ((request W Q physical u hu).stock.read
      (((instrument W physical).event (request W Q physical u hu).history Set.univ).pull
        (W.kit.split.left.pull P))).re =
      (ev (W.finish physical u) (W.kit.split.left.pull P)).re :=
  congrArg Complex.re (instrumentRead W physical _ u hu _)

/-- The separate blank run uses the field vacuum and the same memory preparation. -/
def blankRequest (Q : FreeCharge W) (physical : Bool) : Request x.H :=
  request W Q physical x.o (Cutoffs.vacuumNorm x.D)

theorem blankStart (Q : FreeCharge W) :
    Integrable id (Q.total.law (W.start x.o)) ∧ startEnergy W Q x.o = 0 := by
  have hv : ‖x.o‖ = 1 := Cutoffs.vacuumNorm x.D
  have hb : ⟪W.basis 0, W.basis 0⟫_ℂ = 1 := by rw [W.unit, ite_eq_left rfl]
  have ha : ‖W.basis 0‖ = 1 := by
    have hr := congrArg Complex.re hb
    rw [← RCLike.re_to_complex, inner_self_eq_norm_sq, Complex.one_re] at hr
    nlinarith [norm_nonneg (W.basis 0)]
  have hstart : ‖W.start x.o‖ = 1 := (startNorm W x.o).trans hv
  let ρ : State x.H := Density.pure x.o hv
  let τ : State W.kit.equipment := Density.pure (W.basis 0) ha
  let σ : State W.kit.H := Density.pure (W.start x.o) hstart
  have hleft : Reduced W.kit.split.left.pull σ ρ := by
    intro B
    change (Density.pure x.o hv).read B =
      (Density.pure (W.start x.o) hstart).read _
    rw [pureRead, pureRead, Swap.start, W.kit.split.first, W.kit.split.inner, hb, mul_one]
  have hright : Reduced W.kit.split.right.pull σ τ := by
    intro B
    change (Density.pure (W.basis 0) ha).read B =
      (Density.pure (W.start x.o) hstart).read _
    rw [pureRead, pureRead, Swap.start, W.kit.split.second, W.kit.split.inner,
      show ⟪x.o,x.o⟫_ℂ = 1 from x.D.S.normalized, one_mul]
  have hf : ρ.mean x.D.energy = 0 := by
    change (Density.pure x.o hv).mean _ = _
    rw [pureMean, ← ofReal_integral_eq_lintegral_ofReal (Spectral.firstMoment x.D.zero)
      (positiveAE x.D.positive x.o), ← Spectral.operatorPair x.D.zero]
    simp
  have hm : τ.mean W.kit.A = 0 := by
    have hproj : W.kit.A.P {0} (W.basis 0) = W.basis 0 := by
      simpa [Catch.charge] using W.price 0
    have hrestrict := projLaw W.kit.A (measurableSet_singleton (0 : ℝ)) (W.basis 0)
    rw [hproj] at hrestrict
    have hzero : ∀ᵐ e ∂W.kit.A.law (W.basis 0), e ∈ ({0} : Set ℝ) := by
      rw [hrestrict]
      exact ae_restrict_mem (measurableSet_singleton _)
    change (Density.pure (W.basis 0) ha).mean _ = _
    rw [pureMean]
    calc
      (∫⁻ e, ENNReal.ofReal e ∂W.kit.A.law (W.basis 0)) =
          ∫⁻ _, (0 : ℝ≥0∞) ∂W.kit.A.law (W.basis 0) :=
        lintegral_congr_ae (hzero.mono fun e he => by
          rw [Set.mem_singleton_iff.mp he, ENNReal.ofReal_zero])
      _ = 0 := by simp
  have hs : σ.mean Q.total = 0 := by rw [Q.mean σ ρ τ hleft hright, hf, hm, add_zero]
  have hi := (finitePureMean Q.nonnegative _ hstart).mp (hs.symm ▸ ENNReal.zero_ne_top)
  refine ⟨hi, ?_⟩
  rw [startEnergy, ← pureStateMean Q.nonnegative _ hstart hi]
  change (σ.mean Q.total).toReal = 0
  simp [hs]

theorem blankBill (Q : FreeCharge W) (physical : Bool) :
    (blankRequest W Q physical).peak = finishEnergy W Q physical x.o ∧
      (blankRequest W Q physical).work = finishEnergy W Q physical x.o := by
  have h : 0 ≤ finishEnergy W Q physical x.o :=
    integral_nonneg_of_ae (positiveAE Q.nonnegative _)
  change max (startEnergy W Q x.o) (finishEnergy W Q physical x.o) = _ ∧
    finishEnergy W Q physical x.o - startEnergy W Q x.o = _
  rw [(blankStart W Q).2, max_eq_right h, sub_zero]
  exact ⟨rfl, rfl⟩

/-- The same public setting grants both runs. The pressure effect is the one
selected by the caller and is lifted to the actual retained field leg. -/
def Granted (u : x.H.E) (P : Op x.H) (physical : Bool) (grant : Request x.H → Prop) : Prop :=
  ∃ (Q : FreeCharge W) (hu : ‖u‖ = 1),
    FiniteBill W Q physical u ∧ FiniteBill W Q physical x.o ∧
    grant (request W Q physical u hu) ∧
    grant (blankRequest W Q physical) ∧
    ((request W Q physical u hu).stock.read
      (((instrument W physical).event (request W Q physical u hu).history Set.univ).pull
        (W.kit.split.left.pull P))).re =
      (ev (W.finish physical u) (W.kit.split.left.pull P)).re

end QG.Canonical.ExchangeAdmission
