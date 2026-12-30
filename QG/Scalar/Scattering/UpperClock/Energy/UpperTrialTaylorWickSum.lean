import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPairedFock
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialJointSpectrum

/-! The localized finite real Taylor polynomial and the physical guard
on the full occupation space, compressed at the original energy cut. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ComplexConjugate Polynomial

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical.LogMass Canonical.CellFrame Canonical.RadialDelay
open private times_le_cocompact from QG.Scalar.Scattering.Delay.DelayGeneratorSandwich
open private trialNonlinearSpinKernel trialNonlinearSpinKernel_continuous trialNonlinearSpinKernel_support
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialNonlinearFockSeries
open private guardEntries_measurable guardEntries_bound guardEntries_support
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialGuardAdjoint

/-- A degree of the unpolarized real Taylor polynomial. -/
abbrev TrialTaylorForm (n : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin n => TrialColumnSpace) ℂ

/-- The finite stages of the Taylor polynomial may have different degrees. -/
structure TrialRealTaylorTerm where
  degree : ℕ
  form : TrialTaylorForm degree
  realValue : ∀ v, conj (form v) = form v

/-- A paired polarization supplies its original form by the exact
finite algebraic sum, with conjugate terms having opposite signs. -/
def TrialRealTaylorTerm.polarization (p : TrialRealTaylorTerm) :
    List ((Fin p.degree → Bool) × TrialTaylorForm p.degree) :=
  (exists_trialPairedPolarization_closed p.form p.realValue).choose

theorem TrialRealTaylorTerm.polarization_spec (p : TrialRealTaylorTerm) :
    (∀ e ∈ p.polarization, ∀ i, TrialSlotEigen e.2 i (e.1 i)) ∧
      (p.polarization.map (fun e => e.2 + trialConjugateForm e.2)).sum = p.form :=
  let h := (exists_trialPairedPolarization_closed p.form p.realValue).choose_spec
  ⟨h.1, h.2.1⟩

theorem TrialRealTaylorTerm.polarization_closure (p : TrialRealTaylorTerm) :
    ∀ t ∈ p.polarization, TrialPolarizationClosure p.form t.2 :=
  (exists_trialPairedPolarization_closed p.form p.realValue).choose_spec.2.2

variable {c : Constants} (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)
variable {g θ θ' : Space3 → ℝ} (hg : Measurable g) (hθm : Measurable θ)
    (hθ'm : Measurable θ') (hθ : ∀ k, θ k ∈ Icc 0 1)
    (hθ' : ∀ k, θ' k ∈ Icc 0 1) (hS : HasCompactSupport θ')
    (hgi : Integrable g) (hθc : Continuous θ)
variable {D : Set Space3} (hD : IsCompact D) (hSupp : Function.support θ' ⊆ D)
variable {R : ℝ} (hR : 0 ≤ R) (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R)
variable {r L : ℝ} (hr : 1 ≤ r) (hL : 0 ≤ L) (f : ℝ → ℝ) (hf : ∀ y, |f y| ≤ 1)

variable {n : ℕ} (ε : Fin n → Bool) (A : TrialTaylorForm n)

include hgi hθc hD hSupp hR hIn in
private theorem trialPairedTaylorDensity_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d e z, ‖trialNonlinearSpinKernel hg hθm hθ'm hθ hθ' hS ε A c d e z‖ ≤ C :=
  exists_trialNonlinearSpinKernel_bound hg hθm hθ'm hθ hθ' hS ε A hgi hθc hD hSupp hR hIn c

private abbrev trialPairedTaylorFockTerm : Op x.H :=
  trialPairedWindowedFockRow x hV hR
    (fun d e => (trialNonlinearSpinKernel_continuous hg hθm hθ'm hθ hθ' hS ε A
      hgi hθc hD hSupp c d e).measurable)
    (trialPairedTaylorDensity_bound (c := c) hg hθm hθ'm hθ hθ' hS hgi hθc hD hSupp hR hIn ε A).choose_spec.2
    (trialNonlinearSpinKernel_support hg hθm hθ'm hθ hθ' hS ε A hIn c) hr hL f

local notation "P[" e "," A "]" =>
  trialPairedTaylorFockTerm x hV hg hθm hθ'm hθ hθ' hS hgi hθc hD hSupp hR hIn hr hL f e A

variable (β : ℝ)
local notation "G" => trialGuardFockSeries x.F hV c β hg hθm hθ'm hD hSupp hθ hθ' hR hIn hr hL
local notation "W" => trialAnnularCountWindow x.F hV f r

/-- Quantize every term of the real Taylor polynomial, add the localized
guard once, and retain both active count multipliers. -/
def trialRealTaylorWickSum (ps : List TrialRealTaylorTerm) : Op x.H :=
  W * G 0 * W + (ps.flatMap fun p => p.polarization.map fun a => P[a.1,a.2]).sum

include hf in
private theorem trialRealTaylorWickSum_spec (ps : List TrialRealTaylorTerm) (ϑ : Cutoff) :
    IsSelfAdjoint (trialRealTaylorWickSum x hV hg hθm hθ'm hθ hθ' hS hgi hθc
      hD hSupp hR hIn hr hL f β ps) ∧
    (∀ B : Set Space3, MeasurableSet B →
      Commute (trialRealTaylorWickSum x hV hg hθm hθ'm hθ hθ' hS hgi hθc
      hD hSupp hR hIn hr hL f β ps) (x.F.charge.P (Prod.snd ⁻¹' B))) ∧
    decaysOnFree x (trialRealTaylorWickSum x hV hg hθm hθ'm hθ hθ' hS hgi hθc
      hD hSupp hR hIn hr hL f β ps) := by
  let good (T : Op x.H) := IsSelfAdjoint T ∧
    (∀ B : Set Space3, MeasurableSet B → Commute T (x.F.charge.P (Prod.snd ⁻¹' B))) ∧ decaysOnFree x T
  have hAdd {T U : Op x.H} (hT : good T) (hU : good U) : good (T+U) := by
    refine ⟨hT.1.add hU.1, fun B hB => (hT.2.1 B hB).add_left (hU.2.1 B hB), ?_⟩
    intro out v
    simpa only [add_apply, Pi.add_apply, add_zero] using
      (hT.2.2 out v).add (hU.2.2 out v)
  have hList (ls : List (Op x.H)) (hs : ∀ T ∈ ls, good T) : good ls.sum := by
    induction ls with
    | nil =>
      refine ⟨IsSelfAdjoint.zero _, fun B _ => Commute.zero_left _, ?_⟩
      intro out v
      simpa only [List.sum_nil, zero_apply] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : x.H.E)) _ _)
    | cons a ls ih =>
      exact hAdd (hs a List.mem_cons_self) (ih (fun T hT => hs T (List.mem_cons_of_mem _ hT)))
  have hG : good (W * G 0 * W) := by
    have hw := trialAnnularCountWindow_selfAdjoint x.F hV f r hf
    have hg' := trialGuardFockSeries_selfAdjoint x.F hV c β hg hθm hθ'm hD hSupp hθ hθ' hR hIn hr hL
    refine ⟨?_, ?_, ?_⟩
    · show star (W * G 0 * W) = W * G 0 * W
      rw [star_mul, star_mul, hw.star_eq, hg'.star_eq, mul_assoc]
    · intro B hB
      have hw' := trialAnnularCountWindow_spatial x hV hB (r := r) f hf
      exact (hw'.mul_left (trialGuardFockSeries_spatial x hV hB hr hL hg hθm hθ'm
        hθ hθ' hD hSupp hR hIn β 0)).mul_left hw'
    · intro out v
      simpa only [ScalarModel.times] using (trialWindowedGuardFockSeries_decayOnFree x hV β hg hθm hθ'm hD hSupp hθ hθ'
        hR hIn hr hL f hf ϑ v).mono_left (times_le_cocompact out)
  apply hAdd hG
  apply hList
  intro T hT
  obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hT
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp
  exact ⟨trialPairedWindowedFockRow_selfAdjoint x hV hR _ _ _ hr hL f hf,
    fun B hB => trialPairedWindowedFockRow_spatial x hV hR _ _ _ hr hL f hf hB,
    trialPairedWindowedFockRow_decayOnFree x hV hR _ _ _ hr hL f hf ϑ⟩

variable (a : ℝ) (ps : List TrialRealTaylorTerm)

local notation "P₀" => x.F.energy.P (Iic (c.mass * (4*a*r)))
local notation "M" => trialRealTaylorWickSum x hV hg hθm hθ'm hθ hθ' hS hgi hθc
  hD hSupp hR hIn hr hL f β ps

/-- The original two free energy cuts enclose the guarded Taylor Wick sum. -/
def trialCompressedTaylorWick : Op x.H := P₀ * M * P₀

include hf in
theorem trialCompressedTaylorWick_spec (ϑ : Cutoff) :
    IsSelfAdjoint (trialCompressedTaylorWick x hV hg hθm hθ'm hθ hθ' hS hgi hθc
      hD hSupp hR hIn hr hL f β a ps) ∧
    (∀ B : Set Space3, MeasurableSet B →
      Commute (trialCompressedTaylorWick x hV hg hθm hθ'm hθ hθ' hS hgi hθc
        hD hSupp hR hIn hr hL f β a ps) (x.F.charge.P (Prod.snd ⁻¹' B))) ∧
    decaysOnFree x (trialCompressedTaylorWick x hV hg hθm hθ'm hθ hθ' hS hgi hθc
      hD hSupp hR hIn hr hL f β a ps) := by
  obtain ⟨hs, hq, hd⟩ := trialRealTaylorWickSum_spec x hV hg hθm hθ'm hθ hθ' hS hgi hθc
    hD hSupp hR hIn hr hL f hf β ps ϑ
  have hp : IsSelfAdjoint P₀ := x.F.energy.symm (Iic (c.mass * (4*a*r))) measurableSet_Iic
  have hc (t : ℝ) : Commute P₀ (x.F.free t : Op x.H) := by
    exact QG.Scalar.Fields.bounded_commutes_of_events x.F.energy P₀
      (fun U hU => projectionsCommute x.F.energy measurableSet_Iic hU) (forwardBB c.hbar t)
  unfold trialCompressedTaylorWick
  refine ⟨?_, ?_, ?_⟩
  · show star (P₀ * M * P₀) = P₀ * M * P₀
    rw [star_mul, star_mul, hp.star_eq, hs.star_eq, ← mul_assoc]
  · intro B hB
    have hp' : Commute P₀ (x.F.charge.P (Prod.snd ⁻¹' B)) := by
      rw [x.F.totalEnergy _ measurableSet_Iic]
      exact projectionsCommute x.F.charge (measurable_fst measurableSet_Iic) (measurable_snd hB)
    exact (hp'.mul_left (hq B hB)).mul_left hp'
  · intro out v
    have h := ((P₀).continuous.tendsto 0).comp (hd out (P₀ v))
    rw [map_zero] at h
    refine h.congr' (Eventually.of_forall fun t => ?_)
    change P₀ (M (x.F.free t (P₀ v))) = P₀ (M (P₀ (x.F.free t v)))
    have he := DFunLike.congr_fun (hc t).eq v
    change P₀ (x.F.free t v) = x.F.free t (P₀ v) at he
    rw [he]

end QG.Scalar.Scattering
