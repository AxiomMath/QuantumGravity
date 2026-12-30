import QG.Scalar.Scattering.LowerClock.FieldCompression
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStagePhysical
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStageGram
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingDilation

/-! Dilation and the two physical stage operators preserve the field closures. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Recognition QG.Boson
open QG.Canonical.CellFrame QG.Canonical.CellRegion QG.Canonical.RadialDelay
open QG.Scalar.Binding.PressureFillingDilation (momentumDilation dilation_wave)
open private momentumDilation_eq_scaling_inv from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingDilation

namespace QG.Scalar.Scattering

open private guardEntries guardEntries_measurable guardEntries_bound guardEntries_support
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialGuardAdjoint
open private trialStageTaylorWickWithTaper from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStageTaylor
open private trialWeightedGramWindowed from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStageGram
open private trialReverseSpinKernel_measurable trialReverseSpinKernel_bound trialReverseSpinKernel_support
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPairedFock

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

private theorem signedPhaseEnergy_scale {k : ℕ} (p : SignedPhasePartition k)
    {s : ℝ} (hs : 0 ≤ s) (q : Shell k) :
    signedPhaseEnergy c p (s • q) = s * signedPhaseEnergy c p q := by
  unfold signedPhaseEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have h : (∑ i ∈ a.1, c.hbar • (s • q) i) = s • ∑ i ∈ a.1, c.hbar • q i := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Pi.smul_apply, smul_comm c.hbar s]
  rw [h, norm_smul, Real.norm_of_nonneg hs, mul_left_comm]

/-- Rescale the selector by pulling back its momentum arguments and multiplying its energy. -/
private def FieldEnergy.dilated {k : ℕ} (e : FieldEnergy c k) {s : ℝ} (hs : 0 < s) :
    FieldEnergy c k where
  g := e.g
  two := e.two
  split := e.split
  value q := s * e.value (s⁻¹ • q)
  measurable := (e.measurable.comp (measurable_const_smul _)).const_mul _
  symm σ q := by
    change s * e.value ((s⁻¹ • q) ∘ σ) = s * e.value (s⁻¹ • q)
    rw [e.symm σ]
  select q := by
    obtain ⟨p, hp, he⟩ := e.select (s⁻¹ • q)
    refine ⟨p, hp, ?_⟩
    rw [he, signedPhaseEnergy_scale p (inv_nonneg.mpr hs.le), ← mul_assoc,
      mul_inv_cancel₀ hs.ne', one_mul]

private theorem fieldEnergy_dilated_family {s : ℝ} (hs : 0 < s) {k : ℕ}
    (e : FieldEnergy c k) (v : x.H.E) (t : ℝ) :
    momentumDilation x s (e.family x v (s*t)) =
      (e.dilated hs).family x (momentumDilation x s v) t := by
  apply wave_extensionality x.F
  intro n
  have hTransport := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n))
    (inv_ne_zero hs.ne')
  have hLeft := dilation_wave x hs n (e.family x v (s*t))
  by_cases hn : n = k
  · subst n
    have hw := (fieldSectorPhase_wave x e.measurable e.symm (s*t) v).1
    have hRight := (fieldSectorPhase_wave x (e.dilated hs).measurable (e.dilated hs).symm
      t (momentumDilation x s v)).1
    filter_upwards [hLeft, hTransport.ae hw, hRight, dilation_wave x hs k v]
      with q hL he hR hV
    funext σ
    have hPhase : -(s*t / c.hbar) * e.value (s⁻¹ • q) =
        -(t / c.hbar) * (e.dilated hs).value q := by
      change -(s*t / c.hbar) * e.value (s⁻¹ • q) =
        -(t / c.hbar) * (s * e.value (s⁻¹ • q))
      ring
    change x.F.wave k (e.family x v (s*t)) (s⁻¹ • q) =
      cis (-(s*t / c.hbar) * e.value (s⁻¹ • q)) • x.F.wave k v (s⁻¹ • q) at he
    change x.F.wave k ((e.dilated hs).family x (momentumDilation x s v) t) q =
      cis (-(t / c.hbar) * (e.dilated hs).value q) • x.F.wave k (momentumDilation x s v) q at hR
    rw [hL σ, he, hR, Pi.smul_apply, Pi.smul_apply, hV σ, hPhase, smul_comm]
  · filter_upwards [hLeft, hTransport.ae (e.other x v (s*t) hn),
      (e.dilated hs).other x (momentumDilation x s v) t hn] with q hL he hR
    funext σ
    simp only [hL σ, he, hR, Pi.zero_apply, smul_zero]

private theorem fieldFamilies_momentumDilation {s : ℝ} (hs : 0 < s)
    {u : ℝ → x.H.E} (hu : u ∈ fieldFamilies x) :
    (fun t => momentumDilation x s (u (s*t))) ∈ fieldFamilies x := by
  unfold fieldFamilies at hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
      obtain ⟨k, e, v, rfl⟩ := hu
      simpa only [fieldEnergy_dilated_family hs] using
        (e.dilated hs).mem x (momentumDilation x s v)
  | zero =>
      change (fun _ : ℝ => momentumDilation x s 0) ∈ fieldFamilies x
      simp only [map_zero]
      exact (fieldFamilies x).zero_mem
  | add u v _ _ hu hv =>
      exact (show (fun t => momentumDilation x s ((u+v) (s*t))) =
        (fun t => momentumDilation x s (u (s*t))) +
          (fun t => momentumDilation x s (v (s*t))) by
        funext t
        simp only [Pi.add_apply, map_add]) ▸ (fieldFamilies x).add_mem hu hv
  | smul z u _ hu =>
      exact (show (fun t => momentumDilation x s ((z • u) (s*t))) =
        z • (fun t => momentumDilation x s (u (s*t))) by
        funext t
        simp only [Pi.smul_apply, map_smul]) ▸ (fieldFamilies x).smul_mem z hu

private theorem fieldClose_momentumDilation (out : Bool) {s : ℝ} (hs : 0 < s)
    {u : ℝ → x.H.E} (hu : u ∈ fieldClose out (fieldFamilies x)) :
    (fun t => momentumDilation x s (u (s*t))) ∈ fieldClose out (fieldFamilies x) := by
  have hTime : Tendsto (fun t : ℝ => s * t) (times out) (times out) := by
    cases out
    · exact tendsto_id.const_mul_atBot hs
    · exact tendsto_id.const_mul_atTop hs
  intro ε hε
  obtain ⟨v, hv, he⟩ := hu ε hε
  refine ⟨_, fieldFamilies_momentumDilation hs hv, ?_⟩
  filter_upwards [hTime.eventually he] with t ht
  simpa only [← map_sub, LinearIsometryEquiv.norm_map] using ht

/-- Conjugation by the physical Fock scaling preserves the action at each time end. -/
theorem FieldAction.carry_scaling {out : Bool} {r : ℝ} (hr : 0 < r) {T : Op x.H}
    (hT : FieldAction out (fieldFamilies x) (fieldFamilies x) T) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (carry (x.F.scaling r) T) := by
  intro u hu
  have hin := fieldFamilies_momentumDilation hr hu
  have h := fieldClose_momentumDilation out (inv_pos.mpr hr) (hT _ hin)
  have he (t : ℝ) : r * (r⁻¹ * t) = t := by rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  have hOut (v : x.H.E) : momentumDilation x r⁻¹ v = x.F.scaling r v := by
    simpa only [inv_inv] using momentumDilation_eq_scaling_inv x (inv_pos.mpr hr) v
  change (fun t => momentumDilation x r⁻¹ (T (momentumDilation x r (u (r*(r⁻¹*t)))))) ∈
    fieldClose out (fieldFamilies x) at h
  simp only [hOut, he] at h
  simpa only [momentumDilation, carryApply] using h

/-- The field action of every bounded, supported windowed Cartesian row at time zero. -/
def FieldCartesianSeriesAction (x : Realized c) (out : Bool) : Prop :=
  ∀ {V : Set Space3} (hV : MeasurableSet V) {m n : ℕ} {R C : ℝ}
    {K : Spins (m+2) → Spins (n+2) → Shell (m+2) × Shell (n+2) → ℂ}
    (hR : 0 ≤ R) (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
    (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))
    {r L : ℝ} (hr : 1 ≤ r) (hL : 0 ≤ L) (f : ℝ → ℝ) (_hf : ∀ y, |f y| ≤ 1),
    FieldAction out (fieldFamilies x) (fieldFamilies x)
      (trialWindowedCartesianFockSeries x hV hR hmK hC hK hr hL f 0)

private theorem fieldAction_listSum {out : Bool} (ops : List (Op x.H))
    (h : ∀ T ∈ ops, FieldAction out (fieldFamilies x) (fieldFamilies x) T) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) ops.sum := by
  induction ops with
  | nil =>
      intro u hu
      simp only [List.sum_nil, zero_apply]
      exact (fieldClose out (fieldFamilies x)).zero_mem
  | cons T Ts ih =>
      exact (h T List.mem_cons_self).add (ih fun A hA => h A (List.mem_cons_of_mem T hA))

section Wick

variable (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)
variable {g θ θ' : Space3 → ℝ} (hg : Measurable g) (hθm : Measurable θ)
    (hθ'm : Measurable θ') (hθ : ∀ k, θ k ∈ Icc 0 1)
    (hθ' : ∀ k, θ' k ∈ Icc 0 1) (hS : HasCompactSupport θ')
    (hgi : Integrable g) (hθc : Continuous θ)
variable {D : Set Space3} (hD : IsCompact D) (hSupp : Function.support θ' ⊆ D)
variable {R : ℝ} (hR : 0 ≤ R) (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R)
variable {r L : ℝ} (hr : 1 ≤ r) (hL : 0 ≤ L) (f : ℝ → ℝ) (hf : ∀ y, |f y| ≤ 1)

include hf in
private theorem fieldAction_trialPairedWindowedFockRow {m n : ℕ} {C : ℝ}
    {K : Spins (m+2) → Spins (n+2) → Shell (m+2) × Shell (n+2) → ℂ}
    (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
    (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))
    {out : Bool} (hCartesian : FieldCartesianSeriesAction x out) :
    FieldAction out (fieldFamilies x) (fieldFamilies x)
      (trialPairedWindowedFockRow x hV hR hmK hC hK hr hL f) := by
  unfold trialPairedWindowedFockRow
  exact (hCartesian hV hR hmK hC hK hr hL f hf).add
    (hCartesian hV hR (trialReverseSpinKernel_measurable hmK)
      (trialReverseSpinKernel_bound hC) (trialReverseSpinKernel_support hK) hr hL f hf)

set_option maxHeartbeats 1400000 in
include hf in
private theorem fieldAction_trialRealTaylorWickSum (β : ℝ) (ps : List TrialRealTaylorTerm)
    {out : Bool} (hCartesian : FieldCartesianSeriesAction x out) :
    FieldAction out (fieldFamilies x) (fieldFamilies x)
      (trialRealTaylorWickSum x hV hg hθm hθ'm hθ hθ' hS hgi hθc
        hD hSupp hR hIn hr hL f β ps) := by
  unfold trialRealTaylorWickSum
  apply FieldAction.add
  · exact hCartesian (K := guardEntries c β (g := g) (θ := θ) (θ' := θ')) hV hR
      (guardEntries_measurable c β hg hθm hθ'm)
      (guardEntries_bound c β hD hSupp hθ hθ' hR hIn)
      (guardEntries_support c β hIn) hr hL f hf
  · apply fieldAction_listSum
    intro T hT
    obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hT
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp
    exact fieldAction_trialPairedWindowedFockRow x hV hR hr hL f hf _ _ _ hCartesian

end Wick

section Stage

variable (x : Realized c) (F : Profiles) (j : ℕ) (hj : 3 ≤ j)
    {a : ℝ} (ha : 0 < a) {q r : ℝ} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (L : ℝ) (hL : 0 < L) {out : Bool}

set_option maxHeartbeats 1400000 in
theorem fieldAction_trialStagePhysicalTaylorWick (β : ℝ) (ps : List TrialRealTaylorTerm)
    (hCartesian : FieldCartesianSeriesAction x out) :
    FieldAction out (fieldFamilies x) (fieldFamilies x)
      (trialStagePhysicalTaylorWick x F j hj ha hq hr L hL β ps) := by
  have hCut := fieldFamilies_energy x (Z := Iic (c.mass * (4*a*r))) measurableSet_Iic out
  have hWick : FieldAction out (fieldFamilies x) (fieldFamilies x)
      (trialStageTaylorWickAtLowerEdge x F j hj ha hq hr L hL β ps) := by
    unfold trialStageTaylorWickAtLowerEdge trialStageTaylorWickWithTaper
    exact fieldAction_trialRealTaylorWickSum x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (trialAnnularEnergyWindow_bound j a) β ps hCartesian
  exact (hCut.mul (hWick.carry_scaling (zero_lt_one.trans_le hr))).mul hCut

set_option maxHeartbeats 1400000 in
theorem fieldAction_trialStagePhysicalWeightedGram {w : Space3 → ℝ} {W : ℝ}
    (hw : Measurable w) (hwC : ∀ k, |w k| ≤ W) (hCartesian : FieldCartesianSeriesAction x out) :
    FieldAction out (fieldFamilies x) (fieldFamilies x)
      (trialStagePhysicalWeightedGram x F j hj ha hq hr L hL hw hwC) := by
  have hCut := fieldFamilies_energy x (Z := Iic (c.mass * (4*a*r))) measurableSet_Iic out
  unfold trialStagePhysicalWeightedGram trialPhysicalWeightedGram
  apply (hCut.mul ?_).mul hCut
  apply FieldAction.carry_scaling (zero_lt_one.trans_le hr)
  unfold trialWeightedGramWindowed
  exact hCartesian _ _ _ _ _ hr _ _ (trialAnnularEnergyWindow_bound j a)

end Stage

end QG.Scalar.Scattering
