import QG.Scalar.Scattering.DatedPackets.FieldJoin
import QG.Scalar.Scattering.DatedPackets.FieldJoinWave
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicRadialPhase

/-! The physical window symmetries act on each factor of the finite Bose join. -/

noncomputable section

open Set Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition Fields QG.Spectral
open private Rotation from QG.Scalar.Fields.Occupation.Frames
open private wickVertexDyadic_restFrame from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicRotationAction
open private orderedSplit_adjoint_count from QG.Scalar.Scattering.DatedPackets.FieldJoin
open private orderedCount_wave_same orderedCount_wave_other from QG.Scalar.Scattering.Products.OrderedPower
open private fieldJoin_normalization fieldJoin_productSector fieldJoin_sectorInner_addSlot from
  QG.Scalar.Scattering.DatedPackets.FieldJoinWave
open private countDiagonal_commute from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalAverage
open private countSpectralPhase from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountAverage

variable {H : Hilbert} (S : Sectors H)

private theorem fieldWindowJoin_count_pair {f : Amp} (hf : Amplitude f) (n : ℕ) (v : H.E) :
    ⟪S.expVec f, orderedCount S n v⟫_ℂ = sectorInner (exponentialSector f n) (S.wave n v) := by
  rw [Fields.sector_only_pairing S (fun _ hm => orderedCount_wave_other S hm v)]
  exact sectorInner_congr (S.exponential hf n) (orderedCount_wave_same S n v)

private theorem fieldWindowJoin_split_pair {f : Amp} (hf : Amplitude f)
    (r s : ℕ) (u v : H.E) :
    ⟪S.expVec f, (orderedSplit S r s).adjoint (orderedPure u v)⟫_ℂ =
      ⟪S.expVec f, orderedCount S r u⟫_ℂ * ⟪S.expVec f, orderedCount S s v⟫_ℂ := by
  let w := (orderedSplit S r s).adjoint (orderedPure u v)
  have hOther (n : ℕ) (hn : n ≠ r+s) : S.wave n w =ᵐ[volume] 0 := by
    have h := orderedCount_wave_other S hn w
    rw [show orderedCount S (r+s) w = w from orderedSplit_adjoint_count S r s _] at h
    exact h
  let B := addSlot (S.wave r u) (S.wave s v)
  have hB : Ordered B :=
    ordered_addSlot ⟨(S.valid r u).1, (S.valid r u).2.2⟩ ⟨(S.valid s v).1, (S.valid s v).2.2⟩
  rw [Fields.sector_only_pairing S hOther,
    sectorInner_congr (S.exponential hf _) (orderedSplit_adjoint_wave S r s u v),
    RCLike.real_smul_eq_coe_smul (K := ℂ), sector_smul_right,
    sectorInner_symmetrize_right (exponential_valid hf (r+s)) hB.1,
    fieldWindowJoin_count_pair S hf, fieldWindowJoin_count_pair S hf]
  simp only [exponential_factor, sector_smul_left, map_inv₀, Complex.conj_ofReal]
  rw [fieldJoin_productSector, fieldJoin_sectorInner_addSlot]
  let a := sectorInner (productSector (fun _ : Fin r => f)) (S.wave r u)
  let b := sectorInner (productSector (fun _ : Fin s => f)) (S.wave s v)
  calc
    _ = ((Real.sqrt ((r+s).choose r) : ℂ) * (Real.sqrt (r+s).factorial : ℂ)⁻¹) * (a*b) :=
      (mul_assoc _ _ _).symm
    _ = _ := by rw [fieldJoin_normalization]; ring

private theorem fieldWindowJoin_pair {f : Amp} (hf : Amplitude f) (r s : ℕ) (u v : H.E) :
    ⟪S.expVec f, fieldJoin S r s (orderedPure u v)⟫_ℂ =
      (∑ i ∈ Finset.range (r+1), ⟪S.expVec f, orderedCount S i u⟫_ℂ) *
        (∑ j ∈ Finset.range (s+1), ⟪S.expVec f, orderedCount S j v⟫_ℂ) := by
  simp only [fieldJoin, sum_apply, inner_sum, fieldWindowJoin_split_pair S hf,
    ← Finset.mul_sum, ← Finset.sum_mul]

private theorem fieldWindowJoin_covariant (T : H.E → H.E) (σ : ℂ →+* ℂ)
    (hInner : ∀ u v, ⟪T u, T v⟫_ℂ = σ ⟪u, v⟫_ℂ)
    (hCoherent : ∀ f : Amp, Amplitude f → ∃ g : Amp, Amplitude g ∧ T (S.expVec g) = S.expVec f)
    (hCount : ∀ n v, orderedCount S n (T v) = T (orderedCount S n v))
    (r s : ℕ) (u v : H.E) :
    T (fieldJoin S r s (orderedPure u v)) = fieldJoin S r s (orderedPure (T u) (T v)) := by
  apply eqByTotal S.total
  rintro ⟨f, hf⟩
  change ⟪S.expVec f, T (fieldJoin S r s (orderedPure u v))⟫_ℂ =
    ⟪S.expVec f, fieldJoin S r s (orderedPure (T u) (T v))⟫_ℂ
  obtain ⟨g, hg, hfg⟩ := hCoherent f hf
  calc
    _ = σ ⟪S.expVec g, fieldJoin S r s (orderedPure u v)⟫_ℂ := by rw [← hfg, hInner]
    _ = _ := by
      rw [fieldWindowJoin_pair S hg, fieldWindowJoin_pair S hf, map_mul, map_sum, map_sum]
      simp only [← hfg, hCount, hInner]

private theorem fieldWindowJoin_count (n : ℕ) :
    (∀ g v, orderedCount S n (wickVertexDyadic_physicalRotation S g v) =
      wickVertexDyadic_physicalRotation S g (orderedCount S n v)) ∧
    (∀ v, orderedCount S n (S.sign v) = S.sign (orderedCount S n v)) ∧
    (∀ v, orderedCount S n (S.mate v) = S.mate (orderedCount S n v)) := by
  obtain ⟨hR, _, hS, hM⟩ := wickVertexDyadic_radialEvent_commutes S ShellObservable.number
    (measurableSet_singleton (n : ℝ)) (fun _ _ _ _ => Iff.rfl)
  exact ⟨hR, hS, hM⟩

private theorem fieldWindowJoin_energy (ħ D : ℝ) :
    let Q := (S.fock ħ).energy.P (Iic D)
    (∀ g v, Q (wickVertexDyadic_physicalRotation S g v) =
      wickVertexDyadic_physicalRotation S g (Q v)) ∧
    (∀ v, Q (S.sign v) = S.sign (Q v)) ∧ (∀ v, Q (S.mate v) = S.mate (Q v)) := by
  have hRadial (n : ℕ) (k l : Shell n) (h : ∀ i, ‖k i‖ = ‖l i‖) :
      (ShellObservable.charge ħ).value n k ∈ Prod.fst ⁻¹' Iic D ↔
        (ShellObservable.charge ħ).value n l ∈ Prod.fst ⁻¹' Iic D := by
    change (freeTotal ħ k).1 ≤ D ↔ (freeTotal ħ l).1 ≤ D
    simp only [freeTotal_time, h]
  obtain ⟨hR, _, hS, hM⟩ := wickVertexDyadic_radialEvent_commutes S (ShellObservable.charge ħ)
    (measurable_fst (measurableSet_Iic (a := D))) hRadial
  exact ⟨hR, hS, hM⟩

/-- A physical spatial rotation acts on both factors of the finite join. -/
theorem fieldWindowJoin_rotation (g : Rotation) (r s : ℕ) (u v : H.E) :
    wickVertexDyadic_physicalRotation S g (fieldJoin S r s (orderedPure u v)) =
      fieldJoin S r s (orderedPure (wickVertexDyadic_physicalRotation S g u)
        (wickVertexDyadic_physicalRotation S g v)) := by
  apply fieldWindowJoin_covariant S _ (RingHom.id ℂ)
    ((wickVertexDyadic_physicalRotation S g).inner_map_map) _ (fun n => (fieldWindowJoin_count S n).1 g)
  intro f hf
  let G := wickVertexDyadic_restFrame g⁻¹
  refine ⟨transformAmp G f, transform_valid G hf, ?_⟩
  rw [← S.helicity G f hf]
  change wickVertexDyadic_physicalRotation S g (wickVertexDyadic_physicalRotation S g⁻¹ (S.expVec f)) = _
  rw [← wickVertexDyadic_physicalRotation_symm, LinearIsometryEquiv.apply_symm_apply]

/-- Scalar parity acts on both factors of the finite join. -/
theorem fieldWindowJoin_sign (r s : ℕ) (u v : H.E) :
    S.sign (fieldJoin S r s (orderedPure u v)) =
      fieldJoin S r s (orderedPure (S.sign u) (S.sign v)) := by
  apply fieldWindowJoin_covariant S _ (RingHom.id ℂ) S.sign.inner_map_map _
    (fun n => (fieldWindowJoin_count S n).2.1)
  intro f hf
  exact ⟨signAmp f, sign_valid hf, by rw [← S.onSign hf, S.sign_sq]⟩

/-- The antiunitary mate acts on both factors of the finite join. -/
theorem fieldWindowJoin_mate (r s : ℕ) (u v : H.E) :
    S.mate (fieldJoin S r s (orderedPure u v)) =
      fieldJoin S r s (orderedPure (S.mate u) (S.mate v)) := by
  apply fieldWindowJoin_covariant S _ (starRingEnd ℂ) S.anti _
    (fun n => (fieldWindowJoin_count S n).2.2)
  intro f hf
  exact ⟨realMate f, mate_valid hf, by rw [← S.onMate f hf, S.mate_sq]⟩

/-- Spatial rotations preserve every count cutoff and free-energy clip. -/
theorem fieldWindowJoin_rotation_support (ħ : ℝ) (g : Rotation) :
    (∀ r v, v ∈ orderedLow S r → wickVertexDyadic_physicalRotation S g v ∈ orderedLow S r) ∧
    ∀ D v, (S.fock ħ).energy.P (Iic D) v = v →
      (S.fock ħ).energy.P (Iic D) (wickVertexDyadic_physicalRotation S g v) =
        wickVertexDyadic_physicalRotation S g v := by
  refine ⟨?_, fun D v hv => ((fieldWindowJoin_energy S ħ D).1 g v).trans (congrArg _ hv)⟩
  intro r v hv n hn
  rw [(fieldWindowJoin_count S n).1, hv n hn, map_zero]

/-- Scalar parity preserves every count cutoff and free-energy clip. -/
theorem fieldWindowJoin_sign_support (ħ : ℝ) :
    (∀ r v, v ∈ orderedLow S r → S.sign v ∈ orderedLow S r) ∧
    ∀ D v, (S.fock ħ).energy.P (Iic D) v = v →
      (S.fock ħ).energy.P (Iic D) (S.sign v) = S.sign v := by
  refine ⟨?_, fun D v hv => ((fieldWindowJoin_energy S ħ D).2.1 v).trans (congrArg _ hv)⟩
  intro r v hv n hn
  rw [(fieldWindowJoin_count S n).2.1, hv n hn, map_zero]

/-- The mate preserves every count cutoff and free-energy clip. -/
theorem fieldWindowJoin_mate_support (ħ : ℝ) :
    (∀ r v, v ∈ orderedLow S r → S.mate v ∈ orderedLow S r) ∧
    ∀ D v, (S.fock ħ).energy.P (Iic D) v = v →
      (S.fock ħ).energy.P (Iic D) (S.mate v) = S.mate v := by
  refine ⟨?_, fun D v hv => ((fieldWindowJoin_energy S ħ D).2.2 v).trans (congrArg _ hv)⟩
  intro r v hv n hn
  rw [(fieldWindowJoin_count S n).2.2, hv n hn, show S.mate 0 = 0 from S.mateEquiv.map_zero]

private theorem fieldWindowJoin_phase_wave (ħ : ℝ) (A : Spectrum H)
    (hA : A = (S.fock ħ).energy ∨ A = (relativeEntry_countSquareEnergy ħ).spectral S) :
    ∃ p : Space3 → ℝ, Measurable p ∧
      ∀ t n v, ∀ᵐ k ∂volume, S.wave n (A.bounded (wave t) v) k =
        wave t (∑ j : Fin n, p (k j)) • S.wave n v k := by
  rcases hA with rfl | rfl
  · refine ⟨fun k => ħ * ‖k‖, measurable_const.mul measurable_norm, ?_⟩
    intro t n v
    change ∀ᵐ k ∂volume, S.wave n
      ((marginal (S.fock ħ).charge measurable_fst).spectral.bounded (wave t) v) k = _
    rw [marginalBounded (S.fock ħ).charge measurable_fst (waveBB t)]
    simpa only [Function.comp_apply, freeTotal_time] using S.charge_bounded (hbar := ħ)
      ⟨(waveBB t).1.comp measurable_fst, 1, fun p => (waveNorm t p.1).le⟩ n v
  · exact ⟨fun k => (ħ * ‖k‖)^2, (measurable_const.mul measurable_norm).pow_const 2,
      fun t n v => (relativeEntry_countSquareEnergy ħ).spectral_bounded S (waveBB t) n v⟩

private def fieldWindowJoin_phaseAmp (p : Space3 → ℝ) (t : ℝ) (f : Amp) : Amp :=
  fun k => wave t (p k) • f k

private theorem fieldWindowJoin_phase_valid {p : Space3 → ℝ} (hp : Measurable p)
    (t : ℝ) {f : Amp} (hf : Amplitude f) : Amplitude (fieldWindowJoin_phaseAmp p t f) := by
  have hMeas := (waveBB t).1.comp hp
  refine ⟨fun i => ?_, ?_⟩
  · apply (hf.1 i).congr_norm (hMeas.aestronglyMeasurable.mul (hf.1 i).aestronglyMeasurable)
    exact ae_of_all _ fun k => by simp [waveNorm]
  · filter_upwards [hf.2] with k hk
    exact screen_smul _ hk

private theorem fieldWindowJoin_phase_coherent {A : Spectrum H} {p : Space3 → ℝ} (hp : Measurable p)
    (hWave : ∀ t n v, ∀ᵐ k ∂volume, S.wave n (A.bounded (wave t) v) k =
      wave t (∑ j : Fin n, p (k j)) • S.wave n v k)
    (t : ℝ) {f : Amp} (hf : Amplitude f) :
    A.bounded (wave t) (S.expVec f) = S.expVec (fieldWindowJoin_phaseAmp p t f) := by
  have hProd (n : ℕ) (k : Shell n) :
      wave t (∑ j, p (k j)) = ∏ j, wave t (p (k j)) := by
    simp only [wave, Finset.mul_sum, Complex.ofReal_sum, Complex.exp_sum]
  apply S.ext
  intro n
  filter_upwards [hWave t n (S.expVec f), S.exponential hf n,
    S.exponential (fieldWindowJoin_phase_valid hp t hf) n] with k h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  funext i
  simp only [fieldWindowJoin_phaseAmp, Pi.smul_apply, smul_eq_mul, exponentialSector,
    hProd, Finset.prod_mul_distrib, mul_div_assoc]

/-- Each spectral phase acts on both factors of the finite join because
its occupation phase is the product of its one-particle phases. -/
theorem fieldWindowJoin_phase (ħ : ℝ) (A : Spectrum H)
    (hA : A = (S.fock ħ).energy ∨ A = (relativeEntry_countSquareEnergy ħ).spectral S)
    (t : ℝ) (r s : ℕ) (u v : H.E) :
    A.bounded (wave t) (fieldJoin S r s (orderedPure u v)) =
      fieldJoin S r s (orderedPure (A.bounded (wave t) u) (A.bounded (wave t) v)) := by
  obtain ⟨p, hp, hWave⟩ := fieldWindowJoin_phase_wave S ħ A hA
  have hCount (n : ℕ) := countDiagonal_commute S ShellObservable.number
    (measurableSet_singleton (n : ℝ)) hWave t
  apply fieldWindowJoin_covariant S _ (RingHom.id ℂ) (countSpectralPhase A t).inner_map_map _ hCount
  intro f hf
  refine ⟨fieldWindowJoin_phaseAmp p (-t) f, fieldWindowJoin_phase_valid hp (-t) hf, ?_⟩
  change A.bounded (wave t) (S.expVec (fieldWindowJoin_phaseAmp p (-t) f)) = S.expVec f
  rw [← fieldWindowJoin_phase_coherent S hp hWave (-t) hf,
    boundedMul A (waveBB t) (waveBB (-t)), ← waveAdd, add_neg_cancel, waveZero, boundedOne]

/-- Both spectral phases preserve every count cutoff and free-energy clip. -/
theorem fieldWindowJoin_phase_support (ħ : ℝ) (A : Spectrum H)
    (hA : A = (S.fock ħ).energy ∨ A = (relativeEntry_countSquareEnergy ħ).spectral S) (t : ℝ) :
    (∀ r v, v ∈ orderedLow S r → A.bounded (wave t) v ∈ orderedLow S r) ∧
    ∀ D v, (S.fock ħ).energy.P (Iic D) v = v →
      (S.fock ħ).energy.P (Iic D) (A.bounded (wave t) v) = A.bounded (wave t) v := by
  obtain ⟨p, _, hWave⟩ := fieldWindowJoin_phase_wave S ħ A hA
  have hCount (n : ℕ) (v : H.E) :
      orderedCount S n (A.bounded (wave t) v) = A.bounded (wave t) (orderedCount S n v) :=
    countDiagonal_commute S ShellObservable.number (measurableSet_singleton (n : ℝ)) hWave t v
  refine ⟨?_, ?_⟩
  · intro r v hv n hn
    rw [hCount, hv n hn, map_zero]
  · intro D v hv
    have h :
        (S.fock ħ).energy.P (Iic D) (A.bounded (wave t) v) =
          A.bounded (wave t) ((S.fock ħ).energy.P (Iic D) v) :=
      countDiagonal_commute S (ShellObservable.charge ħ) (measurable_fst measurableSet_Iic) hWave t v
    rw [h, hv]

end QG.Scalar.Scattering
