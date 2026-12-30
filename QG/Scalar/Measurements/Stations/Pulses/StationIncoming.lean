import QG.Scalar.Measurements.Survey.Apparatus.NativeWriterTerminal
import QG.Witness.SpectralStock
import QG.Recognition.Fourier

/-! Incoming station energy on the occupied columns of a physical flag bank. -/

noncomputable section

open MeasureTheory
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null ScalarModel.Shares Canonical Canonical.Stations Canonical.FlagStock
  Recognition Witness
open QG.Scalar.Laboratory.NativeWriterAdmission (equipmentFor equipmentFor_reduced)

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {c : Constants} {x : Realized c} {L : ℝ}

private theorem mean_of_level {H : Hilbert} {B : Spectrum H} {a : ℝ} (ρ : State H)
    (phase : ∀ t, ρ.read (B.bounded (forward c.hbar t)) = cis (-t * a / L)) :
    ρ.mean B = ENNReal.ofReal (c.hbar / L * a) := by
  have hLaw : stateLaw ρ B = Measure.dirac (c.hbar / L * a) := by
    apply forwardDetermines c.quantum
    intro t
    rw [← readSpectral _ _ (forwardBB _ _), phase, integral_dirac, forward, cis,
      show t * (c.hbar / L * a) / c.hbar = t * a / L by field_simp [c.quantum.ne'],
      neg_mul, neg_div, Complex.ofReal_neg, mul_neg, neg_mul]
  rw [trueMean, hLaw, lintegral_dirac]

private theorem encoded_in_span {H K : Hilbert} (I : Iso H K) (V : Submodule ℂ K.E)
    [V.HasOrthogonalProjection] (hI : isometry I V.starProjection = 1) (u : H.E) :
    I u ∈ V := by
  have hx : ⟪I u, V.starProjection (I u)⟫_ℂ = ⟪I u, I u⟫_ℂ := by
    rw [I.inner_map_map]
    calc
      _ = ⟪u, isometry I V.starProjection u⟫_ℂ :=
        (sandwichEntry I.toContinuousLinearMap _ u u).symm
      _ = _ := by rw [hI, one_apply_eq_self]
  have hz : ⟪I u, I u - V.starProjection (I u)⟫_ℂ = 0 := by
    rw [inner_sub_right, hx, sub_self]
  apply Submodule.starProjection_eq_self_iff.mp
  symm
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_right, ← inner_conj_symm, hz, map_zero,
    Submodule.starProjection_inner_eq_zero _ _ (V.starProjection_apply_mem _), sub_zero]

private theorem incoming_phase {ι Key Group : Type} [Fintype Group]
    {P : Apparatus x} {R : Columns P.equipment ((ι → ℕ) × (Key → Bool))}
    {A : Incoming R} {key : Group → Key} {F : ∀ i, StationFlags.Flag P R (key i) L}
    {E : ∀ i, StationFlags.Exit (F i)} (B : Bank A key F E)
    (idle : ∀ t z, A.spectrum.bounded (forward c.hbar t) z = z)
    (t : ℝ) (n : ι → ℕ) (z : A.idle.E) :
    P.A.bounded (forward c.hbar t) (A.column n z) =
      cis (-t * (∑ i, (F i).incomingEnergy) / L) • A.column n z := by
  simpa only [FlagStock.Incoming.column, B.incoming, idle, levelEnergy, ite_true] using
    B.free (fun _ => true) (fun _ _ => rfl) n z t

variable {w : Field x} {S : History → Tangent} {e : Canonical.Background x}
  {b : ℝ} {χ : Test} {H : Harmonics} {P : Prior e χ b H}
  {N : ℕ} {C : ℝ} {k : Scale N} {A : Slots P k} {T : PilotPlan w P N L C}
  {C₅ : Encoder} {E : Code k C₅} {β : P.box}

/-- Every message, including coherent superpositions of number columns, pays
the same energy on the all-true bank with stationary residual stock. -/
theorem writerEquipment_mean (W : Writer w S P A E β L C)
    (idle : ∀ t z, W.flagIncoming.spectrum.bounded (forward c.hbar t) z = z)
    (ρ : State k.Message) :
    (equipmentFor W ρ).mean W.lab.A =
      ENNReal.ofReal (c.hbar / L * ∑ j, (W.battery j).incomingEnergy) := by
  let s := {v | ∃ n z, v = W.flagIncoming.column n z}
  let V := (Submodule.span ℂ s).topologicalClosure
  let _ : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hI : isometry W.encoded V.starProjection = 1 := by
    rw [← W.encodedPull]
    exact W.flagStockStart
  apply mean_of_level
  intro t
  let R := W.lab.A.bounded (forward c.hbar t)
  let f := cis (-t * (∑ i, (W.battery i).incomingEnergy) / L)
  have hSub : V ≤ (R - f • (1 : Op W.lab.equipment)).ker := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (ContinuousLinearMap.isClosed_ker _)
    rintro v ⟨n,z,rfl⟩
    change (R - f • 1) (W.flagIncoming.column n z) = 0
    rw [sub_apply, smul_apply, one_apply_eq_self, sub_eq_zero]
    exact incoming_phase W.flagStock idle t n z
  have hRead : W.ports R = f • (1 : Op k.Message) := by
    rw [W.encodedPull]
    apply operatorDiag
    intro u
    have h := hSub (encoded_in_span W.encoded V hI u)
    change (R - f • 1) (W.encoded u) = 0 at h
    rw [sub_apply, smul_apply, one_apply_eq_self, sub_eq_zero] at h
    change ⟪u, sandwich W.encoded.toContinuousLinearMap R u⟫_ℂ = _
    rw [sandwichEntry, LinearIsometry.coe_toContinuousLinearMap, h, inner_smul_right,
      W.encoded.inner_map_map, smul_apply, one_apply_eq_self, inner_smul_right]
  rw [equipmentFor_reduced W ρ, hRead, readScale, readOne, mul_one]

/-- The fresh receiver has the exact sum of the incoming levels of every
group, independently of which mask will later enable it. -/
theorem readerStock_mean (D : Reader w S A T)
    (idle : ∀ t z, D.flagIncoming.spectrum.bounded (forward c.hbar t) z = z) :
    D.stock.mean D.lab.A =
      ENNReal.ofReal (c.hbar / L * ∑ i, (D.battery i).incomingEnergy) := by
  obtain ⟨z,hz,hRead⟩ := D.flagStockStart
  apply mean_of_level
  intro t
  rw [hRead, ev, incoming_phase (D.flagStock ∅ (fun _ => 0)) idle, inner_smul_right,
    inner_self_eq_norm_sq_to_K]
  simp [FlagStock.Incoming.column, hz]

end QG.Scalar.Measurements.Stations
