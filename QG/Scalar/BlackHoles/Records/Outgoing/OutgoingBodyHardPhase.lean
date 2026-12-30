import QG.Scalar.BlackHoles.Records.Outgoing.OutgoingBodyCarrier
import QG.Spectral.Translations

/-! The quadratic phase of the hard total preserves the canonical outgoing
section and its mounting in the actual complement of the travelling band. -/

noncomputable section

open Filter MeasureTheory Set QG.Spectral
open scoped Classical BigOperators ComplexConjugate

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition QG.Boson QG.Canonical.BH.Driven
open QG.Scalar.Binding
open QG.Scalar.Binding.CalibratedRowSeeds (seedSize)
open QG.Scalar.Binding.GlobalRowSpans (SectionEnergyEnclosure)
open QG.Canonical.BindingRanges (scale rowSpan)

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
  {m n first : ℕ} {R : ℝ} {U : Set ℝ}

private def outgoingHardTotal (c : Constants) (m : ℕ) : ShellObservable ℝ where
  value _ k := Body.bandSum c k (Body.hardBand (scale m))
  measurable _ := QG.Scalar.Binding.RowTablePrice.measurable_bandSum c isOpen_Ioo.measurableSet
  perm _ π k := Equiv.sum_comp π (fun i =>
    if frequency c (k i) ∈ Body.hardBand (scale m) then frequency c (k i) else 0)

/-- The hard kinetic phase appearing in the outgoing wave. -/
def outgoingHardPhaseSymbol (β s : ℝ) : ℂ := wave (β / 2) (s ^ 2)

private theorem outgoingHardPhase_borel (β : ℝ) : IsBoundedBorel (outgoingHardPhaseSymbol β) :=
  ⟨(waveBB (β / 2)).1.comp (measurable_id.pow_const 2), 1, fun s => (waveNorm (β / 2) (s ^ 2)).le⟩

def outgoingHardPhase (x : Realized c) (m : ℕ) (β : ℝ) : Unitary x.H x.H :=
  unitaryPhase ((outgoingHardTotal c m).spectral (RowTableSpectrum.sectors x))
    (outgoingHardPhase_borel β) (by
      funext s
      change conj (wave (β / 2) (s ^ 2)) * wave (β / 2) (s ^ 2) = 1
      rw [Complex.conj_mul', waveNorm]
      norm_num)

private theorem hardPhase_sectionWave (hm : 1024 ≤ m) (β : ℝ)
    (g : Space3 → Sector n) (k : Shell (n + 3)) (σ : Spins (n + 3)) :
    outgoingHardPhaseSymbol β (Body.bandSum c k (Body.hardBand (scale m))) *
      Body.sectionWave p x (scale m) false true U g k σ =
    Body.sectionWave p x (scale m) false true U
      (fun q l τ => outgoingHardPhaseSymbol β (Body.bandSum c l (Body.hardBand (scale m))) * g q l τ) k σ := by
  unfold Body.sectionWave
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  let y (i : Fin 3) := π (Fin.natAdd n i)
  let z (i : Fin n) := π (Fin.castAdd 3 i)
  let q := c.length • ∑ i, k (y i)
  let mark := ∏ i, Body.marker (scale m) false (frequency c (k (y i)))
  let allowed := (∀ i, σ (y i) = sc) ∧ Body.row p c (scale m) false true q (k ∘ z) (σ ∘ z) ∧
    Body.price p c (scale m) true (k ∘ z) ∈ U
  change _ * (if allowed then (mark : ℂ) * g q (k ∘ z) (σ ∘ z) else 0) =
    if allowed then (mark : ℂ) * (_ * g q (k ∘ z) (σ ∘ z)) else 0
  by_cases ha : allowed
  · rw [ite_eq_left ha, ite_eq_left ha]
    by_cases hmark : mark = 0
    · simp only [hmark, Complex.ofReal_zero, zero_mul, mul_zero]
    · have hout (i : Fin 3) : frequency c (k (y i)) ∉ Body.hardBand (scale m) := by
        have hi := Finset.prod_ne_zero_iff.mp hmark i (Finset.mem_univ i)
        intro h
        exact QG.Scalar.Binding.MarkerRows.marker_not_residual hm hm (by omega) (by omega) hi
          (Or.inr (Or.inr (Or.inl h)))
      have hsum : Body.bandSum c k (Body.hardBand (scale m)) =
          Body.bandSum c (k ∘ z) (Body.hardBand (scale m)) := by
        change (outgoingHardTotal c m).value (n + 3) k = _
        rw [← (outgoingHardTotal c m).perm (n + 3) π k]
        change Body.bandSum c (k ∘ π) (Body.hardBand (scale m)) = _
        unfold Body.bandSum
        rw [Fin.sum_univ_add]
        simp only [Function.comp_apply, ← show ∀ i, y i = π (Fin.natAdd n i) from fun _ => rfl,
          ← show ∀ i, z i = π (Fin.castAdd 3 i) from fun _ => rfl, ite_eq_right (hout _),
          Finset.sum_const_zero, add_zero]
      rw [hsum, mul_left_comm]
  · rw [ite_eq_right ha, ite_eq_right ha, mul_zero]

/-- Multiplying by the hard quadratic phase keeps the literal marker and
multiplies only the residual coefficient by the hard phase. -/
theorem outgoingHardPhase_section {v : x.H.E} {g : Space3 → Sector n}
    (hm : 1024 ≤ m) (β : ℝ)
    (hz : ∀ j, j ≠ n + 3 → x.F.wave j v =ᵐ[volume] 0)
    (hw : x.F.wave (n + 3) v =ᵐ[volume] Body.sectionWave p x (scale m) false true U g) :
    let z := outgoingHardPhase x m β v
    (∀ j, j ≠ n + 3 → x.F.wave j z =ᵐ[volume] 0) ∧
    x.F.wave (n + 3) z =ᵐ[volume] Body.sectionWave p x (scale m) false true U
      (fun q k σ => outgoingHardPhaseSymbol β (Body.bandSum c k (Body.hardBand (scale m))) * g q k σ) := by
  have hphase j := (outgoingHardTotal c m).spectral_bounded (RowTableSpectrum.sectors x)
    (outgoingHardPhase_borel β) j v
  refine ⟨fun j hj => ?_, ?_⟩
  · filter_upwards [hphase j, hz j hj] with k hk hzero
    change x.F.wave j (outgoingHardPhase x m β v) k = _ • x.F.wave j v k at hk
    rw [hk, hzero, Pi.zero_apply, smul_zero]
  · filter_upwards [hphase (n + 3), hw] with k hk hwave
    change x.F.wave (n + 3) (outgoingHardPhase x m β v) k = _ • x.F.wave (n + 3) v k at hk
    rw [hk, hwave]
    exact funext (hardPhase_sectionWave hm β g k)

/-- The phase is unitary, with the same cutoff and price-window row in the
actual body register. -/
theorem outgoingHardPhase_mount (T : Sides x R) {old : T.O.E} (hold : ‖old‖ = 1)
    {blank : T.Z.E} (hblank : T.divide.pair old blank = x.o)
    {v : x.H.E} {g : Space3 → Sector n} (β : ℝ)
    (E : SectionEnergyEnclosure p x (p.κ ^ (-8 / 3 : ℝ)) first) (hm : max 1024 first ≤ m)
    (ha : 0 < scale m)
    (hmark : R ^ (-7 / 8 : ℝ) ≤ (scale m) ^ (-1 / 2 : ℝ) -
      (20 * (scale m) ^ (3 / 4 : ℝ))⁻¹)
    (hg : ∀ q k σ, g q k σ ≠ 0 → ∀ i, R ^ (-7 / 8 : ℝ) < frequency c (k i))
    (hz : ∀ j, j ≠ n + 3 → x.F.wave j v =ᵐ[volume] 0)
    (hw : x.F.wave (n + 3) v =ᵐ[volume] Body.sectionWave p x (scale m) false true U g) :
    ∃ w : T.Z.E, ‖w‖ = ‖v‖ ∧ T.divide.pair old w = outgoingHardPhase x m β v ∧
      T.divide.pair old w ∈ rowSpan x p m false U ∧
      (outgoingBodyFrequency x R).P (Ioi (2 * p.κ ^ (-8 / 3 : ℝ) * (scale m) ^ (5 / 3 : ℝ)))
        (T.divide.pair old w) = 0 := by
  obtain ⟨hz', hw'⟩ := outgoingHardPhase_section ((le_max_left 1024 first).trans hm) β hz hw
  obtain ⟨w, hn, hp, hr, hcap⟩ := outgoingSection_mount T hold hblank E
    ((le_max_right 1024 first).trans hm) ha hmark
    (fun q k σ h => hg q k σ (right_ne_zero_of_mul h)) hz' hw'
  exact ⟨w, hn.trans ((outgoingHardPhase x m β).norm_map v), hp, hp ▸ hr, hp ▸ hcap⟩

/-- The compact retuned section with the quadratic hard phase is an exact
unit column of the body register with its canonical row and cutoff. -/
theorem exists_outgoingRetunedHardCarrier (T : Sides x R) {old : T.O.E} (hold : ‖old‖ = 1)
    {blank : T.Z.E} (hblank : T.divide.pair old blank = x.o)
    (E : SectionEnergyEnclosure p x (p.κ ^ (-8 / 3 : ℝ)) first) (hm : max 1024 first ≤ m)
    {s t η L : ℝ} (β : ℝ) (H : HousingRetunedSeparation p m)
    (hcount : ((seedSize m true : ℕ) : ℝ) + 3 ≤ (scale m) ^ 5)
    (hs : s ∈ Icc (scale m / 2) (2 * scale m)) (ht : t ∈ Icc (scale m / 2) (2 * scale m))
    (hround : |s - scale m| < 8 * (scale m) ^ (3 / 4 : ℝ))
    (hclose : |s - t| < (scale m) ^ (1 / 10 : ℝ)) (hU : IsOpen U) (hsU : s ∈ U)
    (hη : 0 < η) (hL : 0 < L)
    (hmark : max (3 * bandwidth R) (R ^ (-7 / 8 : ℝ)) ≤ (scale m) ^ (-1 / 2 : ℝ) -
      (20 * (scale m) ^ (3 / 4 : ℝ))⁻¹)
    (hres : max (3 * bandwidth R) (R ^ (-7 / 8 : ℝ)) ≤ (scale m) ^ (-3 / 4 : ℝ)) :
    ∃ (w : T.Z.E) (ε α : ℝ), 0 < ε ∧ 0 < α ∧ ‖w‖ = 1 ∧
      let v := T.divide.pair old w
      let g : Space3 → Sector (seedSize m true) := fun q k σ =>
        (α : ℂ) * HousingHaar.coefficient (housingRetunedMomenta p c m s t) ε q k σ
      (∀ j, j ≠ seedSize m true + 3 → x.F.wave j v =ᵐ[volume] 0) ∧
      x.F.wave (seedSize m true + 3) v =ᵐ[volume] Body.sectionWave p x (scale m) false true U
        (fun q k σ => outgoingHardPhaseSymbol β (Body.bandSum c k (Body.hardBand (scale m))) * g q k σ) ∧
      v ∈ rowSpan x p m false U ∧
      (outgoingBodyFrequency x R).P (Ioi (2 * p.κ ^ (-8 / 3 : ℝ) * (scale m) ^ (5 / 3 : ℝ))) v = 0 := by
  obtain ⟨w₀, ε, α, hε, hα, hnorm, hz, hw, _, _, _, hg⟩ :=
    exists_outgoingRetunedCarrier T hold hblank E ((le_max_right 1024 first).trans hm)
      H hcount hs ht hround hclose hU hsU hη hL hmark hres
  obtain ⟨w, hwNorm, hp, hr, hc⟩ := outgoingHardPhase_mount T hold hblank β E hm H.positive
    ((le_max_right _ _).trans hmark) (fun q k σ hn => (hg q k σ hn).1) hz hw
  obtain ⟨hz', hw'⟩ := outgoingHardPhase_section ((le_max_left 1024 first).trans hm) β hz hw
  have hunit : ‖T.divide.pair old w₀‖ = 1 := by
    change ‖outgoingBodyVacuumMount T old hold w₀‖ = 1
    rw [LinearIsometry.norm_map, hnorm]
  refine ⟨w, ε, α, hε, hα, hwNorm.trans hunit, ?_⟩
  exact ⟨hp ▸ hz', hp ▸ hw', hr, hc⟩

end QG.Scalar.Records
