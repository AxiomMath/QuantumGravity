import QG.Scalar.Scattering.LowerClock.LowerClockBareReconstruction
import QG.Scalar.Scattering.LowerClock.LowerClockBandSlots
import QG.Scalar.Scattering.PairComparison.PairBandSupport

/-! Absolute angular integrability and the graph-identified signed lower ends. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical ActiveBands
open Canonical.LowerClock (cut)

set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c}

open private LowerClockCartesianL2 from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private lowerClock_cartesianMeasure from QG.Scalar.Scattering.LowerClock.LowerClockCartesianReturn
open private lowerClock_slotTerm lowerClock_slotMeasure lowerClock_slotLeft lowerClock_slotRight
  lowerClock_slot_coords_quasi from QG.Scalar.Scattering.LowerClock.LowerClockSlotForm
open private lowerClock_cutKernel from QG.Scalar.Scattering.LowerClock.LowerClockSlotBounds
open private lowerClock_bandSlotBounds from QG.Scalar.Scattering.LowerClock.LowerClockBandSlots
open private lowerClock_cut_raw_left_zero from QG.Scalar.Scattering.LowerClock.LowerClockSlotEntry
open private summable_bare_spectatorColumn from
  QG.Scalar.Scattering.LowerClock.LowerClockBareReconstruction

private theorem integrable_tsum_band_norm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℂ} (hI : ∀ b, Integrable (f b) μ)
    (hS : Summable (fun b => ∫ z, ‖f b z‖ ∂μ))
    (hPoint : ∀ z, Summable (fun b => ‖f b z‖)) :
    Integrable (fun z => ∑' b, ‖f b z‖) μ := by
  let L (z : α) := ∑' b, ‖f b z‖ₑ
  have hMeas : AEMeasurable L μ := AEMeasurable.tsum fun i => (hI i).1.enorm
  have hFin : (∫⁻ z, L z ∂μ) ≠ ∞ := by
    rw [show L = (fun z => ∑' b, ‖f b z‖ₑ) from rfl,
      lintegral_tsum (fun i => (hI i).1.enorm)]
    simp_rw [← ofReal_integral_norm_eq_lintegral_enorm (hI _)]
    exact hS.tsum_ofReal_ne_top
  apply (integrable_toReal_of_lintegral_ne_top hMeas hFin).congr
  exact ae_of_all _ fun z => by
    change (∑' b, ‖f b z‖ₑ).toReal = _
    simp_rw [← ofReal_norm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun b => norm_nonneg _) (hPoint z),
      ENNReal.toReal_ofReal (tsum_nonneg fun b => norm_nonneg _)]

private theorem lowerClock_bareEnvelope_slots (p : Packets x) (A : CollisionData) (d : Data)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A) :
    ∃ E > (0 : ℝ), ∀ B ∈ Ioc 0 E, ∀ N u v m l n (a : Spins n),
      Integrable (fun z : Shell n × (Shell (2+m) × Shell (2+l)) =>
        ∑' b, ‖spectatorColumn (block d A c b) (2+m) (2+l) n
          (cut x B N u) (cut x B N v) a z.1 z.2‖)
        (lowerClock_slotMeasure p m l n) := by
  obtain ⟨E, hE, hslots⟩ := lowerClock_bandSlotBounds p A d hA hS hrows
  refine ⟨E, hE, fun B hB N u v m l n a => ?_⟩
  let D := gateActiveCap c B n
  let μ := lowerClock_slotMeasure p m l n
  have hD : D ∈ Ioc 0 E := ⟨gateActiveCap_pos hB.1 n, (gateActiveCap_le n).trans hB.2⟩
  obtain ⟨C, hsumC, _, hslots⟩ := hslots D hD m l n
  let U := cut x B N u
  let V := cut x B N v
  let K (b : ℕ) := block d A c b (2+m) (2+l)
  let F (b : ℕ) (z : Shell n × (Shell (2+m) × Shell (2+l))) :=
    spectatorColumn (block d A c b) (2+m) (2+l) n U V a z.1 z.2
  let uRaw (i : Spins (2+m)) (z : Shell n × Shell (2+m)) :=
    x.F.wave (2+m+n) U (Fin.append z.2 z.1) (Fin.append i a)
  let vRaw (j : Spins (2+l)) (z : Shell n × Shell (2+l)) :=
    x.F.wave (2+l+n) V (Fin.append z.2 z.1) (Fin.append j a)
  have hu (i : Spins (2+m)) : MemLp (uRaw i) 2 (lowerClock_cartesianMeasure m n) :=
    wave_append_cartesian_memLp U (Fin.append i a)
  have hv (j : Spins (2+l)) : MemLp (vRaw j) 2 (lowerClock_cartesianMeasure l n) :=
    wave_append_cartesian_memLp V (Fin.append j a)
  let uL (i : Spins (2+m)) : LowerClockCartesianL2 m n := (hu i).toLp (uRaw i)
  let vL (j : Spins (2+l)) : LowerClockCartesianL2 l n := (hv j).toLp (vRaw j)
  let q (b : ℕ) (i : Spins (2+m)) (j : Spins (2+l)) :=
    lowerClock_slotTerm c (lowerClock_cutKernel D (K b)) i j (uL i) (vL j)
  have hq (b i j) : Integrable (q b i j) μ := (hslots b i j (uL i) (vL j)).1
  have hh (b i j) : (∫ z, ‖q b i j z‖ ∂μ) ≤ C b * ‖uL i‖ * ‖vL j‖ :=
    (hslots b i j (uL i) (vL j)).2
  obtain ⟨hL,hR⟩ := lowerClock_slot_coords_quasi p m l n
  have hEq (b : ℕ) : F b =ᵐ[μ] fun z => ∑ i, ∑ j, q b i j z := by
    filter_upwards [lowerClock_cut_raw_left_zero p m l n N B u a,
      ae_all_iff.mpr (fun i => hL.ae (hu i).coeFn_toLp),
      ae_all_iff.mpr (fun j => hR.ae (hv j).coeFn_toLp)] with z hz hleft hright
    dsimp only [F, spectatorColumn, contraction]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp only [q, lowerClock_slotTerm]
    have eU : uL i (lowerClock_slotLeft c z) = uRaw i (lowerClock_slotLeft c z) := hleft i
    have eV : vL j (lowerClock_slotRight c z) = vRaw j (lowerClock_slotRight c z) := hright j
    rw [eU, eV]
    by_cases hcap : (total z.2.1).1 ≤ D
    · simp only [K, lowerClock_cutKernel, hcap, ite_true, lowerClock_slotLeft,
        lowerClock_slotRight, spectator, invariant, uRaw, vRaw]
    · have hzero := hz (lt_of_not_ge hcap)
      change spectator x U z.1 a z.2.1 = 0 at hzero
      have hi := congrFun hzero i
      dsimp only [spectator, invariant, Pi.zero_apply] at hi
      simp only [K, lowerClock_cutKernel, hcap, ite_false, lowerClock_slotLeft,
        lowerClock_slotRight, spectator, invariant, uRaw, vRaw, hi, mul_zero]
  have hI (b : ℕ) : Integrable (F b) μ :=
    (integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hq b i j))).congr
      (hEq b).symm
  let W (b : ℕ) := ∑ i, ∑ j, C b * ‖uL i‖ * ‖vL j‖
  have hW : Summable W := summable_sum fun i _ => summable_sum fun j _ =>
    (hsumC.mul_right ‖uL i‖).mul_right ‖vL j‖
  have hS (b : ℕ) : (∫ z, ‖F b z‖ ∂μ) ≤ W b := by
    let g z := ∑ i, ∑ j, ‖q b i j z‖
    have hg : Integrable g μ := integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => (hq b i j).norm
    have hFg : ∀ᵐ z ∂μ, ‖F b z‖ ≤ g z :=
      (hEq b).mono fun z hz => hz ▸
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    refine (integral_mono_ae (hI b).norm hg hFg).trans ?_
    dsimp only [g, W]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (hq b i j).norm))]
    simp_rw [integral_finsetSum _ (fun j _ => (hq b _ j).norm)]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hh b i j
  exact integrable_tsum_band_norm hI
    (hW.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hS)
    (fun z => summable_bare_spectatorColumn d A (by omega) (by omega) U V a z)

/-- For both physically gated columns, the absolute angular sum is integrable
on spectator Cartesian volume times the prescribed conserving measure. -/
theorem lowerClock_bareEnvelope (p : Packets x) (A : CollisionData) (d : Data)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A) :
    ∃ E > (0 : ℝ), ∀ B ∈ Ioc 0 E, ∀ N u v r s n, 2 ≤ r → 2 ≤ s → ∀ a : Spins n,
      Integrable (fun z : Shell n × (Shell r × Shell s) =>
        ∑' b, ‖spectatorColumn (block d A c b) r s n
          (cut x B N u) (cut x B N v) a z.1 z.2‖)
        ((volume : Measure (Shell n)).prod (p.measure r s)) := by
  obtain ⟨E, hE, h⟩ := lowerClock_bareEnvelope_slots p A d hA hS hrows
  refine ⟨E, hE, fun B hB N u v r s n hr hs a => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, r = 2+m := ⟨r-2, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ l, s = 2+l := ⟨s-2, by omega⟩
  exact h B hB N u v m l n a

/-- Summing the bare entries on any finite-count test gives the exact
canonical gated Wick pairing on the same two columns. -/
theorem lowerClock_bareEntries_hasSum (p : Packets x) (A : CollisionData) (d : Data)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A) :
    ∃ E > (0 : ℝ), ∀ B ∈ Ioc 0 E, ∀ N (u v : x.H.E),
      HasSum (fun b =>
        ∑ a ∈ Finset.Icc 2 N, ∑ s ∈ Finset.Icc 2 N, ∑ n ∈ Finset.range (min a s-1),
          RadialForms.lifted x (RadialForms.entry p (block d A c b (a-n) (s-n))) n
            (cut x B N u) (cut x B N v))
        (liftElement p (prescribedBlock A c true) N (cut x B N u) (cut x B N v)) := by
  obtain ⟨E, hE, hEnv⟩ := lowerClock_bareEnvelope p A d hA hS hrows
  refine ⟨E, hE, fun B hB N u v => lowerClock_bareEntries_of_lift p A d N _ _ ?_⟩
  intro r s n hr hs
  exact lowerClock_bareLift_hasSum p A d hr hs _ _ (activeBands_offPairPoles p r s hr hs)
    (hEnv B hB N u v r s n hr hs)

/-- At both signed ends the uncompressed represented angular series converges
strongly to the prescribed gated Wick graph action with its signed half phase. -/
theorem lowerClock_hasFreeEnds (p : Packets x) (A : CollisionData) (d : Data)
    (ϑ : LogMass.Cutoff) (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2)
    (hrows : LowerOrdinaryRows p A) (g : GeneratorLaw p A true) :
    ∃ E > (0 : ℝ), ∀ B ∈ Ioc 0 E, ∀ G : LowerClockGatedOperator p A ϑ d B, G.HasFreeEnds := by
  obtain ⟨E₁, hE₁, hEnds⟩ := lowerClock_hasFreeEnds_of_bareEnvelope p A d ϑ hA hS hrows g
    (activeBands_offPairPoles p)
  obtain ⟨E₂, hE₂, hEnv⟩ := lowerClock_bareEnvelope p A d hA hS hrows
  refine ⟨min E₁ E₂, lt_min hE₁ hE₂, fun B hB => ?_⟩
  apply hEnds B ⟨hB.1, hB.2.trans (min_le_left _ _)⟩
  intro N u v _ _ r s n hr hs a
  exact hEnv B ⟨hB.1, hB.2.trans (min_le_right _ _)⟩ N u v r s n hr hs a

end QG.Scalar.Scattering
