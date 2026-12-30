import QG.Scalar.Integration.Placement.RegisteredTaperedClock
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockStationaryAge
import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalBalanceIdentification
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedCoefficientSynthesis

/-! Compare the two installed stationary reads to the age-supported
continuation of the original old input. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical ENNReal NNReal InnerProductSpace

namespace QG.Scalar.Integration

open QG.Scalar.Microscopic QG.Scalar.Evaporation
open QG.Canonical.BH.IdleLaw (Feed Chart Link Live Placement RecoilSpace fieldContinued places actualAt)
open QG.Canonical.BH (Occupation startTime)
open QG.Scalar.Microscopic.PhysicalBalanceIdentification (datedChargeImage)
open QG.ScalarModel.Null QG.Recognition
open QG.Canonical.PartnerFrame (Signs)
open PhysicalStationaryOpening (Family)
open ClockPolygonPlaces (guardedRecoil)
open private radialWindow from QG.Scalar.BlackHoles.Evaporation.Clock.ClockPackedVectorRetention
open private guardedRecoil_memLp guardedRecoil_measurable moment_guard_measurable from QG.Scalar.BlackHoles.Evaporation.Clock.ClockPolygonPlaces
open private installedPackingMargin installedRadialKeys from QG.Scalar.Integration.Emission.RegisteredPackedClockRetention

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b}
  {A : Family B}

private theorem guarded_pair_norm_le (key : Live B) (G : Feed p (A.table.atKey key))
    (u a : RecoilSpace x.H) :
    ∀ᵐ q ∂(volume : Measure (Space3 × ℝ)),
      ‖guardedRecoil key G u q.1 q.2 - guardedRecoil key G a q.1 q.2‖ ≤
        ‖G.recoil.fourier (u - a) q.swap‖ := by
  have hSub := Measure.measurePreserving_swap.quasiMeasurePreserving.ae
    (Lp.coeFn_sub (G.recoil.fourier u) (G.recoil.fourier a))
  filter_upwards [hSub] with q hq
  rw [map_sub, hq]
  by_cases hk : ‖q.1‖ ≤ r key.val.1 ^ (3 / 4 : ℝ)
  · simp [guardedRecoil, hk, Prod.swap]
  · simp [guardedRecoil, hk]

private theorem guarded_pair_integrable (key : Live B) (G : Feed p (A.table.atKey key))
    (u a : RecoilSpace x.H) :
    Integrable (fun q : Space3 × ℝ => ‖guardedRecoil key G u q.1 q.2 -
      guardedRecoil key G a q.1 q.2‖ ^ 2)
      ((volume : Measure Space3).prod (volume : Measure ℝ)) := by
  have hW : MemLp (fun q : Space3 × ℝ => G.recoil.fourier (u - a) q.swap) 2 volume :=
    (Lp.memLp (G.recoil.fourier (u - a))).comp_measurePreserving Measure.measurePreserving_swap
  have hMem := hW.norm.mono' ((guardedRecoil_measurable key G u).sub (guardedRecoil_measurable key G a))
    (guarded_pair_norm_le key G u a)
  exact hMem.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)

private theorem guarded_plateau_integrable (key : Live B) (G : Feed p (A.table.atKey key))
    (u : RecoilSpace x.H) :
    Integrable (fun k => ∫ η in (packedClockPlateau key.val)ᶜ, ‖guardedRecoil key G u k η‖ ^ 2)
      (volume : Measure Space3) := by
  let E : Set (Space3 × ℝ) := Set.univ ×ˢ (packedClockPlateau key.val)ᶜ
  have hE : MeasurableSet E := MeasurableSet.univ.prod measurableSet_Icc.compl
  have hMem : MemLp (fun q : Space3 × ℝ => G.recoil.fourier u q.swap) 2 volume :=
    (Lp.memLp (G.recoil.fourier u)).comp_measurePreserving Measure.measurePreserving_swap
  have hG := hMem.norm.mono' (guardedRecoil_measurable key G u) (ae_of_all _ fun q => by
    by_cases hk : ‖q.1‖ ≤ r key.val.1 ^ (3 / 4 : ℝ)
    · simp [guardedRecoil, hk, Prod.swap]
    · simp [guardedRecoil, hk])
  have hSquare := hG.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  refine ((hSquare.indicator hE).integral_prod_left).congr (ae_of_all _ fun k => ?_)
  change (∫ η, E.indicator (fun q => ‖guardedRecoil key G u q.1 q.2‖ ^ 2) (k, η)) =
    ∫ η in (packedClockPlateau key.val)ᶜ, ‖guardedRecoil key G u k η‖ ^ 2
  rw [← integral_indicator (show MeasurableSet (packedClockPlateau key.val)ᶜ from measurableSet_Icc.compl)]
  apply integral_congr_ae
  exact ae_of_all _ fun η => by simp [E, Set.indicator]

private theorem guarded_projection_error_measurable (key : Live B) (G : Feed p (A.table.atKey key))
    (u : RecoilSpace x.H) (K : PackedRadialKeys key.val) :
    AEStronglyMeasurable (fun k => ∫ η, ‖guardedRecoil key G u k η -
      ClockPackedVectorRetention.projected K (guardedRecoil key G u k) η‖ ^ 2)
      (volume : Measure Space3) := by
  have hProj : AEStronglyMeasurable (fun q : Space3 × ℝ =>
      ClockPackedVectorRetention.projected K (guardedRecoil key G u q.1) q.2) volume := by
    unfold ClockPackedVectorRetention.projected
    apply Finset.aestronglyMeasurable_fun_sum
    intro i _
    exact (Lp.aestronglyMeasurable (K.vector i)).comp_snd.smul
      (moment_guard_measurable key G u (Lp.memLp (K.vector i))).comp_fst
  exact (((guardedRecoil_measurable key G u).sub hProj).norm.pow 2).integral_prod_right'

/-- The actual continuation determines its L² class at every frame
where it is square-integrable. The default is immaterial on the
installed conull set furnished by the placement. -/
def registeredClockAgeSection (key : Live B) (G : Feed p (A.table.atKey key))
    (v : x.H.E) (z : QG.ScalarModel.BH.IdleLaw.Slot) (g : Mat3) (sign : Signs) : RecoilSpace x.H :=
  if h : MemLp (fieldContinued G v g sign z) 2 volume then h.toLp _ else 0

private theorem registeredClockAgeSection_eq (key : Live B) (G : Feed p (A.table.atKey key))
    (v : x.H.E) (z : QG.ScalarModel.BH.IdleLaw.Slot) (g : Mat3) (sign : Signs)
    (u : RecoilSpace x.H) (hu : ⇑u =ᵐ[volume] fieldContinued G v g sign z) :
    registeredClockAgeSection key G v z g sign = u := by
  have h := (Lp.memLp u).ae_eq hu
  rw [registeredClockAgeSection, dite_eq_left h]
  exact Lp.ext (h.coeFn_toLp.trans hu.symm)

/-- The literal physical packing plateau loss, integrated over the
original spatial momentum guard. -/
def registeredClockPlateauCost (key : Live B) (G : Feed p (A.table.atKey key))
    (v : x.H.E) (z : QG.ScalarModel.BH.IdleLaw.Slot) (g : Mat3) (sign : Signs) : ℝ :=
  let U := guardedRecoil key G (registeredClockAgeSection key G v z g sign)
  ∫ k, ∫ η in (packedClockPlateau key.val)ᶜ, ‖U k η‖ ^ 2

open PhysicalPackedCoefficientSynthesis (jointContinuation)
open private guarded reorderRecoil_preserving from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedCoefficientSynthesis

/-- The actual squared plateau loss is integrable on the original
stationary frame law. The joint recoil representative is obtained from
the installed continuation, and agrees with the defined section. -/
theorem registeredClockPlateauCost_integrable (key : Live B) (G : Feed p (A.table.atKey key))
    (v : x.H.E) (z : QG.ScalarModel.BH.IdleLaw.Slot) (sign : Signs) :
    Integrable (fun g => registeredClockPlateauCost key G v z g sign)
      (A.table.atKey key).frame.μ := by
  let μ := (A.table.atKey key).frame.μ
  have : IsProbabilityMeasure μ := (A.table.atKey key).frame.uniform.1
  let U := jointContinuation G v z
    (fun a => (registeredStationaryPolygonContinued A key G v a z).choose)
  let H := guarded key.val (U.transform sign)
  let E : Set ((Mat3 × Space3) × ℝ) := Prod.snd ⁻¹' (packedClockPlateau key.val)ᶜ
  have hE : MeasurableSet E := measurable_snd measurableSet_Icc.compl
  have hH : MemLp H 2 ((μ.prod (volume : Measure Space3)).prod (volume : Measure ℝ)) :=
    ((U.square sign).comp_measurePreserving (reorderRecoil_preserving μ)).indicator
      (measurable_fst.snd.norm measurableSet_Iic).nullMeasurableSet
  have hI := (hH.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).indicator hE
  refine hI.integral_prod_left.integral_prod_left.congr ?_
  filter_upwards [U.section_ae, U.transform_ae] with g hg hU
  have hRep := registeredClockAgeSection_eq key G v z g sign (U.input g sign) (hg sign)
  have hk := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae (hU sign) :
      ∀ᵐ q ∂((volume : Measure Space3).prod (volume : Measure ℝ)),
        U.transform sign (g, q.2, q.1) = G.recoil.fourier (U.input g sign) (q.2, q.1))
  rw [registeredClockPlateauCost, hRep]
  apply integral_congr_ae
  filter_upwards [hk] with k hη
  rw [← integral_indicator (show MeasurableSet (packedClockPlateau key.val)ᶜ from measurableSet_Icc.compl)]
  apply integral_congr_ae
  filter_upwards [hη] with η heq
  change U.transform sign (g, η, k) = G.recoil.fourier (U.input g sign) (η, k) at heq
  have hGuarded : H ((g, k), η) = guardedRecoil key G (U.input g sign) k η := by
    unfold H guarded guardedRecoil
    rw [heq]
  by_cases hBand : η ∈ packedClockPlateau key.val
  · simp [E, Set.indicator, hBand]
  · simp [E, Set.indicator, hBand, hGuarded]

variable (A) {Y : Body.Assignment f p} {D : Placement Y A.table} {L : Chart D}

/-- Squared error of the original installed signed read, before any
subsequent record or phase-space operation. -/
def registeredClockAgeReadError (N : Link D L) (key : Live B) (v out : x.H.E)
    (z : QG.ScalarModel.BH.IdleLaw.Slot) (g : Mat3) (sign : Signs) : ℝ :=
  let U := guardedRecoil key (N.source key) (registeredClockAgeSection key (N.source key) v z g sign)
  ∫ k, ∫ η, ‖U k η - unmixedPackedClockRead A N key z g sign k η out‖ ^ 2

/-- One installed output and its exact signed read on both slot kinds. The age comparison
supplies the age-supported reference for the original section, while the packing synthesis
gives measurability of its read error in spatial momentum. The bound pays the plateau and
old-spectrum costs of that particular input and slot. -/
theorem registeredClockAgeReadAction (N : Link D L)
    (M : ∀ key, PhysicalPackedContinuationL2.MeasurableInputs (N.source key))
    (j : ℕ) (v : x.H.E) (hv : L.positive j v = v) :
    ∃ outputs : Live B → x.H.E, HasSum outputs (D.A j v) ∧ ∀ key,
      let vin := (D.sigma j).P ({key.val} ×ˢ Set.univ) v
      places (N.source key) (N.image key) vin (outputs key) ∧
      ∀ z : QG.ScalarModel.BH.IdleLaw.Slot, ∀ᵐ g ∂(A.table.atKey key).frame.μ,
        ∀ sign : Signs,
          registeredClockAgeReadError A N key vin (outputs key) z g sign ≤
            6 * registeredClockPlateauCost key (N.source key) vin z g sign +
              4 * ClockStationaryAge.translatingCost A N key z vin := by
  obtain ⟨outputs, hSum, hPlace⟩ := registeredPackedClockReadAction A N j v hv
  refine ⟨outputs, hSum, fun key => ⟨(hPlace key).1, fun z => ?_⟩⟩
  filter_upwards [(hPlace key).2 z, (A.table.atKey key).frame.uniform.2.1] with g hRow hg
  obtain ⟨u, hu, hRead⟩ := hRow
  intro sign
  let vin := (D.sigma j).P ({key.val} ×ˢ Set.univ) v
  let G := N.source key
  let actual := guardedRecoil key G (u sign)
  let K := installedRadialKeys A key
  have hs := PackedRadialBins.reserve_pos (installedPackingMargin A key)
  obtain ⟨a, _, hGap, hTime⟩ := ClockRegisteredAge.exists_guarded_comparison key G (M key)
    hg sign z vin (hu sign) hs
  let comp := guardedRecoil key G a
  let loss := fun k => ∫ η, ‖actual k η - unmixedPackedClockRead A N key z g sign k η (outputs key)‖ ^ 2
  let plateau := fun k => ∫ η in (packedClockPlateau key.val)ᶜ, ‖actual k η‖ ^ 2
  let gap := fun k => ∫ η, ‖actual k η - comp k η‖ ^ 2
  have hEq : ∀ᵐ k ∂(volume : Measure Space3),
      (fun η => unmixedPackedClockRead A N key z g sign k η (outputs key)) =ᵐ[volume]
        ClockPackedVectorRetention.projected K (actual k) := hRead.mono fun _ h => (h sign).1
  have hBound : ∀ᵐ k ∂(volume : Measure Space3), loss k ≤ 6 * plateau k + 4 * gap k := by
    filter_upwards [hEq, hTime, guardedRecoil_memLp key G (u sign)] with k hReadAt hTail hMem
    have hPlateau : (∫ η, (1 - scaledPackingTaper key.val η ^ 2) * ‖actual k η‖ ^ 2) ≤ plateau k :=
      ClockAgeRetention.taper_deficit_le hs hMem
    have h := ClockTaperedRetention.read_error K hs hMem hReadAt
    change (∫ t in (radialWindow key.val)ᶜ,
      ‖TerminalSpectatorTail.transform (ClockTaperedRetention.tapered key.val (actual k)) t‖ ^ 2)
        ≤ 2 * (plateau k + gap k) at hTail
    change loss k ≤ 2 * ((∫ η, (1 - scaledPackingTaper key.val η ^ 2) *
      ‖actual k η‖ ^ 2) +
      ∫ t in (radialWindow key.val)ᶜ,
        ‖TerminalSpectatorTail.transform (ClockTaperedRetention.tapered key.val (actual k)) t‖ ^ 2) at h
    linarith only [h, hTail, hPlateau]
  have hMeas : AEStronglyMeasurable loss volume := by
    apply (guarded_projection_error_measurable key G (u sign) K).congr
    filter_upwards [hEq] with k hk
    apply integral_congr_ae
    filter_upwards [hk] with η hη
    rw [hη]
  have hPlat : Integrable plateau := guarded_plateau_integrable key G (u sign)
  have hDiff : Integrable gap := (guarded_pair_integrable key G (u sign) a).integral_prod_left
  have hMaj := (hPlat.const_mul 6).add (hDiff.const_mul 4)
  have hLossNonneg : ∀ k, 0 ≤ loss k := fun _ => integral_nonneg fun _ => sq_nonneg _
  have hLoss : Integrable loss := hMaj.mono' hMeas
    (hBound.mono fun k hk => by rwa [Real.norm_of_nonneg (hLossNonneg k)])
  rw [registeredClockAgeReadError, registeredClockPlateauCost,
    registeredClockAgeSection_eq key G vin z g sign (u sign) (hu sign)]
  change (∫ k, loss k) ≤ 6 * (∫ k, plateau k) + 4 * ClockStationaryAge.translatingCost A N key z vin
  refine (integral_mono_ae hLoss hMaj hBound).trans ?_
  change (∫ k, 6 * plateau k + 4 * gap k) ≤
    6 * (∫ k, plateau k) + 4 * ClockStationaryAge.translatingCost A N key z vin
  rw [integral_add (hPlat.const_mul 6) (hDiff.const_mul 4), integral_const_mul, integral_const_mul]
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hGap (by norm_num))

abbrev RegisteredClockRow (B : QG.Canonical.BH.System w f J F) :=
  Live B × QG.ScalarModel.BH.IdleLaw.Slot × Signs

/-- A nonnegative weight for each live key, slot and original sign. The
integral uses that key's stationary frame law. -/
def weightedClockFrameCost (weight : RegisteredClockRow B → ℝ≥0)
    (cost : RegisteredClockRow B → Mat3 → ℝ) : ℝ≥0∞ :=
  ∑' e, (weight e : ℝ≥0∞) * ∫⁻ g, ENNReal.ofReal (cost e g) ∂(A.table.atKey e.1).frame.μ

def registeredClockIncident (j : ℕ) (v : x.H.E) (key : Live B) : x.H.E :=
  (D.sigma j).P ({key.val} ×ˢ Set.univ) v

def registeredClockPlateauBudget (N : Link D L)
    (weight : RegisteredClockRow B → ℝ≥0) (j : ℕ) (v : x.H.E) : ℝ≥0∞ :=
  weightedClockFrameCost A weight fun e g =>
    registeredClockPlateauCost e.1 (N.source e.1) (registeredClockIncident A (D := D) j v e.1)
      e.2.1 g e.2.2

def registeredClockTranslatingBudget (N : Link D L)
    (weight : RegisteredClockRow B → ℝ≥0) (j : ℕ) (v : x.H.E) : ℝ≥0∞ :=
  ∑' e, (weight e : ℝ≥0∞) *
    ENNReal.ofReal (ClockStationaryAge.translatingCost A N e.1 e.2.1
      (registeredClockIncident A (D := D) j v e.1))

def registeredClockReadBudget (N : Link D L)
    (weight : RegisteredClockRow B → ℝ≥0) (j : ℕ) (v : x.H.E)
    (outputs : Live B → x.H.E) : ℝ≥0∞ :=
  weightedClockFrameCost A weight fun e g =>
    registeredClockAgeReadError A N e.1 (registeredClockIncident A (D := D) j v e.1)
      (outputs e.1) e.2.1 g e.2.2

/-- The actual placed outputs furnish both the individual comparisons and
their weighted bound. The two physical budgets involve only the input. -/
structure RegisteredClockRead (N : Link D L) (j : ℕ) (v : x.H.E) where
  outputs : Live B → x.H.E
  sum_outputs : HasSum outputs (D.A j v)
  placement : ∀ key, places (N.source key) (N.image key)
    (registeredClockIncident A (D := D) j v key) (outputs key)
  comparison : ∀ key z, ∀ᵐ g ∂(A.table.atKey key).frame.μ, ∀ sign,
    registeredClockAgeReadError A N key (registeredClockIncident A (D := D) j v key)
      (outputs key) z g sign ≤
      6 * registeredClockPlateauCost key (N.source key) (registeredClockIncident A (D := D) j v key)
        z g sign +
      4 * ClockStationaryAge.translatingCost A N key z (registeredClockIncident A (D := D) j v key)

def installedRegisteredClockRead (N : Link D L)
    (M : ∀ key, PhysicalPackedContinuationL2.MeasurableInputs (N.source key))
    (j : ℕ) (v : x.H.E) (hv : L.positive j v = v) : RegisteredClockRead A N j v :=
  let h := registeredClockAgeReadAction A N M j v hv
  ⟨h.choose, h.choose_spec.1, fun key => (h.choose_spec.2 key).1,
    fun key => (h.choose_spec.2 key).2⟩

theorem RegisteredClockRead.weighted {N : Link D L} {j : ℕ} {v : x.H.E}
    (read : RegisteredClockRead A N j v) (weight : RegisteredClockRow B → ℝ≥0) :
    registeredClockReadBudget A N weight j v read.outputs ≤
      6 * registeredClockPlateauBudget A N weight j v +
        4 * registeredClockTranslatingBudget A N weight j v := by
  let P (e : RegisteredClockRow B) (g : Mat3) := ENNReal.ofReal
    (registeredClockPlateauCost e.1 (N.source e.1) (registeredClockIncident A (D := D) j v e.1)
      e.2.1 g e.2.2)
  let T (e : RegisteredClockRow B) := ENNReal.ofReal
    (ClockStationaryAge.translatingCost A N e.1 e.2.1 (registeredClockIncident A (D := D) j v e.1))
  let U (e : RegisteredClockRow B) (g : Mat3) := ENNReal.ofReal
    (registeredClockAgeReadError A N e.1 (registeredClockIncident A (D := D) j v e.1)
      (read.outputs e.1) e.2.1 g e.2.2)
  let μ (e : RegisteredClockRow B) := (A.table.atKey e.1).frame.μ
  have hRow (e : RegisteredClockRow B) :
      (∫⁻ g, U e g ∂μ e) ≤ 6 * (∫⁻ g, P e g ∂μ e) + 4 * T e := by
    have hAE : ∀ᵐ g ∂μ e, U e g ≤ 6 * P e g + 4 * T e := by
      filter_upwards [read.comparison e.1 e.2.1] with g hg
      have hp : 0 ≤ registeredClockPlateauCost e.1 (N.source e.1)
          (registeredClockIncident A (D := D) j v e.1) e.2.1 g e.2.2 :=
        integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
      have ht : 0 ≤ ClockStationaryAge.translatingCost A N e.1 e.2.1
          (registeredClockIncident A (D := D) j v e.1) := by
        unfold ClockStationaryAge.translatingCost
        exact mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
      have H := ENNReal.ofReal_le_ofReal (hg e.2.2)
      rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) hp) (mul_nonneg (by norm_num) ht),
        ENNReal.ofReal_mul (by norm_num : 0 ≤ (6 : ℝ)),
        ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ)),
        ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat] at H
      exact H
    have : IsProbabilityMeasure (μ e) := (A.table.atKey e.1).frame.uniform.1
    refine (lintegral_mono_ae hAE).trans_eq ?_
    rw [lintegral_add_right _ measurable_const,
      lintegral_const_mul' 6 _ (by simp), lintegral_const]
    simp
  change (∑' e, (weight e : ℝ≥0∞) * ∫⁻ g, U e g ∂μ e) ≤
    6 * (∑' e, (weight e : ℝ≥0∞) * ∫⁻ g, P e g ∂μ e) +
      4 * (∑' e, (weight e : ℝ≥0∞) * T e)
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro e
  rw [← mul_left_comm (weight e : ℝ≥0∞), ← mul_left_comm (weight e : ℝ≥0∞), ← mul_add]
  exact mul_le_mul_right (hRow e) _

/-- The positive part of the actual installed sine column, at the
original late cut. -/
def registeredClockPositive (j : ℕ) (ρ : x.H.E) : x.H.E :=
  L.positive j (D.sine j (D.Q j (lateInput f ρ)))

private theorem registeredClockPositive_fixed (j : ℕ) (ρ : x.H.E) :
    L.positive j (registeredClockPositive A (L := L) j ρ) =
      registeredClockPositive A (L := L) j ρ := by
  exact DFunLike.congr_fun (L.halves j).1.2 (D.sine j (D.Q j (lateInput f ρ)))

/-- The occupied launch data at one radius and the three exact generator
values for each original pulse. -/
structure RegisteredClockLaunch (B : QG.Canonical.BH.System w f J F) (R : ℝ) where
  stock : Occupation B
  reached : stock.first ≤ R
  generator : Bool → Fin 3 → x.H.E
  graph : ∀ i l, Graph x.D.energy.operator ((stock.cols i R reached).enter (ket l)) (generator i l)

/-- The false branch is the reached stock and the true branch is the
inverse-mass multiple of its original true-generator image. -/
def RegisteredClockLaunch.test {R : ℝ} (S : RegisteredClockLaunch B R)
    (i charge : Bool) (t : ℝ) (v : Letters.E) : x.H.E :=
  if charge then (c.mass)⁻¹ • datedChargeImage (S.generator i) t v else
    actualAt S.stock i S.reached t v

theorem RegisteredClockLaunch.currentGraph {R : ℝ} (S : RegisteredClockLaunch B R)
    (i : Bool) (t : ℝ) (v : Letters.E) :
    Graph x.D.energy.operator (S.test i false t v) (datedChargeImage (S.generator i) t v) :=
  actualAt_graph_of_basis (A := S.stock) (i := i) (h := S.reached) (S.generator i) (S.graph i) t v

/-- One link reads either physical column without changing the
placement, original momentum guard, or stationary frame law. -/
def RegisteredClockLaunch.read {R : ℝ} (S : RegisteredClockLaunch B R)
    (N : Link D L) (M : ∀ key, PhysicalPackedContinuationL2.MeasurableInputs (N.source key))
    (i charge : Bool) (t : ℝ) (v : Letters.E) (j : ℕ) :
    RegisteredClockRead A N j (registeredClockPositive A (L := L) j (S.test i charge t v)) :=
  installedRegisteredClockRead A N M j _ (registeredClockPositive_fixed A j _)

private theorem clock_rate_absorb {R q : ℝ} (hR : 10 ≤ R) :
    6 * R ^ (-(2 * q + 1)) + 4 * R ^ (-(2 * q + 1)) ≤ (R ^ (-q)) ^ 2 := by
  have hp : 0 < R := by linarith
  calc
    _ = 10 * R ^ (-(2 * q + 1)) := by ring
    _ = (10 / R) * (R ^ (-q)) ^ 2 := by
      rw [show -(2 * q + 1) = (-q + -q) + (-1) by ring, Real.rpow_add hp,
        Real.rpow_add hp, Real.rpow_neg_one]
      ring
    _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) ((div_le_one hp).2 hR)

/-- Rapid decay of both literal physical budgets gives one squared-error
bound on the entire original time slab and unit ball, uniformly in
both pulses, both physical columns and all clock stages. The read
depends only on the installed data and the tested column. -/
theorem registeredClockAgeRapid (N : Link D L)
    (M : ∀ key, PhysicalPackedContinuationL2.MeasurableInputs (N.source key))
    (S : ∀ R : ℝ, R ≥ 10 → RegisteredClockLaunch B R)
    (weight : ℝ → RegisteredClockRow B → ℝ≥0) (C : ℝ)
    (budgets : ∀ p : ℝ, 0 < p → ∀ᶠ R : ℝ in atTop, ∀ hR : 10 ≤ R,
      ∀ (i charge : Bool) (t : ℝ), t ∈ Icc (startTime B R) (C * R ^ 3) →
      ∀ v : Letters.E, ‖v‖ ≤ 1 → ∀ j : ℕ,
        let ρ := registeredClockPositive A (L := L) j ((S R hR).test i charge t v)
        registeredClockPlateauBudget A N (weight R) j ρ ≤ ENNReal.ofReal (R ^ (-p)) ∧
        registeredClockTranslatingBudget A N (weight R) j ρ ≤ ENNReal.ofReal (R ^ (-p))) :
    ∀ q : ℝ, 0 < q → ∀ᶠ R : ℝ in atTop, ∀ hR : 10 ≤ R,
      ∀ (i charge : Bool) (t : ℝ), t ∈ Icc (startTime B R) (C * R ^ 3) →
      ∀ v : Letters.E, ‖v‖ ≤ 1 → ∀ j : ℕ,
        let ρ := registeredClockPositive A (L := L) j ((S R hR).test i charge t v)
        let read := (S R hR).read A N M i charge t v j
        registeredClockReadBudget A N (weight R) j ρ read.outputs ≤
          ENNReal.ofReal ((R ^ (-q)) ^ 2) := by
  intro q hq
  filter_upwards [budgets (2 * q + 1) (by linarith)] with R hBudget hR i charge t ht v hv j
  obtain ⟨hP, hT⟩ := hBudget hR i charge t ht v hv j
  refine (((S R hR).read A N M i charge t v j).weighted A (weight R)).trans ?_
  refine (add_le_add (mul_le_mul_right hP (6 : ℝ≥0∞)) (mul_le_mul_right hT (4 : ℝ≥0∞))).trans ?_
  rw [← ENNReal.ofReal_ofNat 6, ← ENNReal.ofReal_ofNat 4,
    ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (6 : ℝ)),
    ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ)),
    ← ENNReal.ofReal_add
      (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _))
      (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _))]
  exact ENNReal.ofReal_le_ofReal (clock_rate_absorb hR)

end QG.Scalar.Integration
