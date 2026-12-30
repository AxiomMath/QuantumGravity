import QG.Scalar.Laboratory.Newton.Probes.NewtonHitDistance
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitSplit

/-! Operator-norm capture with a count cut only on the physical band. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering QG.Scalar.Microscopic.BandFockProduct
open QG.Scalar.Laboratory
open Canonical.RadialDelay (Bump)
open QG.Scalar.Integration.RegisteredNearby QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The lifted hit fixes the high selected output after a count cut
confined to the same band. The exterior factor is arbitrary. -/
theorem broad_band_capture (c : Constants) {V : Set Space3} (hV : MeasurableSet V)
    {d : ℕ} (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (hs : ∀ i, ∀ᵐ k ∂volume, k ∉ V → e i k = 0) (m : ℕ) :
    let R := 1 - newton_hit_occupation_cut completedSectors e he ho 15
    let B := ((relativeEntry_countBandNumber V hV).spectral completedSectors).P (Iic (m : ℝ))
    hitProjection c hV m (fun i => newtonHitPosition (e i)) * R * B = R * B := by
  intro R B
  let E := fun i => newtonHitPosition (e i)
  let P := hitProjection c hV m E
  let S := hitBand c V m E
  let : CompleteSpace S := (hitBand_closed c V m E).completeSpace_coe
  apply ContinuousLinearMap.ext_on (join_dense (x := base c) hV)
  rintro _ ⟨u, w, hu, hw, rfl⟩
  change P (R (B (join hV hu hw))) = R (B (join hV hu hw))
  let hwCut := inRegion_project hw ShellObservable.number (measurableSet_Iic (a := (m : ℝ)))
  have hCut : B (join hV hu hw) = join hV hu hwCut :=
    newton_hit_count_join hV hu hw measurableSet_Iic
  obtain ⟨hz, hTail⟩ := newton_hit_occupation_tail_join hV e he ho hs 15 hu hwCut
  change R (join hV hu hwCut) = join hV hu hz at hTail
  have hFix : P (R (newtonHitQ m w)) = R (newtonHitQ m w) :=
    DFunLike.congr_fun (newton_hit_capture c hV e he ho hs m) w
  obtain ⟨hy, hLift⟩ := bandLift_join hV S.starProjection hu hz
  change P (join hV hu hz) = join hV hu hy at hLift
  rw [hCut, hTail, hLift]
  apply eq_of_coherent (x := base c)
  intro a ha
  refine (join_coherent hV hu hy ha).trans ?_
  exact (congrArg (fun z : (base c).H.E => ⟪(base c).F.expVec a, u⟫_ℂ *
    ⟪(base c).F.expVec a, z⟫_ℂ) hFix).trans (join_coherent hV hu hz ha).symm

/-- One nearby distance works in operator norm for the whole family.
Only the near-band output count is bounded. -/
theorem broad_band_distance {ι : Type} (c : Constants) (g : Bump)
    {V : Set Space3} {j n : ℕ} (hV : V ⊆ nearBand c j) (hn : n ≤ ⌊(r j)^5⌋₊)
    {X : ι → Op completedHilbert} (hX : NewtonHitUniform V 15 X)
    {B : ℝ} (hB : 0 < B) (bound : ∀ i, ‖X i‖ ≤ B)
    (count : ∀ i, ((relativeEntry_countBandNumber (nearBand c j) (nearBand_measurable c j)).spectral
      completedSectors).P (Iic (n : ℝ)) * X i = X i) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ D : ℝ in atTop, ∀ i, ‖(1 - nearbyLift c (nearBand_measurable c j) g D) * X i‖ ≤ δ := by
  obtain ⟨F, hF⟩ := (hX (δ/4) (by positivity)).exists
  let R := F.high 15
  let E := fun i => newtonHitPosition (F.e i)
  let P := hitProjection c (nearBand_measurable c j) n E
  let Q := ((relativeEntry_countBandNumber (nearBand c j) (nearBand_measurable c j)).spectral
    completedSectors).P (Iic (n : ℝ))
  have hSupp (i : Fin F.d) : ∀ᵐ k ∂volume, k ∉ nearBand c j → F.e i k = 0 :=
    (F.supp i).mono fun _ hOff hk => hOff (fun hv => hk (hV hv))
  have hCapture : P * R * Q = R * Q :=
    broad_band_capture c (nearBand_measurable c j) F.e F.valid F.orth hSupp n
  have hCount (i : ι) : Q * X i = X i := count i
  have hFixed (i : ι) : P * (R * X i) = R * X i := calc
    _ = (P * R * Q) * X i := by rw [mul_assoc (P * R), hCount i, mul_assoc P]
    _ = _ := by rw [hCapture, mul_assoc, hCount i]
  have hRX (i : ι) : ‖R * X i‖ ≤ B :=
    (norm_mul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (F.selected 15).project.norm_le).trans (bound i))
  let ε := (δ/2) / B
  have hε : 0 < ε := div_pos (half_pos hδ) hB
  filter_upwards [nearbyLift_captures c g (finite_range E).isCompact F.d (r j) hε] with D hD i
  let T := nearbyLift c (nearBand_measurable c j) g D
  let A := 1 - T
  have hT : ‖T‖ ≤ 1 := T.opNorm_le_bound zero_le_one fun v => by
    simpa only [one_mul, nearTest, T] using
      (nearTest_position c g (fun _ => D) 0).contract j (Nat.zero_le _) v
  have hA : ‖A‖ ≤ 2 := calc
    _ ≤ ‖(1 : Op completedHilbert)‖ + ‖T‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add
      (show ‖(1 : Op completedHilbert)‖ ≤ 1 from ContinuousLinearMap.norm_id_le) hT
    _ = 2 := by norm_num
  have hAP : ‖A * P‖ ≤ ε :=
    (hD (nearBand_measurable c j) F.d le_rfl E (newtonHitPosition_orthonormal F.e F.valid F.orth)
      (fun k => mem_range_self k) n hn).trans (min_le_right _ _)
  have hHigh : ‖A * (R * X i)‖ ≤ δ/2 := calc
    _ = ‖(A * P) * (R * X i)‖ := by rw [mul_assoc A, hFixed i]
    _ ≤ ‖A * P‖ * ‖R * X i‖ := norm_mul_le _ _
    _ ≤ ε * B := mul_le_mul hAP (hRX i) (norm_nonneg _) hε.le
    _ = δ/2 := div_mul_cancel₀ _ hB.ne'
  have hLow : ‖A * ((1-R) * X i)‖ ≤ δ/2 := calc
    _ ≤ ‖A‖ * ‖(1-R) * X i‖ := norm_mul_le _ _
    _ ≤ 2 * (δ/4) := mul_le_mul hA (hF i) (norm_nonneg _) (by norm_num)
    _ = δ/2 := by ring
  change ‖A * X i‖ ≤ δ
  calc
    _ = ‖A * ((1-R) * X i) + A * (R * X i)‖ := by
      rw [← mul_add, ← add_mul, sub_add_cancel, one_mul]
    _ ≤ ‖A * ((1-R) * X i)‖ + ‖A * (R * X i)‖ := norm_add_le _ _
    _ ≤ δ/2 + δ/2 := add_le_add hLow hHigh
    _ = δ := add_halves _

end QG.Scalar.Dynamics.Radiation
