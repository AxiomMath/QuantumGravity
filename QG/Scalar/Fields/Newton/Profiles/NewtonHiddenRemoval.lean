import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountSpectator
import QG.Scalar.Integration.LocalTests.RegisteredBandPosition
import QG.Scalar.Integration.LocalTests.RegisteredNearbyBand
import QG.Scalar.Integration.LocalTests.RegisteredNearbySlices
import QG.Scalar.Integration.LocalTests.RegisteredVisibleEvent

/-! Removal supported in one momentum region on an exact spectator count. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Scalar.Microscopic.BandFockProduct
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (join_number)
open Scattering.RadialRegistration (base)

open private amplitude_offBand from QG.Scalar.Fields.Returns.Sharp.SharpReturnBandProjection
open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock
open private bandInclusion from QG.Scalar.Integration.LocalTests.RegisteredNearbyBand
open private split_exp vacuum_left vac_region from QG.Scalar.Integration.LocalTests.RegisteredBandLift
open private number_singleton_wave from QG.Scalar.Integration.LocalTests.RegisteredVisibleCount
open private split left right from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.BandFockProduct
open private housingSectors from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {c : Constants} {V : Set Space3}

private abbrev totalCut (n : ℕ) : Op completedHilbert :=
  (ShellObservable.number.spectral completedSectors).P {(n : ℝ)}

private abbrev outsideNumber (hV : MeasurableSet V) : ShellObservable ℝ :=
  relativeEntry_countBandNumber Vᶜ hV.compl

private abbrev outsideCut (hV : MeasurableSet V) (n : ℕ) : Op completedHilbert :=
  ((outsideNumber hV).spectral completedSectors).P {(n : ℝ)}

private theorem outsideCut_left (hV : MeasurableSet V) {v : (base c).H.E}
    (hv : InRegion (base c) Vᶜ v) (n : ℕ) :
    outsideCut hV n v = totalCut n v := by
  apply completedSectors.ext
  intro m
  filter_upwards [(outsideNumber hV).spectral_event completedSectors {(n : ℝ)}
      (measurableSet_singleton _) m v, number_singleton_wave v m n, hv m]
    with q hout htot hs
  rw [hout, htot]
  by_cases hq : ∀ i, q i ∈ Vᶜ
  · have hcount : (outsideNumber hV).value m q = (m : ℝ) := by
      simp only [outsideNumber, relativeEntry_countBandNumber, hq, ite_true]
      simp
    simp [hcount]
  · have hz : completedSectors.wave m v q = 0 := by
      funext σ
      by_contra hn
      exact hq (hs σ hn)
    simp [hz]

private theorem outsideCut_join (hV : MeasurableSet V) {v w : (base c).H.E}
    (hv : InRegion (base c) Vᶜ v) (hw : InRegion (base c) V w) (k : ℕ) :
    outsideCut hV k (join hV hv hw) =
      join hV (inRegion_project hv ShellObservable.number (measurableSet_singleton (k : ℝ))) hw := by
  rw [show outsideCut hV k (join hV hv hw) =
      join hV (inRegion_project hv (outsideNumber hV) (measurableSet_singleton (k : ℝ))) hw from
    join_project_left hV hv hw (outsideNumber hV) (measurableSet_singleton (k : ℝ)) (by
      intro a b n e q _ hright
      simp only [outsideNumber, relativeEntry_countBandNumber, Function.comp_apply]
      have hsum := Equiv.sum_comp e
        (fun j => @ite ℝ (q j ∈ Vᶜ) (Classical.propDecidable _) 1 0)
      rw [Fintype.sum_sum_type] at hsum
      have hOut (j : Fin b) : q (e (Sum.inr j)) ∉ Vᶜ := by simpa using hright j
      simp only [hOut, ite_false, Finset.sum_const_zero, add_zero] at hsum
      exact hsum.symm)]
  congr 1
  exact outsideCut_left hV hv k

private theorem inRegion_iff_outsideCut_zero (hV : MeasurableSet V) {w : (base c).H.E} :
    InRegion (base c) V w ↔ outsideCut hV 0 w = w := by
  have hcount (n : ℕ) (q : Shell n) :
      (outsideNumber hV).value n q = 0 ↔ ∀ i, q i ∈ V := by
    simp only [outsideNumber, relativeEntry_countBandNumber]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by split <;> norm_num)]
    simp
  constructor
  · intro hw
    apply completedSectors.ext
    intro n
    filter_upwards [(outsideNumber hV).spectral_event completedSectors {((0 : ℕ) : ℝ)}
        (measurableSet_singleton _) n w, hw n] with q hcut hs
    rw [hcut]
    by_cases hq : ∀ i, q i ∈ V
    · simp [hcount n q |>.mpr hq]
    · have hz : completedSectors.wave n w q = 0 := by
        funext σ
        by_contra hn
        exact hq (hs σ hn)
      simp [hz]
  · intro hw n
    have hcut := (outsideNumber hV).spectral_event completedSectors {((0 : ℕ) : ℝ)}
      (measurableSet_singleton _) n w
    rw [show ((outsideNumber hV).spectral completedSectors).P {((0 : ℕ) : ℝ)} w = w from hw] at hcut
    filter_upwards [hcut] with q hcut σ hn
    apply (hcount n q).mp
    by_contra hq
    have hnot : (outsideNumber hV).value n q ∉ ({((0 : ℕ) : ℝ)} : Set ℝ) := by
      simpa only [mem_singleton_iff, Nat.cast_zero] using hq
    exact hn (congrFun (hcut.trans (ite_eq_right hnot)) σ)

private theorem outsideCut_totalCut (hV : MeasurableSet V) (n k : ℕ) (u : completedHilbert.E) :
    outsideCut hV k (totalCut n u) = totalCut n (outsideCut hV k u) := by
  let N := outsideNumber hV
  apply completedSectors.ext
  intro m
  filter_upwards [N.spectral_event completedSectors {(k : ℝ)}
      (measurableSet_singleton _) m (totalCut n u),
    N.spectral_event completedSectors {(k : ℝ)} (measurableSet_singleton _) m u,
    number_singleton_wave u m n, number_singleton_wave (outsideCut hV k u) m n]
    with q hLeft hOutside hTotal hRight
  rw [hLeft, hRight, hTotal, hOutside]
  by_cases h : m = n <;> simp [h]

private theorem totalCut_mul (n k : ℕ) :
    totalCut n * totalCut k = if n = k then totalCut k else 0 := by
  let N := ShellObservable.number.spectral completedSectors
  change N.P {(n : ℝ)} * N.P {(k : ℝ)} = _
  rw [← N.inter _ _ (measurableSet_singleton _) (measurableSet_singleton _)]
  by_cases h : n = k
  · subst n
    rw [inter_self, ite_eq_left rfl]
  · rw [ite_eq_right h, show ({(n : ℝ)} : Set ℝ) ∩ {(k : ℝ)} = ∅ from
      disjoint_iff_inter_eq_empty.mp (disjoint_singleton.mpr (by exact_mod_cast h))]
    ext u
    exact (lawZero N MeasurableSet.empty u).mp measure_empty

private theorem totalCut_join_fixed (hV : MeasurableSet V) {v w : (base c).H.E}
    (hv : InRegion (base c) Vᶜ v) (hw : InRegion (base c) V w)
    (k : ℕ) (hk : totalCut k v = v) :
    (∀ m, totalCut (m + k) (join hV hv hw) =
      join hV hv (inRegion_project hw ShellObservable.number (measurableSet_singleton (m : ℝ)))) ∧
    (∀ m < k, totalCut m (join hV hv hw) = 0) := by
  have hZero (j : ℕ) (hj : j ≠ k) : totalCut j v = 0 := by
    calc
      totalCut j v = (totalCut j * totalCut k) v := by
        change _ = totalCut j (totalCut k v)
        rw [hk]
      _ = 0 := by rw [totalCut_mul, ite_eq_right hj]; rfl
  let part (z : ℕ × ℕ) := join hV
    (inRegion_project hv ShellObservable.number (measurableSet_singleton (z.2 : ℝ)))
    (inRegion_project hw ShellObservable.number (measurableSet_singleton (z.1 : ℝ)))
  have hPartZero (z : ℕ × ℕ) (hz : z.2 ≠ k) : part z = 0 := by
    apply norm_eq_zero.mp
    calc
      ‖part z‖ = ‖totalCut z.2 v‖ * ‖totalCut z.1 w‖ :=
        join_norm hV (inRegion_project hv ShellObservable.number (measurableSet_singleton _))
          (inRegion_project hw ShellObservable.number (measurableSet_singleton _))
      _ = 0 := by rw [hZero _ hz, norm_zero, zero_mul]
  constructor
  · intro m
    rw [show totalCut (m + k) (join hV hv hw) =
        ∑ z ∈ Finset.HasAntidiagonal.antidiagonal (m+k), part z from join_number hV hv hw (m+k)]
    rw [Finset.sum_eq_single (m,k)]
    · dsimp only [part]
      congr 1
    · intro z hz hne
      apply hPartZero
      intro he
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hz
      exact hne (Prod.ext (by omega) he)
    · intro hn
      exact (hn (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)).elim
  · intro m hm
    rw [show totalCut m (join hV hv hw) =
        ∑ z ∈ Finset.HasAntidiagonal.antidiagonal m, part z from join_number hV hv hw m]
    apply Finset.sum_eq_zero
    intro z hz
    apply hPartZero
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hz
    omega

private theorem join_smul_right (hV : MeasurableSet V) {v w : (base c).H.E}
    (hv : InRegion (base c) Vᶜ v) (hw : InRegion (base c) V w)
    (a : ℂ) (hz : InRegion (base c) V (a • w)) :
    join hV hv hz = a • join hV hv hw := by
  apply eq_of_coherent
  intro g hg
  rw [join_coherent hV hv hz hg, inner_smul_right, inner_smul_right,
    join_coherent hV hv hw hg, mul_left_comm]

/-- An exact spectator count shifts the removal index by that count.
Removal below the spectator count vanishes. -/
theorem newton_hidden_removal (hV : MeasurableSet V) {f : Amp} (hf : Amplitude f)
    (hs : ∀ᵐ p ∂volume, p ∉ V → f p = 0)
    {v w : (base c).H.E} (hv : InRegion (base c) Vᶜ v) (hw : InRegion (base c) V w)
    {k : ℕ} (hk : (base c).F.number.P {(k : ℝ)} v = v) :
    let A (m : ℕ) := relativeEntry_countAnnihilation completedSectors m
      (relativeEntry_countProbe_memLp hf 0)
    (∀ m, ∃ hz : InRegion (base c) V (A m w),
      A (m+k) (join hV hv hw) = join hV hv hz) ∧
    (∀ m < k, A m (join hV hv hw) = 0) := by
  intro A
  have hComm (m j : ℕ) (u : completedHilbert.E) :
      A m (outsideCut hV j u) = outsideCut hV j (A m u) :=
    DFunLike.congr_fun (relativeEntry_countAnnihilation_spectator_event completedSectors hV.compl m
      (relativeEntry_countProbe_memLp hf 0)
      (relativeEntry_countProbe_band_support hs 0) (measurableSet_singleton (j : ℝ))) u
  have hPreserve (m : ℕ) {u : (base c).H.E} (hu : InRegion (base c) V u) :
      InRegion (base c) V (A m u) := by
    apply (inRegion_iff_outsideCut_zero hV).mpr
    rw [← hComm m 0 u, (inRegion_iff_outsideCut_zero hV).mp hu]
  let J := bandInclusion c V
  let K (m : ℕ) : Op (bandSpace c V) := J.adjoint.comp ((A m).comp J)
  let S := sharpOffBand (housingSectors (base c)) Vᶜ
  let : CompleteSpace S := (bandSpace c V).complete
  have hRead (m : ℕ) {u : (base c).H.E} (hu : InRegion (base c) V u) :
      bandLift c hV (K m) u = A m u := by
    let z := K m (right hV hu)
    have hz : InRegion (base c) V (J z) :=
      InRegion.mono (base c) (inRegion_of_offBand (c := c) hV.compl z.property) (by simp)
    have hj : bandLift c hV (K m) (join hV (vac_region c Vᶜ) hu) =
        join hV (vac_region c Vᶜ) hz :=
      (split (x := base c) hV).second (K m) (left hV (vac_region c Vᶜ)) (right hV hu)
    rw [vacuum_left hV hu, vacuum_left hV hz] at hj
    rw [hj]
    change S.subtypeL (S.subtypeL.adjoint (A m u)) = A m u
    rw [S.adjoint_subtypeL]
    exact S.starProjection_eq_self_iff.mpr (right hV (hPreserve m hu)).property
  have hPair {g : Amp} : pairAmp f g = pairAmp f (V.indicator g) := by
    apply integral_congr_ae
    filter_upwards [hs] with p hp
    by_cases h : p ∈ V
    · rw [indicator_of_mem h]
    · simp [hp h]
  have hExact (n : ℕ) {g : Amp} (hg : Amplitude g) :
      A n (completedSectors.expVec g) =
        pairAmp f g • totalCut n (completedSectors.expVec g) :=
    relativeEntry_wickAnnihilation_coherent completedSectors n hf hg
  have hProjectedAction (n : ℕ) {g : Amp} (hg : Amplitude g) :
      A n (outsideCut hV k (completedSectors.expVec g)) =
        pairAmp f g • totalCut n (outsideCut hV k (completedSectors.expVec g)) := by
    rw [hComm, hExact n hg, map_smul, outsideCut_totalCut]
  have hFixed : outsideCut hV k (join hV hv hw) = join hV hv hw := by
    rw [outsideCut_join hV hv hw]
    congr 1
  have hProjected {g : Amp} (hg : Amplitude g) :
      ∃ (hl : InRegion (base c) Vᶜ (totalCut k (completedSectors.expVec (Vᶜ.indicator g))))
        (hr : InRegion (base c) V (completedSectors.expVec (V.indicator g))),
        outsideCut hV k (completedSectors.expVec g) = join hV hl hr := by
    obtain ⟨hl, hr, hSplit⟩ := split_exp c hV hg
    exact ⟨inRegion_project hl ShellObservable.number (measurableSet_singleton _), hr,
      (congrArg (outsideCut hV k) hSplit).trans (outsideCut_join hV hl hr k)⟩
  have hProjectedCount {g : Amp} :
      totalCut k (totalCut k (completedSectors.expVec (Vᶜ.indicator g))) =
        totalCut k (completedSectors.expVec (Vᶜ.indicator g)) := by
    change (totalCut k * totalCut k) _ = _
    rw [totalCut_mul, ite_eq_left rfl]
  constructor
  · intro m
    have hOperator : (A (m+k)).comp (outsideCut hV k) =
        (bandLift c hV (K m)).comp (outsideCut hV k) := by
      apply onTotal completedSectors.total
      rintro ⟨g, hg⟩
      change A (m+k) (outsideCut hV k (completedSectors.expVec g)) =
        bandLift c hV (K m) (outsideCut hV k (completedSectors.expVec g))
      obtain ⟨hl, hr, hProj⟩ := hProjected hg
      have hgV : Amplitude (V.indicator g) := by
        simpa only [compl_compl] using amplitude_offBand hV.compl hg
      obtain ⟨hz, hJoin⟩ := bandLift_join hV (K m) hl hr
      have hValue := hRead m hr
      rw [hProj, hJoin]
      have hAct := hProjectedAction (m+k) hg
      rw [hProj] at hAct
      refine hAct.trans ?_
      let hSlice := inRegion_project hr ShellObservable.number (measurableSet_singleton (m : ℝ))
      have hShift : totalCut (m+k) (join hV hl hr) = join hV hl hSlice :=
        (totalCut_join_fixed hV hl hr k hProjectedCount).1 m
      rw [hShift]
      have hRight := hExact m hgV
      have hPair' := hPair (g := g)
      have hz' : InRegion (base c) V
          (pairAmp f g • totalCut m (completedSectors.expVec (V.indicator g))) := by
        rw [hPair', ← hRight]
        exact hPreserve m hr
      refine (join_smul_right hV hl hSlice (pairAmp f g) hz').symm.trans ?_
      congr 1
      calc
        _ = A m (completedSectors.expVec (V.indicator g)) := by
          rw [hPair']
          exact hRight.symm
        _ = bandLift c hV (K m) (completedSectors.expVec (V.indicator g)) := hValue.symm
    obtain ⟨hz, hJoin⟩ := bandLift_join hV (K m) hv hw
    have hApply := DFunLike.congr_fun hOperator (join hV hv hw)
    change A (m+k) (outsideCut hV k (join hV hv hw)) =
      bandLift c hV (K m) (outsideCut hV k (join hV hv hw)) at hApply
    rw [hFixed, hJoin] at hApply
    rw [← hRead m hw]
    exact ⟨hz, hApply⟩
  · intro m hm
    have hOperator : (A m).comp (outsideCut hV k) = 0 := by
      apply onTotal completedSectors.total
      rintro ⟨g, hg⟩
      change A m (outsideCut hV k (completedSectors.expVec g)) = 0
      obtain ⟨hl, hr, hProj⟩ := hProjected hg
      rw [hProjectedAction m hg, hProj,
        (totalCut_join_fixed hV hl hr k hProjectedCount).2 m hm, smul_zero]
    have hApply := DFunLike.congr_fun hOperator (join hV hv hw)
    change A m (outsideCut hV k (join hV hv hw)) = 0 at hApply
    rwa [hFixed] at hApply

end QG.Scalar.Fields
