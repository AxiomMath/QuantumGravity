import QG.Scalar.BlackHoles.Records.Release.ReleasedTrainSimpleColumns
import QG.Scalar.BlackHoles.Records.Release.ReleasedTrainMeasurableWeyl

/-! Measurable simple comparisons before the actual right Weyl, with the
original release measure and unchanged capped read. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ENNReal Topology
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven QG.ScalarModel.RecordTape QG.ScalarModel.Null
open QG.Boson QG.Oscillator QG.Witness QG.Recognition QG.Canonical.OldPrompt
open QG.Canonical.BH.Driven QG.Canonical.ReleasedColumn QG.Canonical.TrainTransfer
open QG.Scalar.Barriers

namespace QG.Scalar.Records

open RetainedTrain
open private release_norm_sq_sub_toLp from QG.Scalar.BlackHoles.Records.Release.ReleasedTrainSimpleColumns
open private trainPrefixPullback_norm_le from QG.Scalar.BlackHoles.Records.Release.ReleasedPhaseChart

variable {A H K : Hilbert}

/-- On a measurable release law, pull the actual section back by the inverse
physical Weyl, approximate it by simple travelling Schwartz comparisons,
then apply the same physical Weyl on every fibre. No joint choice of a
white chart for the varying displacements is needed for the L² limit. -/
theorem releasedTrain_measurable_weyl_comparison {Z : Type} [MeasurableSpace Z]
    (μ : Measure Z) (P : Split A H K) (S : Sectors H) (a : Z → Amp)
    (ha : ∀ z, Amplitude (a z))
    (hAmp : AEStronglyMeasurable (fun z => ampLp (a z)) μ)
    (actual : Z → K.E) (hActual : MemLp actual 2 μ) :
    let bare := fun z => (releasedRightWeyl P S (a z)).symm (actual z)
    ∃ (g : ℕ → SimpleFunc Z K.E), ∃ (_hg : ∀ n, MemLp (g n) 2 μ),
      (∀ n z, g n z ∈ releaseSchwartzColumns P S) ∧
      (Tendsto (fun n => ∫⁻ z, ENNReal.ofReal (‖g n z - bare z‖ ^ 2) ∂μ) atTop (𝓝 0)) ∧
      let model := fun n z => releasedRightWeyl P S (a z) (g n z)
      ∃ hm : ∀ n, MemLp (model n) 2 μ,
        Tendsto (fun n => (hm n).toLp (model n)) atTop (𝓝 (hActual.toLp actual)) := by
  intro bare
  have hNegAmp : AEStronglyMeasurable (fun z => ampLp (-a z)) μ := by
    have hEq : (fun z => ampLp (-a z)) = -(fun z => ampLp (a z)) :=
      funext fun z => ampLp_neg (ha z)
    rw [hEq]
    exact hAmp.neg
  have hBare : MemLp bare 2 μ := by
    simpa only [bare, releasedRightWeyl_neg P S _ (ha _)] using
      (releasedRightWeyl_memLp P S (fun z => -a z) (fun z => amplitude_neg (ha z)) hNegAmp hActual)
  obtain ⟨g, hg, hChart, hStrong, hIntegral⟩ :=
    releasedTrain_exists_measurable_bare_comparison μ P S bare hBare
  refine ⟨g, hg, hChart, hIntegral, ?_⟩
  intro model
  let hm : ∀ n, MemLp (model n) 2 μ := fun n =>
    releasedRightWeyl_memLp P S a ha hAmp (hg n)
  refine ⟨hm, ?_⟩
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' model hm actual hActual).mpr
  have hNorm (n : ℕ) : eLpNorm (model n - actual) 2 μ = eLpNorm (⇑(g n) - bare) 2 μ := by
    apply eLpNorm_congr_norm_ae ((hm n).sub hActual).aestronglyMeasurable
      ((hg n).sub hBare).aestronglyMeasurable
    refine ae_of_all _ fun z => ?_
    let W := releasedRightWeyl P S (a z)
    change ‖W (g n z) - actual z‖ = ‖g n z - W.symm (actual z)‖
    nth_rewrite 1 [← W.apply_symm_apply (actual z)]
    rw [← map_sub, W.norm_map]
  simp_rw [hNorm]
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n z => g n z) hg bare hBare).mp hStrong

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : QG.Canonical.BH.System field f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M₀ : Body.Assignment f p} {A₀ : QG.Canonical.BH.Occupation B}
variable {R : ℝ} {h : R ≥ A₀.first} {ε C δ : ℝ} {Q : Plan M₀ A₀ i h d ε C δ}
variable {r : Q.Settings}

private abbrev MeasuredModes := ↥(joinOnlyPart Q)
private abbrev nativeReleaseMeasure (I : QG.Canonical.BH.Inputs B) :
    Measure ReleaseIndex := (I.released.placement R).labelMeasure.prod volume

set_option maxHeartbeats 1500000 in
/-- The original capped read after any common train prefix costs at most
the capped amplification times the squared input L² error. -/
theorem releasedCappedRemoval_trainPrefix_difference_le
    (V : Run Q r) (U : Unitary (Register (MeasuredModes (Q := Q))) (Register (MeasuredModes (Q := Q))))
    (S₀ : Op (Register (MeasuredModes (Q := Q)))) (I : QG.Canonical.BH.Inputs B)
    (Γ : Shear c) (S : Sectors x.H) (β : WhiteBasis)
    (reset : Reset x Q.oldTrain.wave) (L : Iso x.H reset.carrier) (N : ℕ)
    (actual : ReleaseIndex → x.H.E) (hActual : MemLp actual 2 (nativeReleaseMeasure (R := R) I))
    (model : ReleaseIndex → x.H.E) (hModel : MemLp model 2 (nativeReleaseMeasure (R := R) I)) :
    let T := trainPrefixPullback Γ S β reset L N
    let read := fun (v : ReleaseIndex → x.H.E) (hv : MemLp v 2 (nativeReleaseMeasure (R := R) I)) =>
      releasedCappedRemoval V U I (I.released.fourier R true
        ((T.comp_memLp' hv).toLp (T ∘ v)))
    ∑ k, ‖S₀ (read model hModel k - read actual hActual k)‖ ^ 2 ≤
      (‖S₀‖ ^ 2 * V.oldReceipt.cap) * ‖hModel.toLp model - hActual.toLp actual‖ ^ 2 := by
  intro T read
  let hM := T.comp_memLp' hModel
  let hA := T.comp_memLp' hActual
  let m₀ := hM.toLp (T ∘ model)
  let a₀ := hA.toLp (T ∘ actual)
  let P := I.released.fourier R true
  have hNorm : ‖m₀ - a₀‖ ^ 2 ≤ ‖hModel.toLp model - hActual.toLp actual‖ ^ 2 := by
    apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
    change ENNReal.ofReal (‖hM.toLp (T ∘ model) - hA.toLp (T ∘ actual)‖ ^ 2) ≤ _
    rw [release_norm_sq_sub_toLp, release_norm_sq_sub_toLp]
    apply lintegral_mono
    intro z
    apply ENNReal.ofReal_le_ofReal
    simp only [Function.comp_apply]
    rw [← map_sub]
    exact pow_le_pow_left₀ (norm_nonneg _) (trainPrefixPullback_norm_le Γ S β reset L N _) 2
  refine (releasedCappedRemoval_difference_le V U S₀ I (P m₀) (P a₀)).trans ?_
  rw [← map_sub, P.norm_map]
  exact mul_le_mul_of_nonneg_left hNorm (by positivity)

/-- Agreement in momentum Lebesgue measure gives the exact right Weyl on
the working redated row. The identity holds on the full release carrier. -/
theorem releasedRightWeyl_eq_redated (I : QG.Canonical.BH.Inputs B) (hR : 0 < R)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (z : ReleaseIndex)
    (hl : QG.Canonical.BH.valid B.clock.s (joinRedatedFine z.1 R z.2.1 z.2.2).1)
    (hu : z ∈ releaseWorkingAges)
    (hband : (I.released.row R hR (joinRedatedFine z.1 R z.2.1 z.2.2).1 hl z.1.2.2).flight.travelBand ⊆
      {k | outerBand R (k / M (joinRedatedFine z.1 R z.2.1 z.2.2).1)})
    (a : Amp) (ha : Amplitude a)
    (he : a =ᵐ[volume] travelling I R hR (joinRedatedFine z.1 R z.2.1 z.2.2) hl) (w : x.H.E) :
    releasedRightWeyl (I.released.placement R).residual S a w =
      (I.released.placement R).residual.right.pull
        (unitaryOp (x.F.D (travelling I R hR (joinRedatedFine z.1 R z.2.1 z.2.2) hl))) w := by
  let q' := joinRedatedFine z.1 R z.2.1 z.2.2
  have hWorking : workingAge q'.1 z.2.1 := (mem_releaseWorkingAges_iff (loadTime R) z).mp hu
  have hAge : joinAge R q'.1 = z.2.1 := by simp [q', joinRedatedFine, joinAge, BH.shift, atAge]
  have hTrav := releasedTravelling_valid I hR q' hl (hAge.symm ▸ hWorking) hband
  rw [releasedRightWeyl_apply, hF, S.displacement_congr ha hTrav he]
  rfl

set_option maxHeartbeats 1700000 in
/-- On the canonical admitted label, the inverse right Weyl recovers the
actual redated bare column, keeping the residual and the incident vacuum.
A measurable amplitude representative may be used if it agrees in the
original momentum Lebesgue measure. -/
theorem arrivalReleasedSection_bare_of_rightWeyl
    (I : QG.Canonical.BH.Inputs B) (hR : 0 < R) (v : x.H.E)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (q : Front.Fine) (u : ℝ) (X : Space3)
    (hl : QG.Canonical.BH.valid B.clock.s (joinRedatedFine q R u X).1)
    (hu : (q,u,X) ∈ releaseWorkingAges)
    (ht : 3 * Δ B.clock.s q.1.1 < clockSpeed B.clock.s q.1.1 * u)
    (hs : selected (atAge q (loadTime R) u X)) (hp : q.2.1 = true)
    (hband : (I.released.row R hR (joinRedatedFine q R u X).1 hl q.2.2).flight.travelBand ⊆
      {k | outerBand R (k / M (joinRedatedFine q R u X).1)})
    (a : Amp) (ha : Amplitude a)
    (he : a =ᵐ[volume] travelling I R hR (joinRedatedFine q R u X) hl) :
    let q' := joinRedatedFine q R u X
    let l := atAge q (loadTime R) u X
    let P := I.released.placement R
    let entered := Canonical.BH.analysed B.clock B.Y.Z l.1 (total l) l.2.2.1
      (I.released.line R (loadTime R) v l.1) u
    let residual := I.released.spatial.read l.1 (total l) l.2.2.1 (I.read.vac entered) (q,X)
    ∃ free : Unitary x.H x.H, (∀ w, freePhase x R u X w (free w)) ∧
      (releasedRightWeyl P.residual S a).symm
          (arrivalReleasedSection I R hR (loadTime R) v (q,u,X)) =
        P.residual.right.pull (unitaryOp free)
          ((P.travel q.1.1).regroup (P.residual.pair residual
            (joinPromptSpectators I hR q' hl (I.released.incident.raw X x.o)))) := by
  intro q' l P entered residual
  have hWorking : workingAge q'.1 u :=
    (mem_releaseWorkingAges_iff (loadTime R) (q,u,X)).mp hu
  obtain ⟨free, hfree, hPair⟩ := joinPrompt_released_redated_pair I hR q u X hl hWorking hband
  have hGate : QG.Canonical.BH.valid B.clock.s l ∧
      3 * Δ B.clock.s l.1 < clockSpeed B.clock.s l.1 * u ∧ selected l ∧ q.2.1 = true :=
    ⟨hl, ht, hs, hp⟩
  refine ⟨free, hfree, ?_⟩
  apply (releasedRightWeyl P.residual S a).injective
  rw [LinearIsometryEquiv.apply_symm_apply, releasedRightWeyl_eq_redated I hR S hF (q,u,X) hl hu hband a ha he]
  unfold arrivalReleasedSection incidentTransferInput
  dsimp only
  rw [ite_eq_left hGate]
  exact (hPair residual x.o).1

/-- The bare L² error, dressed L² limit and capped read bound for the
positive arrival on the original label, age and centre law. -/
def ReleasedArrivalSchwartzComparison
    (V : Run Q r) (U : Unitary (Register (MeasuredModes (Q := Q))) (Register (MeasuredModes (Q := Q))))
    (S₀ : Op (Register (MeasuredModes (Q := Q)))) (I : QG.Canonical.BH.Inputs B)
    (hR : 0 < R) (v : x.H.E)
    (Γ : Shear c) (S : Sectors x.H) (β : WhiteBasis)
    (reset : Reset x Q.oldTrain.wave) (L : Iso x.H reset.carrier)
    (a : ReleaseIndex → Amp) : Prop :=
    let μ := nativeReleaseMeasure (R := R) I
    let P := (I.released.placement R).residual
    let actual := arrivalReleasedSection I R hR (loadTime R) v
    let bare := fun z => (releasedRightWeyl P S (a z)).symm (actual z)
    ∃ hActual : MemLp actual 2 μ,
      ∃ (g : ℕ → SimpleFunc ReleaseIndex x.H.E) (_hg : ∀ n, MemLp (g n) 2 μ),
        (∀ n z, g n z ∈ releaseSchwartzColumns P S) ∧
        (Tendsto (fun n => ∫⁻ z, ENNReal.ofReal (‖g n z - bare z‖ ^ 2) ∂μ) atTop (𝓝 0)) ∧
        let model := fun n z => releasedRightWeyl P S (a z) (g n z)
        ∃ hm : ∀ n, MemLp (model n) 2 μ,
          Tendsto (fun n => (hm n).toLp (model n)) atTop (𝓝 (hActual.toLp actual)) ∧
          ∀ N : ℕ → ℕ,
            let error := fun n =>
              let T := trainPrefixPullback Γ S β reset L (N n)
              let read := fun (w : ReleaseIndex → x.H.E) (hw : MemLp w 2 μ) =>
                releasedCappedRemoval V U I (I.released.fourier R true
                  ((T.comp_memLp' hw).toLp (T ∘ w)))
              ∑ k, ‖S₀ (read (model n) (hm n) k - read actual hActual k)‖ ^ 2
            (∀ n, error n ≤ (‖S₀‖ ^ 2 * V.oldReceipt.cap) *
              ‖(hm n).toLp (model n) - hActual.toLp actual‖ ^ 2) ∧
            Tendsto error atTop (𝓝 0)

set_option maxHeartbeats 1500000 in
/-- Simple travelling Schwartz comparisons for the positive arrival
transfer on its original label, age and centre law. The same right Weyl
used to define the bare section dresses every approximating section. The
dressed L² limit controls the original capped read at every common finite
train cutoff. -/
theorem releasedCappedRemoval_trainPrefix_measurable_arrival
    (V : Run Q r) (U : Unitary (Register (MeasuredModes (Q := Q))) (Register (MeasuredModes (Q := Q))))
    (S₀ : Op (Register (MeasuredModes (Q := Q)))) (I : QG.Canonical.BH.Inputs B)
    (hR : 0 < R) (v : x.H.E) (m : ℕ) (hTransfer : I.released.transfers R hR (loadTime R) v m)
    (Γ : Shear c) (S : Sectors x.H) (β : WhiteBasis)
    (reset : Reset x Q.oldTrain.wave) (L : Iso x.H reset.carrier)
    (a : ReleaseIndex → Amp) (ha : ∀ z, Amplitude (a z))
    (hAmp : AEStronglyMeasurable (fun z => ampLp (a z)) (nativeReleaseMeasure (R := R) I)) :
    ReleasedArrivalSchwartzComparison V U S₀ I hR v Γ S β reset L a := by
  unfold ReleasedArrivalSchwartzComparison
  intro μ P actual bare
  let hActual : MemLp actual 2 μ := Classical.choose
    (transfer_target_eq_releasedSection I R hR (loadTime R) v m hTransfer)
  have hCompare := releasedTrain_measurable_weyl_comparison μ P S a ha hAmp actual hActual
  rcases hCompare with ⟨g, hg, hChart, hError, hm, hLimit⟩
  refine ⟨hActual, g, hg, hChart, hError, ?_⟩
  intro model
  refine ⟨hm, hLimit, ?_⟩
  intro N error
  have hBound n : error n ≤ (‖S₀‖ ^ 2 * V.oldReceipt.cap) *
      ‖(hm n).toLp (model n) - hActual.toLp actual‖ ^ 2 :=
    releasedCappedRemoval_trainPrefix_difference_le V U S₀ I Γ S β reset L (N n)
      actual hActual (model n) (hm n)
  have hDiff : Tendsto (fun n => (hm n).toLp (model n) - hActual.toLp actual) atTop (𝓝 0) := by
    simpa only [sub_self] using hLimit.sub (tendsto_const_nhds (x := hActual.toLp actual))
  have hPrice : Tendsto (fun n => (‖S₀‖ ^ 2 * V.oldReceipt.cap) *
      ‖(hm n).toLp (model n) - hActual.toLp actual‖ ^ 2) atTop (𝓝 0) := by
    simpa using (hDiff.norm.pow 2).const_mul (‖S₀‖ ^ 2 * (V.oldReceipt.cap : ℝ))
  exact ⟨hBound, squeeze_zero (fun n => Finset.sum_nonneg fun _ _ => sq_nonneg _) hBound hPrice⟩

/-- A measurable representative of the travelling amplitude preserves the
exact redated Weyl wherever the working-row factorization applies. The
comparison and capped-read convergence are on the full release law. -/
theorem releasedCappedRemoval_trainPrefix_measurable_native_arrival
    (V : Run Q r) (U : Unitary (Register (MeasuredModes (Q := Q))) (Register (MeasuredModes (Q := Q))))
    (S₀ : Op (Register (MeasuredModes (Q := Q)))) (I : QG.Canonical.BH.Inputs B)
    (hR : 0 < R) (v : x.H.E) (m : ℕ) (hTransfer : I.released.transfers R hR (loadTime R) v m)
    (Γ : Shear c) (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (β : WhiteBasis)
    (reset : Reset x Q.oldTrain.wave) (L : Iso x.H reset.carrier)
    (a : ReleaseIndex → Amp) (ha : ∀ z, Amplitude (a z))
    (hAmp : AEStronglyMeasurable (fun z => ampLp (a z)) (nativeReleaseMeasure (R := R) I))
    (hRep : ∀ᵐ z ∂nativeReleaseMeasure (R := R) I,
      let q' := joinRedatedFine z.1 R z.2.1 z.2.2
      ∀ hl : QG.Canonical.BH.valid B.clock.s q'.1, z ∈ releaseWorkingAges →
        (I.released.row R hR q'.1 hl z.1.2.2).flight.travelBand ⊆ {k | outerBand R (k / M q'.1)} →
        a z =ᵐ[volume] travelling I R hR q' hl) :
    ReleasedArrivalSchwartzComparison V U S₀ I hR v Γ S β reset L a ∧
      ∀ᵐ z ∂nativeReleaseMeasure (R := R) I,
        let q' := joinRedatedFine z.1 R z.2.1 z.2.2
        ∀ hl : QG.Canonical.BH.valid B.clock.s q'.1, z ∈ releaseWorkingAges →
          (I.released.row R hR q'.1 hl z.1.2.2).flight.travelBand ⊆ {k | outerBand R (k / M q'.1)} →
          ∀ w, releasedRightWeyl (I.released.placement R).residual S (a z) w =
            (I.released.placement R).residual.right.pull
              (unitaryOp (x.F.D (travelling I R hR q' hl))) w := by
  refine ⟨releasedCappedRemoval_trainPrefix_measurable_arrival V U S₀ I hR v m hTransfer
    Γ S β reset L a ha hAmp, ?_⟩
  filter_upwards [hRep] with z hz
  intro q' hl hu hband w
  exact releasedRightWeyl_eq_redated I hR S hF z hl hu hband (a z) (ha z) (hz hl hu hband) w

end QG.Scalar.Records
