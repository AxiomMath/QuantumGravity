import QG.Scalar.BlackHoles.Records.Release.PromptFreeCovariance
import QG.Scalar.BlackHoles.Barriers.Apertures.AperturePortNormDomain

/-! Exact prompt extraction on the five-arm conditional release, with both
source branches and the original retained factors. -/

noncomputable section
open MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.Null QG.Boson Recognition
open Canonical.ReleasedColumn Canonical.OldPrompt

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System field f J F}

variable (I : Canonical.BH.Inputs B) {R : ℝ} (hR : 0 < R)
  (q : ScalarModel.BH.Front.Fine) (hl : Canonical.BH.valid B.clock.s q.1)

private def promptArms (a : Fin 5) : Amp :=
  let g := (Real.sqrt (M q.1 * total q.1 * prompt q.1)) • Canonical.BH.Front.pulse I.profile q.1 q.2.2
  armMode (c := c) B.H monopole q.1
    ((I.released.row R hR q.1 hl q.2.2).flight.promptAt (joinAge R q.1) g) a

/-- The original conditional row with only its leading transmitted Weyl
removed. The other four arms remain in their literal order, the analysed input
keeps its unused multiplicity, and the scalar phase stays on the vector. -/
def joinPromptSpectators (v : x.H.E) : x.H.E :=
  let row := I.released.row R hR q.1 hl q.2.2
  let u := joinAge R q.1
  row.phase u • (List.ofFn fun a : Fin 4 => (row.flight.arms a.succ).pull
    (unitaryOp (x.F.D (promptArms I hR q hl a.succ)))).prod
      (row.flight.fly u (row.band.enter ((I.conversion (centre q.1)).analyse v)))

private theorem premodulated_separate (v : x.H.E) :
    (I.released.row R hR q.1 hl q.2.2).conditional (joinAge R q.1) v =
      ((I.released.row R hR q.1 hl q.2.2).flight.arms 0).pull
        (unitaryOp (x.F.D (promptArms I hR q hl 0))) (joinPromptSpectators I hR q hl v) := by
  simp only [Row.conditional, Flight.applyPrompt, Flight.applyConverted, List.ofFn_succ,
    List.prod_cons, mul_apply_eq_comp, joinPromptSpectators, map_smul, promptArms]

private theorem joinPromptArm_domain (hu : workingAge q.1 (joinAge R q.1))
    (hband : (I.released.row R hR q.1 hl q.2.2).flight.travelBand ⊆
      {k | outerBand R (k / M q.1)}) :
    Amplitude (promptArms I hR q hl 0) ∧
      (∀ᵐ k ∂volume, k ∉ travelChart c q.1.1 → promptArms I hR q hl 0 k = 0) ∧
      (∀ᵐ k ∂volume, ¬ outerBand R (frequency c k) → promptArms I hR q hl 0 k = 0) := by
  let G := (I.released.row R hR q.1 hl q.2.2).flight
  let u := joinAge R q.1
  let p := (Real.sqrt (M q.1 * total q.1 * prompt q.1)) • Canonical.BH.Front.pulse I.profile q.1 q.2.2
  let waves := promptWaves (I.released.optical q.1 hl) G.travelBand u p
  have heq : promptArms I hR q hl 0 = armMode (c := c) B.H monopole q.1 waves 0 :=
    congrArg (fun w => armMode (c := c) B.H monopole q.1 w 0) (G.promptOn u hu p)
  have hm : 0 < M q.1 := by
    have hr : 0 < r q.1.1 := by unfold r; positivity
    have ht : 0 < total q.1 := (mul_pos (by norm_num : (0 : ℝ) < 0.45) hr).trans_le hl.2.1.1
    have hp : prompt q.1 ≤ (1 / 16 : ℝ) := min_le_right _ _
    exact mul_pos ht (by linarith)
  have hL : 0 < length c (M q.1) :=
    mul_pos hm (Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum))
  have hw : ∀ a, MemLp (waves a) 2 volume := fun a =>
    promptWaves_memLp _ G.bandMeasurable.2 (G.opticalDomain u hu)
      ((I.released.promptSquare q.1 hl q.2.2).const_smul _) a
  have hnorm (k : Space3) : ‖length c (M q.1) • k‖ / M q.1 = frequency c k := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hL, length, mul_assoc, mul_div_cancel_left₀ _ hm.ne']
    rfl
  have hwave (k : Space3) (hk : ‖length c (M q.1) • k‖ ∉ G.travelBand) :
      armMode (c := c) B.H monopole q.1 waves 0 k = 0 := by
    funext a
    simp [armMode, radialMode, dilate, mode, waves, promptWaves, frequencyCut,
      Set.indicator_of_notMem hk]
  rw [heq]
  refine ⟨QG.Scalar.Barriers.aperture_armMode_valid B.H monopole hm hw 0, ?_, ?_⟩
  · refine ae_of_all _ fun k hk => hwave k fun hx => hk ?_
    rw [G.chart] at hx
    change r q.1.1 * (‖length c (M q.1) • k‖ / M q.1) ∈ plateau (r q.1.1) 16 at hx
    rw [hnorm] at hx
    exact hx
  · refine ae_of_all _ fun k hk => hwave k fun hx => hk ?_
    have hx' := hband hx
    change outerBand R (‖length c (M q.1) • k‖ / M q.1) at hx'
    rwa [hnorm] at hx'

private theorem onRight_intertwine (S : Split x.H x.H x.H) (U D₁ D₂ : Op x.H)
    (he : ∀ v, U (D₁ v) = D₂ (U v)) (v : x.H.E) :
    S.right.pull U (S.right.pull D₁ v) = S.right.pull D₂ (S.right.pull U v) := by
  have ht : Total (fun z : x.H.E × x.H.E => S.pair z.1 z.2) := by
    apply (totalSpan _).mpr
    apply S.full.mono
    apply Submodule.span_mono
    rintro _ ⟨a, b, rfl⟩
    exact ⟨(a, b), rfl⟩
  have hh : (S.right.pull U).comp (S.right.pull D₁) =
      (S.right.pull D₂).comp (S.right.pull U) := by
    apply onTotal ht
    rintro ⟨a, b⟩
    simp only [ContinuousLinearMap.comp_apply, S.second, he]
  exact DFunLike.congr_fun hh v

/-- On the original placement pair, the canonical free modulation turns
the transmitted arm into the actual recentered join Weyl. The comparison
uses the original conditional row with the other four factors intact. -/
theorem joinPrompt_modulated_pair (hu : workingAge q.1 (joinAge R q.1))
    (hband : (I.released.row R hR q.1 hl q.2.2).flight.travelBand ⊆
      {k | outerBand R (k / M q.1)}) :
    let S := (I.released.placement R).residual
    let T := (I.released.placement R).travel q.1.1
    let row := I.released.row R hR q.1 hl q.2.2
    ∃ U : Unitary x.H x.H,
      (∀ v, freePhase x R (joinAge R q.1) (centre q.1) v (U v)) ∧
      ∀ a v : x.H.E, T.regroup (S.pair a (row.modulated (joinAge R q.1) v)) =
        S.right.pull (unitaryOp (x.F.D (travelling I R hR q hl)))
          (S.right.pull (unitaryOp U) (T.regroup (S.pair a (joinPromptSpectators I hR q hl v)))) := by
  dsimp only
  obtain ⟨hg, hchart, houter⟩ := joinPromptArm_domain I hR q hl hu hband
  obtain ⟨U, hU, hm⟩ := I.released.outputModulation R hR q.1 hl q.2.2 (joinAge R q.1)
  have hs := (I.released.opticalSplit R hR q.1 hl q.2.2).1 _ hg hchart
  let S := (I.released.placement R).residual
  let T := (I.released.placement R).travel q.1.1
  refine ⟨U, hU, fun a v => ?_⟩
  rw [T.modulationOnPair hm, premodulated_separate, hs, ← S.second, T.bandWeyl _ hg hchart]
  apply onRight_intertwine
  intro w
  exact freePhase_joinWeyl R q.1 U hU _ hg houter w

/-- The two canonical released fibres at the literal join date use one
comparison column. The negative pulse retains the existing antiunitary
mate, with its original input mate and all the retained factors. -/
theorem joinPrompt_released_pair (hu : workingAge q.1 (joinAge R q.1))
    (hband : (I.released.row R hR q.1 hl q.2.2).flight.travelBand ⊆
      {k | outerBand R (k / M q.1)}) :
    let S := (I.released.placement R).residual
    let T := (I.released.placement R).travel q.1.1
    let X := centre q.1
    let label : ReleaseIndex := (q, joinAge R q.1, X)
    let W := S.right.pull (unitaryOp (x.F.D (travelling I R hR q hl)))
    let mate := x.θ.boundary.symmetry.mate
    ∃ U : Unitary x.H x.H,
      (∀ v, freePhase x R (joinAge R q.1) X v (U v)) ∧
      ∀ a v : x.H.E,
        let bare := S.right.pull (unitaryOp U)
          (T.regroup (S.pair a (joinPromptSpectators I hR q hl (I.released.incident.raw X v))))
        (I.released.releasedField R hR (loadTime R) true).fibre label (S.pair a v) = W bare ∧
        (I.released.releasedField R hR (loadTime R) false).fibre label (mate (S.pair a v)) =
          mate (W bare) := by
  dsimp only
  obtain ⟨U, hU, hh⟩ := joinPrompt_modulated_pair I hR q hl hu hband
  let X := centre q.1
  let u := joinAge R q.1
  let l := atAge q (loadTime R) u X
  have hl' : Canonical.BH.valid B.clock.s l := hl
  let rowAt (s : ℝ) :=
    (I.released.row R hR (q.1.1, ScalarModel.BH.total q.1, q.1.2.2.1, s, X, q.1.2.2.2.2.2)
      hl q.2.2).modulated u
  have hrow : (I.released.row R hR l hl' q.2.2).modulated u =
      (I.released.row R hR q.1 hl q.2.2).modulated u := by
    change rowAt (loadTime R - u) = rowAt (shift q.1)
    rw [show loadTime R - u = shift q.1 by simp [u, joinAge]]
  refine ⟨U, hU, fun a v => ?_⟩
  have he := I.released.releasedOn R hR (loadTime R) q u X hl' a v
  dsimp only at he
  rw [hrow] at he
  rw [I.released.releasedMate, he]
  exact ⟨hh a _, congrArg x.θ.boundary.symmetry.mate (hh a _)⟩

/-- The input label of the Fourier fibre keeps its fine readout and branch.
Its row is redated to the integration point of age and spatial centre. -/
def joinRedatedFine (q : ScalarModel.BH.Front.Fine) (R u : ℝ) (X : Space3) : ScalarModel.BH.Front.Fine :=
  (atAge q (loadTime R) u X, q.2)

/-- The transmitted Weyl separation also holds at each age and centre
of the canonical release Fourier integral on its stated working band. -/
theorem joinPrompt_released_redated_pair (u : ℝ) (X : Space3)
    (hq : Canonical.BH.valid B.clock.s (joinRedatedFine q R u X).1)
    (hu : workingAge (joinRedatedFine q R u X).1 u)
    (hband : (I.released.row R hR (joinRedatedFine q R u X).1 hq q.2.2).flight.travelBand ⊆
      {k | outerBand R (k / M (joinRedatedFine q R u X).1)}) :
    let q' := joinRedatedFine q R u X
    let S := (I.released.placement R).residual
    let T := (I.released.placement R).travel q.1.1
    let label : ReleaseIndex := (q, u, X)
    let W := S.right.pull (unitaryOp (x.F.D (travelling I R hR q' hq)))
    let mate := x.θ.boundary.symmetry.mate
    ∃ U : Unitary x.H x.H, (∀ v, freePhase x R u X v (U v)) ∧
      ∀ a v : x.H.E,
        let bare := S.right.pull (unitaryOp U)
          (T.regroup (S.pair a (joinPromptSpectators I hR q' hq (I.released.incident.raw X v))))
        (I.released.releasedField R hR (loadTime R) true).fibre label (S.pair a v) = W bare ∧
        (I.released.releasedField R hR (loadTime R) false).fibre label (mate (S.pair a v)) =
          mate (W bare) := by
  dsimp only
  let q' := joinRedatedFine q R u X
  have hage : joinAge R q'.1 = u := by
    simp [q', joinRedatedFine, joinAge, shift, atAge]
  obtain ⟨U, hU, hh⟩ := joinPrompt_modulated_pair I hR q' hq (hage.symm ▸ hu) hband
  rw [hage] at hU hh
  refine ⟨U, hU, fun a v => ?_⟩
  rw [I.released.releasedMate, I.released.releasedOn R hR (loadTime R) q u X hq]
  exact ⟨hh a _, congrArg x.θ.boundary.symmetry.mate (hh a _)⟩

end QG.Scalar.Records
