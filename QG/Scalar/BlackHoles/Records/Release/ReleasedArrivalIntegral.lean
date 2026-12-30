import QG.Scalar.BlackHoles.Records.Release.ReleasedArrivalComparison
import QG.Scalar.BlackHoles.Barriers.Apertures.IncidentTransfers

/-! The exact transfer target is the Fourier image of the full released section. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Classical InnerProductSpace Topology ENNReal
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven QG.ScalarModel.RecordTape
open QG.Canonical.BH.Driven QG.Canonical.ReleasedColumn
open QG.Scalar.Barriers

namespace QG.Scalar.Records

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : QG.Canonical.BH.System field f J F}

/-- The positive released field section before Fourier analysis, with
the original admitted load and no age or centre cutoff. -/
def arrivalReleasedSection (I : QG.Canonical.BH.Inputs B)
    (R : ℝ) (hR : 0 < R) (t : ℝ) (v : x.H.E) (z : ReleaseIndex) : x.H.E :=
  (I.released.releasedField R hR t true).fibre z (incidentTransferInput I R t v z)

set_option maxHeartbeats 2400000 in
/-- The transfer's compact convergence implies square integrability of
the full positive released section. Its Fourier image is the exact
target appearing in the original transfer certificate. -/
theorem transfer_target_eq_releasedSection (I : QG.Canonical.BH.Inputs B)
    (R : ℝ) (hR : 0 < R) (t : ℝ) (v : x.H.E) (m : ℕ)
    (hTransfer : I.released.transfers R hR t v m) :
    let ν := ((I.released.placement R).labelMeasure.prod volume : Measure ReleaseIndex)
    let g := arrivalReleasedSection I R hR t v
    ∃ hg : MemLp g 2 ν,
      (Classical.choose_spec hTransfer).1.toLp (Classical.choose hTransfer) =
        I.released.fourier R true (hg.toLp g) := by
  intro ν g
  let μ := ((I.released.placement R).labelMeasure.prod volume : Measure JointIndex)
  let P := I.released.placement R
  let W := I.released.releasedField R hR t true
  let gN (N : ℕ) := (transferCut N).indicator g
  let tr (N : ℕ) := releaseFourier I.released.bump P.shear (gN N)
  let target := Classical.choose hTransfer
  have hCut (N : ℕ) : gN N = fun p : ReleaseIndex =>
      let q := p.1
      let u := p.2.1
      let X := p.2.2
      let l := atAge q t u X
      if QG.Canonical.BH.valid B.clock.s l ∧
          3*Δ B.clock.s l.1 < clockSpeed B.clock.s l.1*u ∧
          selected l ∧ q.2.1 = true ∧ |u| ≤ N ∧ ‖X‖ ≤ N then
        let entered := Canonical.BH.analysed B.clock B.Y.Z l.1 (total l) l.2.2.1 (I.released.line R t v l.1) u
        W.fibre p (P.residual.pair
          (I.released.spatial.read l.1 (total l) l.2.2.1 (I.read.vac entered) (q, X)) x.o)
      else 0 := by
    funext p
    dsimp only [gN]
    by_cases hp : p ∈ transferCut N
    · rw [indicator_of_mem hp]
      simp only [g, arrivalReleasedSection, incidentTransferInput, hp.1, hp.2, and_true]
      split <;> simp [P, W]
    · rw [indicator_of_notMem hp]
      exact (ite_eq_right (fun h => hp ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩)).symm
  have hspec := Classical.choose_spec hTransfer
  have htarget : MemLp target 2 μ := hspec.1
  obtain ⟨hcut, hlim, _⟩ := hspec.2
  have hcuts (N : ℕ) : MemLp (tr N) 2 μ ∧ MemLp (gN N) 2 ν := by
    simpa only [tr, hCut N] using hcut N
  have hlim' : Tendsto (fun N => eLpNorm (tr N - target) 2 μ) atTop (𝓝 0) := by
    simpa only [tr, target, hCut] using hlim
  let vN (N : ℕ) := (hcuts N).2.toLp (gN N)
  have hFourier (N : ℕ) : I.released.fourier R true (vN N) =ᵐ[μ] tr N := by
    apply I.released.fourierCompact
    intro q u X hOut
    exact indicator_of_notMem
      (fun hIn : (q,u,X) ∈ transferCut N => hOut.elim (not_lt_of_ge hIn.1) (not_lt_of_ge hIn.2)) _
  have hLp : Tendsto (fun N => I.released.fourier R true (vN N)) atTop
      (𝓝 (htarget.toLp target)) := by
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' tr (fun N => (hcuts N).1) target htarget).2 hlim'
    apply h.congr
    intro N
    exact (Lp.ext ((hFourier N).trans ((hcuts N).1.coeFn_toLp).symm)).symm
  have hPt : ∀ᵐ z ∂ν, Tendsto (fun N => gN N z) atTop (𝓝 (g z)) := by
    refine ae_of_all _ fun z => ?_
    obtain ⟨K, hK⟩ := exists_nat_ge (max |z.2.1| ‖z.2.2‖)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop K] with N hN
    have hKN : (K : ℝ) ≤ N := by exact_mod_cast hN
    have hIn : z ∈ transferCut N :=
      ⟨(le_max_left ..).trans (hK.trans hKN), (le_max_right ..).trans (hK.trans hKN)⟩
    exact (indicator_of_mem hIn g).symm
  have hMeas := aestronglyMeasurable_of_tendsto_ae atTop (fun N => (hcuts N).2.aestronglyMeasurable) hPt
  have hBounds : ∀ᶠ N in atTop, eLpNorm (gN N) 2 ν ≤ ENNReal.ofReal (‖htarget.toLp target‖ + 1) := by
    filter_upwards [hLp.norm.eventually_le_const (lt_add_of_pos_right _ zero_lt_one)] with N hN
    rw [← Lp.enorm_toLp (hcuts N).2, ← ofReal_norm, ← (I.released.fourier R true).norm_map (vN N)]
    exact ENNReal.ofReal_le_ofReal hN
  have hg : MemLp g 2 ν := by
    rw [memLp_iff]
    exact (Lp.eLpNorm_le_of_ae_tendsto hBounds (fun N => (hcuts N).2.aestronglyMeasurable)
      hMeas hPt).trans_lt ENNReal.ofReal_lt_top
  refine ⟨hg, ?_⟩
  have hPre := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' gN (fun N => (hcuts N).2) g hg).2
    (tendsto_eLpNorm_transferCut_sub hg)
  exact tendsto_nhds_unique hLp ((I.released.fourier R true).continuous.continuousAt.tendsto.comp hPre)

set_option maxHeartbeats 2400000 in
/-- The exact target tests against the original positive section through
the adjoint Fourier map on the full age and centre measure. -/
theorem transfer_target_test_integral (I : QG.Canonical.BH.Inputs B)
    (R : ℝ) (hR : 0 < R) (t : ℝ) (v : x.H.E) (m : ℕ)
    (hTransfer : I.released.transfers R hR t v m)
    (test : Lp x.H.E 2 ((I.released.placement R).labelMeasure.prod volume : Measure JointIndex)) :
    let ν := ((I.released.placement R).labelMeasure.prod volume : Measure ReleaseIndex)
    let F := (I.released.fourier R true).toContinuousLinearMap
    ⟪test, (Classical.choose_spec hTransfer).1.toLp (Classical.choose hTransfer)⟫_ℂ =
      ∫ z, ⟪F.adjoint test z, arrivalReleasedSection I R hR t v z⟫_ℂ ∂ν := by
  intro ν F
  obtain ⟨hg, hEq⟩ := transfer_target_eq_releasedSection I R hR t v m hTransfer
  rw [hEq]
  change ⟪test, F (hg.toLp _)⟫_ℂ = _
  rw [← ContinuousLinearMap.adjoint_inner_left, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp] with z hz
  rw [hz]

variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : QG.Canonical.BH.Occupation B}
variable {R : ℝ} {h : R ≥ A.first} {ε C δ : ℝ} {Q : Plan M A i h d ε C δ}
variable {r : Q.Settings}

private abbrev Modes := ↥(joinOnlyPart Q)

set_option maxHeartbeats 1600000 in
/-- One comparison column pays the physical error and all capped tests
of the exact admitted positive release integral at the installed date. -/
theorem receiptCappedArrival_of_releaseIntegral (V : Run Q r)
    (U : Unitary (Register (Modes (Q := Q))) (Register (Modes (Q := Q))))
    (I : QG.Canonical.BH.Inputs B) (hR : 0 < R) (m : ℕ) (v : Letters.E)
    (hTransfer : I.released.transfers R hR (loadTime R) (arrival A i R h v) m) :
    let P := I.released.placement R
    let ν := (P.labelMeasure.prod volume : Measure ReleaseIndex)
    let read := QG.Scalar.Binding.coefficientIso P.output
    let F := (I.released.fourier R true).toContinuousLinearMap
    ∃ comparison : x.H.E,
      ‖arrival A i R h v - comparison‖ ^ 2 ≤ 3 * (R ^ m)⁻¹ ∧
      ∀ a : JoinOldRemovalIndex V, ∀ j : Modes (Q := Q),
        let test := receiptCappedRemovedModeTest V U a j
        ⟪test, comparison⟫_ℂ =
          ∫ z, ⟪F.adjoint (read (f.stopped.symm test)) z,
            arrivalReleasedSection I R hR (loadTime R) (arrival A i R h v) z⟫_ℂ ∂ν := by
  intro P ν read F
  obtain ⟨comparison, hError, hRead⟩ :=
    receiptCappedArrival_of_canonicalRelease V U I hR m v hTransfer
  refine ⟨comparison, hError, fun a j => ?_⟩
  intro test
  exact (hRead a j).trans
    (transfer_target_test_integral I R hR (loadTime R) (arrival A i R h v) m hTransfer
      (read (f.stopped.symm test)))

end QG.Scalar.Records
