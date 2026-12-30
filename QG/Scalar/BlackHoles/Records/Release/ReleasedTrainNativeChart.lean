import QG.Scalar.BlackHoles.Records.Release.ReleasedTrainPhysicalWeyl
import QG.Scalar.BlackHoles.Records.Release.ReleasedTrainRedatedKernel
import QG.Oscillator.Displace

/-! The redated native release acts on the same travelling finite chart
used to approximate its bare column, with the residual factor retained. -/

noncomputable section

open MeasureTheory
open scoped Classical ENNReal InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven QG.ScalarModel.RecordTape QG.ScalarModel.Null
open QG.Boson QG.Oscillator QG.Witness QG.Recognition QG.Canonical.OldPrompt
open QG.Canonical.BH.Driven QG.Canonical.ReleasedColumn QG.Canonical.TrainTransfer
open QG.Scalar.Barriers QG.Scalar.Laboratory QG.Approximation

namespace QG.Scalar.Records
open RetainedTrain
open private coordL2 from QG.Scalar.Laboratory.Resets.ResetNumber
open private promptArms joinPromptArm_domain from QG.Scalar.BlackHoles.Records.Release.ReleasedPromptWeyl

variable {H : Hilbert} {n : ℕ}

/-- Exact physical displacement of an ordinary Schwartz column on a
prescribed finite white prefix. The two coordinates use the original
physical amplitude, understood in momentum Lebesgue measure. -/
theorem ordinaryReceiptSchwartzChart_displacement (S : Sectors H) (b : WhiteBasis)
    (a : Amp) (ha : Amplitude a) (z : PhaseSpace n)
    (hz : resetPlaneAmplitude b z =ᵐ[volume] a)
    (g : SchwartzMap (Coord n) ℂ) :
    S.displacement a (ordinaryReceiptSchwartzChart S b g) =
      ordinaryReceiptSchwartzChart S b (schwartzDisp 1 z.fst z.snd g) := by
  unfold ordinaryReceiptSchwartzChart
  rw [show coordL2 (schwartzDisp 1 z.fst z.snd g) =
      weylCoord 1 z.fst z.snd (coordL2 g) from schwartzDisp_toLp _ _ _ _]
  exact (releaseCylinderEmbedding_packetWeyl S b a ha z hz _).symm

private theorem rightWeyl_norm {A B C : Hilbert} (P : Split A B C)
    (U : Unitary B B) (w : C.E) : ‖P.right.pull (unitaryOp U) w‖ = ‖w‖ := by
  refine (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).2 ?_ w
  rw [← pullAdjoint P.right.toOperation,
    show (unitaryOp U).adjoint = unitaryOp U.symm from U.adjoint_eq_symm]
  apply onTotal (pairTotal P)
  rintro ⟨a, b⟩
  simp only [ContinuousLinearMap.comp_apply, P.second, one_apply_eq_self]
  exact congrArg (P.pair a) (U.symm_apply_apply b)

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : QG.Canonical.BH.System field f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M₀ : Body.Assignment f p} {A : QG.Canonical.BH.Occupation B}
variable {R : ℝ} {h : R ≥ A.first} {ε C δ : ℝ} {Q : Plan M₀ A i h d ε C δ}
variable {r : Q.Settings}

private abbrev ChartModes := ↥(joinOnlyPart Q)

set_option maxHeartbeats 1500000 in
theorem releasedTravelling_valid
    (I : QG.Canonical.BH.Inputs B) (hR : 0 < R) (q : Front.Fine)
    (hl : QG.Canonical.BH.valid B.clock.s q.1)
    (hu : workingAge q.1 (joinAge R q.1))
    (hband : (I.released.row R hR q.1 hl q.2.2).flight.travelBand ⊆
      {k | outerBand R (k / M q.1)}) :
    Amplitude (travelling I R hR q hl) := by
  change Amplitude (atJoin c R q.1 (promptArms I hR q hl 0))
  apply freeFlight_valid
  convert space_valid (c.length • centre q.1) (joinPromptArm_domain I hR q hl hu hband).1 using 1
  funext k j
  simp [DS.translate, spaceAmp, cis, real_inner_comm k (c.length • centre q.1)]

/-- At one admitted date both quadratures of the original travelling
displacement lie in a finite white prefix independent of the subsequent
finite train basis. -/
theorem releasedTravelling_white_prefix
    (I : QG.Canonical.BH.Inputs B) (hR : 0 < R) (q : Front.Fine)
    (hl : QG.Canonical.BH.valid B.clock.s q.1)
    (hu : workingAge q.1 (joinAge R q.1))
    (hband : (I.released.row R hR q.1 hl q.2.2).flight.travelBand ⊆
      {k | outerBand R (k / M q.1)}) :
    ∃ (bTravel : WhiteBasis) (dTravel : ℕ) (z : PhaseSpace dTravel),
      resetPlaneAmplitude bTravel z =ᵐ[volume] travelling I R hR q hl := by
  obtain ⟨bTravel, dTravel, z, _, hz⟩ := releasedTrain_exists_packet_white_prefix
    (fun _ : Fin 1 => travelling I R hR q hl) (fun _ => releasedTravelling_valid I hR q hl hu hband)
  exact ⟨bTravel, dTravel, z 0, hz 0⟩

set_option maxHeartbeats 2100000 in
/-- For the original admitted section, a finite Schwartz comparison on the
travelling factor is displaced on that factor and then passed through the
actual finite train. The Hilbert error after these operations is exactly
the error of the bare comparison, even for finite sums with different
residual vectors. The capped Fourier kernel reads the same model and its
error is bounded by the product of the actual kernel norm and that error. -/
theorem releasedCappedKernel_redated_chart_error
    (V : Run Q r)
    (U : Unitary (Register (ChartModes (Q := Q))) (Register (ChartModes (Q := Q))))
    (I : QG.Canonical.BH.Inputs B) (hR : 0 < R) (v : x.H.E)
    (Γ : Shear c) (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (β : WhiteBasis)
    (reset : Reset x Q.oldTrain.wave) (L : Iso x.H reset.carrier) (N : ℕ)
    (q : Front.Fine) (u : ℝ) (X : Space3)
    (hl : QG.Canonical.BH.valid B.clock.s (joinRedatedFine q R u X).1)
    (hu : (q,u,X) ∈ releaseWorkingAges)
    (ht : 3 * Δ B.clock.s q.1.1 < clockSpeed B.clock.s q.1.1 * u)
    (hs : selected (atAge q (loadTime R) u X)) (hp : q.2.1 = true)
    (hband : (I.released.row R hR (joinRedatedFine q R u X).1 hl q.2.2).flight.travelBand ⊆
      {k | outerBand R (k / M (joinRedatedFine q R u X).1)}) :
    let l := atAge q (loadTime R) u X
    let q' := joinRedatedFine q R u X
    let P := I.released.placement R
    let entered := Canonical.BH.analysed B.clock B.Y.Z l.1 (total l) l.2.2.1
      (I.released.line R (loadTime R) v l.1) u
    let residual := I.released.spatial.read l.1 (total l) l.2.2.1 (I.read.vac entered) (q,X)
    let a := travelling I R hR q' hl
    let T := resetFinish_trainPrefixIso Γ S β reset N
    ∃ free : Unitary x.H x.H, (∀ w, freePhase x R u X w (free w)) ∧
      let bare := P.residual.right.pull (unitaryOp free)
        ((P.travel q.1.1).regroup (P.residual.pair residual
          (joinPromptSpectators I hR q' hl (I.released.incident.raw X x.o))))
      ∀ (n k : ℕ) (βTravel : WhiteBasis) (z : PhaseSpace n)
        (_ : resetPlaneAmplitude βTravel z =ᵐ[volume] a)
        (w : Fin k → x.H.E) (g : Fin k → SchwartzMap (Coord n) ℂ),
        let bareModel := ∑ k, P.residual.pair (w k) (ordinaryReceiptSchwartzChart S βTravel (g k))
        let model := ∑ k, P.residual.pair (w k)
          (ordinaryReceiptSchwartzChart S βTravel (schwartzDisp 1 z.fst z.snd (g k)))
        ‖T (arrivalReleasedSection I R hR (loadTime R) v (q,u,X)) - T model‖ =
            ‖bare - bareModel‖ ∧
        ∀ a j,
          let K := releasedCappedKernel V U I a j (q,u,X)
          ‖⟪L K, T (arrivalReleasedSection I R hR (loadTime R) v (q,u,X))⟫_ℂ -
             ⟪L K, T model⟫_ℂ‖ ≤ ‖K‖ * ‖bare - bareModel‖ := by
  intro l q' P entered residual a T
  obtain ⟨free, hfree, hPair⟩ := joinPrompt_released_redated_pair I hR q u X hl
    ((mem_releaseWorkingAges_iff (loadTime R) (q,u,X)).mp hu) hband
  refine ⟨free, hfree, ?_⟩
  intro bare n k βTravel z hz w g bareModel model
  have hAge : joinAge R q'.1 = u := by
    simp [q', joinRedatedFine, joinAge, ScalarModel.BH.shift, atAge]
  have hWorking : workingAge q'.1 (joinAge R q'.1) := by
    rw [hAge]
    exact (mem_releaseWorkingAges_iff (loadTime R) (q,u,X)).mp hu
  have ha : Amplitude a := releasedTravelling_valid I hR q' hl hWorking hband
  let W := P.residual.right.pull (unitaryOp (x.F.D a))
  have hArrival : arrivalReleasedSection I R hR (loadTime R) v (q,u,X) = W bare := by
    have hGate : QG.Canonical.BH.valid B.clock.s l ∧
        3 * Δ B.clock.s l.1 < clockSpeed B.clock.s l.1 * u ∧ selected l ∧ q.2.1 = true :=
      ⟨hl, ht, hs, hp⟩
    unfold arrivalReleasedSection incidentTransferInput
    dsimp only
    rw [ite_eq_left hGate]
    exact (hPair residual x.o).1
  have hAction (g₀ : SchwartzMap (Coord n) ℂ) : x.F.D a (ordinaryReceiptSchwartzChart S βTravel g₀) =
      ordinaryReceiptSchwartzChart S βTravel (schwartzDisp 1 z.fst z.snd g₀) := by
    rw [hF]
    exact ordinaryReceiptSchwartzChart_displacement S βTravel a ha z hz g₀
  have hModel : W bareModel = model := by
    change W (∑ k, P.residual.pair (w k) (ordinaryReceiptSchwartzChart S βTravel (g k))) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    change P.residual.right.pull (unitaryOp (x.F.D a))
      (P.residual.pair (w k) (ordinaryReceiptSchwartzChart S βTravel (g k))) = _
    rw [P.residual.second]
    exact congrArg (P.residual.pair (w k)) (hAction (g k))
  have hNorm : ‖T (arrivalReleasedSection I R hR (loadTime R) v (q,u,X)) - T model‖ =
      ‖bare - bareModel‖ := by
    rw [hArrival, ← hModel, ← map_sub, T.norm_map, ← map_sub]
    exact rightWeyl_norm P.residual (x.F.D a) _
  refine ⟨hNorm, ?_⟩
  intro a₀ j K
  rw [← inner_sub_right]
  calc
    _ ≤ ‖L K‖ * ‖T (arrivalReleasedSection I R hR (loadTime R) v (q,u,X)) - T model‖ :=
      norm_inner_le_norm _ _
    _ = _ := by rw [L.norm_map, hNorm]

open private trainPrefixPullback_norm_le from QG.Scalar.BlackHoles.Records.Release.ReleasedPhaseChart
open private ofReal_norm_sq_L2 from QG.Scalar.BlackHoles.Records.Release.ReleasedArrivalComparison

set_option maxHeartbeats 1300000 in
/-- Pass a square-integrable comparison on the original release law through
the common train, ideal read, Fourier transform and capped removal. Only the
integrated squared column error is needed, so on a working-age region it can
be bounded by the native bare error from the redated chart identity. -/
theorem releasedCappedRemoval_trainPrefix_chart_budget
    (V : Run Q r)
    (U : Unitary (Register (ChartModes (Q := Q))) (Register (ChartModes (Q := Q))))
    (S₀ : Op (Register (ChartModes (Q := Q))))
    (I : QG.Canonical.BH.Inputs B) (hR : 0 < R) (v : x.H.E) (m : ℕ)
    (hTransfer : I.released.transfers R hR (loadTime R) v m)
    (Γ : Shear c) (S : Sectors x.H) (β : WhiteBasis)
    (reset : Reset x Q.oldTrain.wave) (L : Iso x.H reset.carrier) (N : ℕ)
    (model : ReleaseIndex → x.H.E) (cost : ReleaseIndex → ℝ) {budget : ℝ} :
    let μ := ((I.released.placement R).labelMeasure.prod volume : Measure ReleaseIndex)
    let g := arrivalReleasedSection I R hR (loadTime R) v
    let T := resetFinish_trainPrefixIso Γ S β reset N
    let C₀ := trainPrefixPullback Γ S β reset L N
    MemLp model 2 μ →
    (∀ᵐ z ∂μ, ‖T (g z) - T (model z)‖ ^ 2 ≤ cost z) →
    (∫⁻ z, ENNReal.ofReal (cost z) ∂μ) ≤ ENNReal.ofReal budget →
    0 ≤ budget →
    ∃ hg : MemLp (C₀ ∘ g) 2 μ, ∃ hm : MemLp (C₀ ∘ model) 2 μ,
      (∑ a, ‖S₀ (releasedCappedRemoval V U I (I.released.fourier R true (hg.toLp (C₀ ∘ g))) a -
        releasedCappedRemoval V U I (I.released.fourier R true (hm.toLp (C₀ ∘ model))) a)‖ ^ 2) ≤
        (‖S₀‖ ^ 2 * V.oldReceipt.cap) * budget := by
  intro μ g T C₀ hModel hCost hIntegral hBudget
  obtain ⟨hG, _⟩ := transfer_target_eq_releasedSection I R hR (loadTime R) v m hTransfer
  let hg : MemLp (C₀ ∘ g) 2 μ := C₀.comp_memLp' hG
  let hm : MemLp (C₀ ∘ model) 2 μ := C₀.comp_memLp' hModel
  let e : Lp x.H.E 2 μ := hg.toLp (C₀ ∘ g) - hm.toLp (C₀ ∘ model)
  let P := I.released.fourier R true
  refine ⟨hg, hm, ?_⟩
  have he : ‖e‖ ^ 2 ≤ budget := by
    apply (ENNReal.ofReal_le_ofReal_iff hBudget).mp
    rw [ofReal_norm_sq_L2]
    refine (lintegral_mono_ae ?_).trans hIntegral
    filter_upwards [Lp.coeFn_sub (hg.toLp (C₀ ∘ g)) (hm.toLp (C₀ ∘ model)),
      hg.coeFn_toLp, hm.coeFn_toLp, hCost] with z he_z hg_z hm_z hz
    rw [he_z, Pi.sub_apply, hg_z, hm_z]
    change ENNReal.ofReal (‖C₀ (g z) - C₀ (model z)‖ ^ 2) ≤ _
    rw [← map_sub]
    apply ENNReal.ofReal_le_ofReal
    have hNorm := trainPrefixPullback_norm_le Γ S β reset L N (g z - model z)
    have hT : ‖T (g z) - T (model z)‖ = ‖g z - model z‖ := by rw [← map_sub, T.norm_map]
    have hSq := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
    rw [← hT] at hSq
    exact hSq.trans hz
  refine (releasedCappedRemoval_difference_le V U S₀ I
    (P (hg.toLp (C₀ ∘ g))) (P (hm.toLp (C₀ ∘ model)))).trans ?_
  rw [← map_sub, P.norm_map]
  exact mul_le_mul_of_nonneg_left he (by positivity)

end QG.Scalar.Records
