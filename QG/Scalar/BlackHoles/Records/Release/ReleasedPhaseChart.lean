import QG.Scalar.BlackHoles.Records.Release.ReleasedWorkingAge
import QG.Scalar.BlackHoles.Records.Release.ReleasedPromptWeyl
import QG.Scalar.BlackHoles.Records.Release.OldTrainPhase
import QG.Scalar.BlackHoles.Records.Release.TrainOrderedGradient

/-! The literal capped coefficient read on the positive released section. -/

noncomputable section

open MeasureTheory Filter Set
open scoped Classical ENNReal InnerProductSpace Topology
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven QG.ScalarModel.RecordTape QG.ScalarModel.Null
open QG.Canonical.BH.Driven QG.Canonical.ReleasedColumn QG.Canonical.TrainTransfer
open QG.Scalar.Barriers
open QG.Boson QG.Witness QG.Canonical.OldPrompt

namespace QG.Scalar.Records

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : QG.Canonical.BH.System field f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M₀ : Body.Assignment f p} {A : QG.Canonical.BH.Occupation B}
variable {R : ℝ} {h : R ≥ A.first} {ε C δ : ℝ} {Q : Plan M₀ A i h d ε C δ}
variable {r : Q.Settings}

private abbrev Modes := ↥(joinOnlyPart Q)
private abbrev releaseMeasure (I : QG.Canonical.BH.Inputs B) (R : ℝ) : Measure ReleaseIndex :=
  (I.released.placement R).labelMeasure.prod volume

/-- The exact capped test in the original age and centre integration coordinates. -/
def releasedCappedKernel (V : Run Q r)
    (U : Unitary (Register (Modes (Q := Q))) (Register (Modes (Q := Q))))
    (I : QG.Canonical.BH.Inputs B) (a : JoinOldRemovalIndex V) (j : Modes (Q := Q)) :
    Lp x.H.E 2 (releaseMeasure I R) :=
  (I.released.fourier R true).toContinuousLinearMap.adjoint
    (QG.Scalar.Binding.coefficientIso (I.released.placement R).output
      (f.stopped.symm (receiptCappedRemovedModeTest V U a j)))

set_option maxHeartbeats 1200000 in
/-- Read a coefficient with its original occupation multiplier. The formula
holds for any square-integrable section on the same positive release measure. -/
theorem releasedCappedRemoval_section_entry (V : Run Q r)
    (U : Unitary (Register (Modes (Q := Q))) (Register (Modes (Q := Q))))
    (I : QG.Canonical.BH.Inputs B) {g : ReleaseIndex → x.H.E}
    (hg : MemLp g 2 (releaseMeasure I R)) (a : JoinOldRemovalIndex V) (j : Modes (Q := Q)) :
    (U.symm (releasedCappedRemoval V U I (I.released.fourier R true (hg.toLp g)) a)).ofLp j =
      (Real.sqrt ((a.2.2.2.val j : ℝ) + 1) : ℂ) *
        ∫ z, ⟪releasedCappedKernel V U I a j z, g z⟫_ℂ ∂releaseMeasure I R := by
  rw [releasedCappedRemoval, receiptCappedRemovalFromTests, U.symm_apply_apply]
  rw [WithLp.ofLp_toLp]
  congr 1
  let test := QG.Scalar.Binding.coefficientIso (I.released.placement R).output
    (f.stopped.symm (receiptCappedRemovedModeTest V U a j))
  let T := (I.released.fourier R true).toContinuousLinearMap
  change ⟪test, T (hg.toLp g)⟫_ℂ = ∫ z, ⟪T.adjoint test z, g z⟫_ℂ ∂releaseMeasure I R
  rw [← ContinuousLinearMap.adjoint_inner_left, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp] with z hz
  rw [hz]

/-- Apply the exact entry formula to a measurable restriction of the literal
positive release. In particular the same formula applies to the working ages
and to their intersection with any compact transfer cutoff. -/
theorem releasedCappedRemoval_restricted_entry (V : Run Q r)
    (U : Unitary (Register (Modes (Q := Q))) (Register (Modes (Q := Q))))
    (I : QG.Canonical.BH.Inputs B) (hR : 0 < R) (m : ℕ) (v : Letters.E)
    (hTransfer : I.released.transfers R hR (loadTime R) (arrival A i R h v) m)
    {E : Set ReleaseIndex} (hE : MeasurableSet E)
    (a : JoinOldRemovalIndex V) (j : Modes (Q := Q)) :
    let g := arrivalReleasedSection I R hR (loadTime R) (arrival A i R h v)
    ∃ hg : MemLp (E.indicator g) 2 (releaseMeasure I R),
      (U.symm (releasedCappedRemoval V U I
        (I.released.fourier R true (hg.toLp (E.indicator g))) a)).ofLp j =
        (Real.sqrt ((a.2.2.2.val j : ℝ) + 1) : ℂ) *
          ∫ z in E, ⟪releasedCappedKernel V U I a j z, g z⟫_ℂ ∂releaseMeasure I R := by
  intro g
  obtain ⟨hg, _⟩ :=
    transfer_target_eq_releasedSection I R hR (loadTime R) (arrival A i R h v) m hTransfer
  have hcut : MemLp (E.indicator g) 2 (releaseMeasure I R) :=
    hg.indicator hE.nullMeasurableSet
  refine ⟨hcut, (releasedCappedRemoval_section_entry V U I hcut a j).trans ?_⟩
  congr 1
  rw [← integral_indicator hE]
  congr 1
  funext z
  by_cases hz : z ∈ E
  · simp [hz]
  · simp [hz]

/-- The literal admitted positive column is the redated modulated row with
its original residual and vacuum arm. -/
theorem arrivalReleasedSection_on_admission (I : QG.Canonical.BH.Inputs B)
    (hR : 0 < R) (t : ℝ) (v : x.H.E) (q : Front.Fine) (u : ℝ) (X : Space3)
    (hl : QG.Canonical.BH.valid B.clock.s (atAge q t u X))
    (ht : 3 * Δ B.clock.s q.1.1 < clockSpeed B.clock.s q.1.1 * u)
    (hs : selected (atAge q t u X)) (hp : q.2.1 = true) :
    let l := atAge q t u X
    let P := I.released.placement R
    let entered := Canonical.BH.analysed B.clock B.Y.Z l.1 (total l) l.2.2.1 (I.released.line R t v l.1) u
    let a := I.released.spatial.read l.1 (total l) l.2.2.1 (I.read.vac entered) (q,X)
    arrivalReleasedSection I R hR t v (q,u,X) =
      (P.travel l.1).regroup (P.residual.pair a
        ((I.released.row R hR l hl q.2.2).modulated u (I.released.incident.raw X x.o))) := by
  intro l P entered a
  have ht' : 3 * Δ B.clock.s l.1 < clockSpeed B.clock.s l.1 * u := ht
  have hGate : QG.Canonical.BH.valid B.clock.s l ∧
      3 * Δ B.clock.s l.1 < clockSpeed B.clock.s l.1 * u ∧ selected l ∧ q.2.1 = true :=
    ⟨hl, ht', hs, hp⟩
  unfold arrivalReleasedSection incidentTransferInput
  dsimp only
  rw [ite_eq_left hGate]
  exact I.released.releasedOn R hR t q u X hl a x.o

set_option maxHeartbeats 1400000 in
/-- Move the actual travelling Weyl onto the Fourier kernel at this
integration point. The other arms, scalar phase, incident vacuum and the
laboratory residual stay on the physical column. -/
theorem releasedCappedKernel_prompt_pair (V : Run Q r)
    (U : Unitary (Register (Modes (Q := Q))) (Register (Modes (Q := Q))))
    (I : QG.Canonical.BH.Inputs B) (hR : 0 < R) (v : x.H.E)
    (a : JoinOldRemovalIndex V) (j : Modes (Q := Q))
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
    let W := P.residual.right.pull (unitaryOp (x.F.D (travelling I R hR q' hl)))
    let K := releasedCappedKernel V U I a j (q,u,X)
    ∃ free : Unitary x.H x.H,
      (∀ w, freePhase x R u X w (free w)) ∧
      ⟪K, arrivalReleasedSection I R hR (loadTime R) v (q,u,X)⟫_ℂ =
        ⟪W.adjoint K, P.residual.right.pull (unitaryOp free)
          ((P.travel q.1.1).regroup (P.residual.pair residual
            (joinPromptSpectators I hR q' hl (I.released.incident.raw X x.o))))⟫_ℂ := by
  intro l q' P entered residual W K
  obtain ⟨free, hfree, hPair⟩ := joinPrompt_released_redated_pair I hR q u X hl
    ((mem_releaseWorkingAges_iff (loadTime R) (q,u,X)).mp hu) hband
  have hGate : QG.Canonical.BH.valid B.clock.s l ∧
      3 * Δ B.clock.s l.1 < clockSpeed B.clock.s l.1 * u ∧ selected l ∧ q.2.1 = true :=
    ⟨hl, ht, hs, hp⟩
  refine ⟨free, hfree, ?_⟩
  unfold arrivalReleasedSection incidentTransferInput
  dsimp only
  rw [ite_eq_left hGate, (hPair residual x.o).1, ContinuousLinearMap.adjoint_inner_left]

namespace RetainedTrain

variable {m : ℕ} {packet : Fin m → Amp}

/-- The finite train circuit is an isometry on the full incident field.
The norm-one blank is the zero digit of this same reset. -/
def resetFinish_trainPrefixIso (Γ : Shear c) (S : Sectors x.H) (β : WhiteBasis)
    (reset : Reset x packet) (n : ℕ) : x.H.E →ₗᵢ[ℂ] reset.carrier.E :=
  let U := trainPhaseCylinder x Γ packet S β n
  let T := (unitaryOp (fieldPhase reset.split U)).comp
    ((unitaryOp reset.exchange).comp ((pairWith reset.split (reset.basis 0)).comp (unitaryOp U.symm)))
  { toLinearMap := T.toLinearMap
    norm_map' := fun v => by
      have hb : ‖reset.basis 0‖ = 1 := by
        have hsq := reset.unit 0 0
        simp only [inner_self_eq_norm_sq_to_K, ite_true, RCLike.ofReal_eq_complex_ofReal] at hsq
        have hr : ‖reset.basis 0‖ ^ 2 = 1 := by exact_mod_cast hsq
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hr)
      change ‖fieldPhase reset.split U
        (reset.exchange (reset.split.pair (U.symm v) (reset.basis 0)))‖ = ‖v‖
      rw [(fieldPhase reset.split U).norm_map, reset.exchange.norm_map, pairNorm,
        U.symm.norm_map, hb, mul_one] }

private theorem trainIdeal_adjoint_self {Y : Hilbert} (L : Iso x.H Y) (v : x.H.E) :
    L.toContinuousLinearMap.adjoint (L v) = v := by
  exact DFunLike.congr_fun L.adjoint_comp_self v

/-- Pull the finite installed train back through the same ideal read. -/
def trainPrefixPullback (Γ : Shear c) (S : Sectors x.H) (β : WhiteBasis)
    (reset : Reset x packet) (L : Iso x.H reset.carrier) (n : ℕ) : Op x.H :=
  L.toContinuousLinearMap.adjoint.comp
    (resetFinish_trainPrefixIso Γ S β reset n).toContinuousLinearMap

private theorem trainPrefixPullback_norm_le (Γ : Shear c) (S : Sectors x.H) (β : WhiteBasis)
    (reset : Reset x packet) (L : Iso x.H reset.carrier) (n : ℕ) (v : x.H.E) :
    ‖trainPrefixPullback Γ S β reset L n v‖ ≤ ‖v‖ := by
  change ‖L.toContinuousLinearMap.adjoint (resetFinish_trainPrefixIso Γ S β reset n v)‖ ≤ ‖v‖
  refine (L.toContinuousLinearMap.adjoint.le_opNorm _).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map, LinearIsometry.norm_map]
  exact mul_le_of_le_one_left (norm_nonneg _) L.norm_toContinuousLinearMap_le

end RetainedTrain

open RetainedTrain

set_option maxHeartbeats 1400000 in
/-- The capped entry is exactly invariant when both the literal Fourier
kernel and the literal retained section are lifted by the same physical
old-train isometry. The order here is the installed inverse phase, exchange
with its blank, then forward phase. -/
theorem releasedCappedRemoval_train_entry (V : Run Q r)
    (U : Unitary (Register (Modes (Q := Q))) (Register (Modes (Q := Q))))
    (I : QG.Canonical.BH.Inputs B) {g : ReleaseIndex → x.H.E}
    (hg : MemLp g 2 (releaseMeasure I R))
    {U₀ : Iso Letters x.H} {η : ℝ} {Φ : Channel x.H Q.oldTrain.tape.H}
    (W : WholeTrain (tape := Q.oldTrain.tape) Q.oldTrain.wave Q.oldTrain.body
      Q.oldTrain.bank Q.oldTrain.channel Φ Q.oldTrain.shell U₀ η)
    (hW : W.physical = true) (a : JoinOldRemovalIndex V) (j : Modes (Q := Q)) :
    (U.symm (releasedCappedRemoval V U I (I.released.fourier R true (hg.toLp g)) a)).ofLp j =
      (Real.sqrt ((a.2.2.2.val j : ℝ) + 1) : ℂ) *
        ∫ z, ⟪W.ideal (releasedCappedKernel V U I a j z),
          W.reset.finish true (g z)⟫_ℂ ∂releaseMeasure I R := by
  rw [releasedCappedRemoval_section_entry V U I hg a j]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  have he := W.idealAction (g z)
  rw [hW] at he
  change ⟪releasedCappedKernel V U I a j z, g z⟫_ℂ =
    ⟪W.ideal (releasedCappedKernel V U I a j z), W.reset.finish true (g z)⟫_ℂ
  rw [← he, W.ideal.inner_map_map]

set_option maxHeartbeats 1400000 in
/-- Finite-prefix pairing uses the same test lift and the actual finite reset
column, with no change in the Fourier test or the receipt multiplier. -/
theorem releasedCappedRemoval_trainPrefix_entry (V : Run Q r)
    (U : Unitary (Register (Modes (Q := Q))) (Register (Modes (Q := Q))))
    (I : QG.Canonical.BH.Inputs B) {g : ReleaseIndex → x.H.E}
    (hg : MemLp g 2 (releaseMeasure I R))
    (Γ : Shear c) (S : Sectors x.H) (β : WhiteBasis)
    (reset : Reset x Q.oldTrain.wave) (L : Iso x.H reset.carrier)
    (n : ℕ) (a : JoinOldRemovalIndex V) (j : Modes (Q := Q)) :
    let T := trainPrefixPullback Γ S β reset L n
    let gn := fun z => T (g z)
    let hn : MemLp gn 2 (releaseMeasure I R) := T.comp_memLp' hg
    (U.symm (releasedCappedRemoval V U I (I.released.fourier R true (hn.toLp gn)) a)).ofLp j =
      (Real.sqrt ((a.2.2.2.val j : ℝ) + 1) : ℂ) *
        ∫ z, ⟪L (releasedCappedKernel V U I a j z),
          resetFinish_trainPrefix Γ S β reset (g z) n⟫_ℂ ∂releaseMeasure I R := by
  intro T gn hn
  rw [releasedCappedRemoval_section_entry V U I hn a j]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  change ⟪releasedCappedKernel V U I a j z,
    L.toContinuousLinearMap.adjoint (resetFinish_trainPrefix Γ S β reset (g z) n)⟫_ℂ = _
  exact ContinuousLinearMap.adjoint_inner_right L.toContinuousLinearMap _ _

private theorem trainPrefixPullback_tendsto
    (Q : Plan M₀ A i h d ε C δ)
    {U₀ : Iso Letters x.H} {η : ℝ} {Φ : Channel x.H Q.oldTrain.tape.H}
    (W : WholeTrain (tape := Q.oldTrain.tape) Q.oldTrain.wave Q.oldTrain.body
      Q.oldTrain.bank Q.oldTrain.channel Φ Q.oldTrain.shell U₀ η)
    (hW : W.physical = true) (Γ : Shear c) (S : Sectors x.H) (β : WhiteBasis)
    (hCut : x.θ.boundary.cut.cut = Γ.cut) (hBasis : x.θ.boundary.cut.basis = QG.Boson.frame β)
    (hJoint : ∀ n, x.θ.boundary.cut.joint n = S.joint β n) (v : x.H.E) :
    Tendsto (fun n => trainPrefixPullback Γ S β W.reset W.ideal n v) atTop (𝓝 v) := by
  have hPhase := resetFinish_trainPrefix_tendsto Γ S β hCut hBasis hJoint
    (oldTrain_wave_valid Q) W.reset v
  have he := W.idealAction v
  rw [hW] at he
  rw [← he] at hPhase
  have ht := (W.ideal.toContinuousLinearMap.adjoint.continuous.tendsto (W.ideal v)).comp hPhase
  rw [RetainedTrain.trainIdeal_adjoint_self] at ht
  exact ht

private theorem tendsto_toLp_of_strong_contractions {ν : Measure ReleaseIndex}
    {g : ReleaseIndex → x.H.E} (hg : MemLp g 2 ν)
    (T : ℕ → Op x.H) (hT : ∀ n v, ‖T n v‖ ≤ ‖v‖)
    (hStrong : ∀ v, Tendsto (fun n => T n v) atTop (𝓝 v)) :
    Tendsto (fun n => ((T n).comp_memLp' hg).toLp (fun z => T n (g z)))
      atTop (𝓝 (hg.toLp g)) := by
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n z => T n (g z))
    (fun n => (T n).comp_memLp' hg) g hg).mpr
  let D (n : ℕ) := fun z => T n (g z) - g z
  have hD (n : ℕ) : MemLp (D n) 2 ν := ((T n).comp_memLp' hg).sub hg
  let bnd := fun z => (2 : ℂ) • g z
  have hbnd : MemLp bnd 2 ν := hg.const_smul _
  have hFin : (∫⁻ z, ‖bnd z‖ₑ ^ (2 : ℝ) ∂ν) ≠ ∞ := by
    have he := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hbnd.aestronglyMeasurable
    change eLpNorm bnd 2 ν ^ (2 : ℝ) = (∫⁻ z, ‖bnd z‖ₑ ^ (2 : ℝ) ∂ν) at he
    rw [← he]
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hbnd.ne
  have hInt : Tendsto (fun n => ∫⁻ z, ‖D n z‖ₑ ^ (2 : ℝ) ∂ν) atTop (𝓝 0) := by
    rw [← lintegral_zero (μ := ν)]
    refine tendsto_lintegral_of_dominated_convergence' (fun z => ‖bnd z‖ₑ ^ (2 : ℝ))
      (fun n => (hD n).aestronglyMeasurable.enorm.pow_const _) ?_ hFin ?_
    · intro n
      refine ae_of_all _ fun z => ENNReal.rpow_le_rpow ?_ (by norm_num)
      rw [← ofReal_norm, ← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      calc
        ‖D n z‖ ≤ ‖T n (g z)‖ + ‖g z‖ := norm_sub_le _ _
        _ ≤ ‖g z‖ + ‖g z‖ := add_le_add_left (hT n _) _
        _ = ‖bnd z‖ := by simp [bnd, norm_smul, two_mul]
    · refine ae_of_all _ fun z => ?_
      have hz : Tendsto (fun n => D n z) atTop (𝓝 0) := by
        simpa only [sub_self] using (hStrong (g z)).sub (tendsto_const_nhds (x := g z))
      simpa only [Function.comp_def, enorm_zero, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] using
        ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).continuousAt.tendsto.comp hz.enorm)
  have hForm (n : ℕ) :
      eLpNorm (D n) 2 ν = (∫⁻ z, ‖D n z‖ₑ ^ (2 : ℝ) ∂ν) ^ (1/2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)
      (hD n).aestronglyMeasurable]
    norm_num
  change Tendsto (fun n => eLpNorm (D n) 2 ν) atTop (𝓝 0)
  simp_rw [hForm]
  simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1/2)] using
    ((ENNReal.continuous_rpow_const (y := (1/2 : ℝ))).continuousAt.tendsto.comp hInt)

set_option maxHeartbeats 1800000 in
/-- At fixed receipt cap, the weighted read of the true finite circuit converges
to the original read. This holds for every square-integrable section on the
same measure, including either the working ages or their compact restriction. -/
theorem releasedCappedRemoval_trainPrefix_tendsto (V : Run Q r)
    (U : Unitary (Register (Modes (Q := Q))) (Register (Modes (Q := Q))))
    (S₀ : Op (Register (Modes (Q := Q)))) (I : QG.Canonical.BH.Inputs B)
    {g : ReleaseIndex → x.H.E} (hg : MemLp g 2 (releaseMeasure I R))
    {U₀ : Iso Letters x.H} {η : ℝ} {Φ : Channel x.H Q.oldTrain.tape.H}
    (W : WholeTrain (tape := Q.oldTrain.tape) Q.oldTrain.wave Q.oldTrain.body
      Q.oldTrain.bank Q.oldTrain.channel Φ Q.oldTrain.shell U₀ η)
    (hW : W.physical = true) (Γ : Shear c) (S : Sectors x.H) (β : WhiteBasis)
    (hCut : x.θ.boundary.cut.cut = Γ.cut) (hBasis : x.θ.boundary.cut.basis = QG.Boson.frame β)
    (hJoint : ∀ n, x.θ.boundary.cut.joint n = S.joint β n) :
    let T := trainPrefixPullback Γ S β W.reset W.ideal
    let gN := fun n z => T n (g z)
    let hN : ∀ n, MemLp (gN n) 2 (releaseMeasure I R) := fun n => (T n).comp_memLp' hg
    let full := I.released.fourier R true (hg.toLp g)
    let prefixOut := fun n => I.released.fourier R true ((hN n).toLp (gN n))
    Tendsto (fun n => ∑ a, ‖S₀
      (releasedCappedRemoval V U I (prefixOut n) a - releasedCappedRemoval V U I full a)‖ ^ 2)
      atTop (𝓝 0) := by
  intro T gN hN full prefixOut
  have hLp := tendsto_toLp_of_strong_contractions hg T
    (RetainedTrain.trainPrefixPullback_norm_le Γ S β W.reset W.ideal)
    (trainPrefixPullback_tendsto Q W hW Γ S β hCut hBasis hJoint)
  have hPrefix : Tendsto prefixOut atTop (𝓝 full) :=
    (I.released.fourier R true).continuous.continuousAt.tendsto.comp hLp
  have hNorm : Tendsto (fun n => ‖prefixOut n - full‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hPrefix.sub (tendsto_const_nhds (x := full))).norm
  apply squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (fun n => releasedCappedRemoval_difference_le V U S₀ I (prefixOut n) full)
  simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using
    ((tendsto_const_nhds (x := ‖S₀‖ ^ 2 * V.oldReceipt.cap)).mul (hNorm.pow 2))

open QG.Scalar.Laboratory QG.Oscillator QG.Approximation
open private coordL2 numberAction from QG.Scalar.Laboratory.Resets.ResetNumber
open private arrayNorm_sq from QG.Scalar.BlackHoles.Records.Memory.JoinPromptArrayBudget
open private ofReal_norm_sq_L2 from QG.Scalar.BlackHoles.Records.Release.ReleasedArrivalComparison

set_option maxHeartbeats 2000000 in
/-- A finite coordinate chart transfers the two ordered lowering defects to
the actual capped Fourier read when their bounded reconstruction has the same
pairings against the capped Fourier kernels. The graph budget is integrated against the
original label, age and centre measure. -/
theorem releasedCappedRemoval_two_gradient_le {ι : Type} [Fintype ι]
    (V : Run Q r)
    (U : Unitary (Register (Modes (Q := Q))) (Register (Modes (Q := Q))))
    (S₀ : Op (Register (Modes (Q := Q)))) (I : QG.Canonical.BH.Inputs B)
    {g : ReleaseIndex → x.H.E} (hg : MemLp g 2 (releaseMeasure I R))
    (target : JoinOldRemovalIndex V → (Register (Modes (Q := Q))).E)
    (Γ : Shear c) (S : Sectors x.H) (β : WhiteBasis)
    (reset : Reset x Q.oldTrain.wave) (n : ℕ)
    (chart : ReleaseIndex → (Osc n →ₗᵢ[ℂ] reset.carrier.E))
    (incoming reached : ReleaseIndex → SchwartzMap (Coord n) ℂ)
    (beforeRows afterRows : ReleaseIndex → ι → Fin n → ℂ)
    (read : ReleaseIndex → (WithLp 2 (ι → reset.carrier.E) →L[ℂ] x.H.E))
    {L budget : ℝ} :
    let D : CoordinateCubic n := fun i j k => trainCubicCoeff Γ Q.oldTrain.wave β i.val j.val k.val
    let t := -1 / c.hbar
    let phase := trainPhaseCylinder x Γ Q.oldTrain.wave S β n
    let before := fun z => cubicPhaseSchwartz D (-t) (incoming z)
    let difference := fun z a =>
      chart z (trainLowerRow (afterRows z a) (cubicPhaseSchwartz D t (reached z))) -
        fieldPhase reset.split phase (reset.exchange
          (fieldPhase reset.split phase.symm (chart z (trainLowerRow (beforeRows z a) (incoming z)))))
    let cost := fun z =>
      2 * (36 * (∑ a, wickKernelSq (cubicDerivativeKernel D (-t) (beforeRows z a))) *
          ‖coordL2 (incoming z) + coordL2 (numberAction (incoming z))‖ ^ 2 +
        36 * (∑ a, wickKernelSq (cubicDerivativeKernel D t (afterRows z a))) *
          ‖coordL2 (reached z) + coordL2 (numberAction (reached z))‖ ^ 2)
    (∀ᵐ z ∂releaseMeasure I R,
      chart z (coordL2 (incoming z)) = reset.split.pair (g z) (reset.basis 0) ∧
      (∀ v, chart z (coordL2 (cubicPhaseSchwartz D (-t) v)) =
        fieldPhase reset.split phase.symm (chart z (coordL2 v))) ∧
      (∀ v, chart z (coordL2 (cubicPhaseSchwartz D t v)) =
        fieldPhase reset.split phase (chart z (coordL2 v))) ∧
      chart z (coordL2 (reached z)) = reset.exchange (chart z (coordL2 (before z))) ∧
      (∀ a, chart z (trainLowerRow (afterRows z a) (reached z)) =
        reset.exchange (chart z (trainLowerRow (beforeRows z a) (before z))))) →
    let residual := fun z => read z (WithLp.toLp 2 (difference z))
    (∀ᵐ z ∂releaseMeasure I R, ‖read z‖ ≤ L) →
    AEStronglyMeasurable residual (releaseMeasure I R) →
    (∀ a j, (U.symm (target a)).ofLp j =
      (Real.sqrt ((a.2.2.2.val j : ℝ) + 1) : ℂ) *
        ((∫ z, ⟪releasedCappedKernel V U I a j z, g z⟫_ℂ ∂releaseMeasure I R) -
          ∫ z, ⟪releasedCappedKernel V U I a j z, residual z⟫_ℂ ∂releaseMeasure I R)) →
    (∫⁻ z, ENNReal.ofReal (L ^ 2 * cost z) ∂releaseMeasure I R) ≤ ENNReal.ofReal budget →
    0 ≤ budget →
    (∑ a, ‖S₀ (releasedCappedRemoval V U I (I.released.fourier R true (hg.toLp g)) a -
      target a)‖ ^ 2) ≤
      (‖S₀‖ ^ 2 * V.oldReceipt.cap) * budget := by
  intro D t phase before difference cost hChart residual hReadBound hMeas hPair hIntegral hBudget
  have hFibre : ∀ᵐ z ∂releaseMeasure I R, ‖residual z‖ ^ 2 ≤ L ^ 2 * cost z := by
    filter_upwards [hChart, hReadBound] with z hz hRead
    obtain ⟨hIn, hNeg, hPos, hEx, hPassive⟩ := hz
    have hRows : (∑ a, ‖difference z a‖ ^ 2) ≤ cost z :=
      (resetFinish_trainPrefix_weighted_gradient Γ S β reset (g z) (chart z)
        (incoming z) (reached z) (beforeRows z) (afterRows z)
        hIn hNeg hPos hEx hPassive).2
    calc
      ‖read z (WithLp.toLp 2 (difference z))‖ ^ 2 ≤ (L * ‖WithLp.toLp 2 (difference z)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          (((read z).le_opNorm _).trans (mul_le_mul_of_nonneg_right hRead (norm_nonneg _))) 2
      _ = L ^ 2 * (∑ a, ‖difference z a‖ ^ 2) := by rw [mul_pow, arrayNorm_sq]
      _ ≤ L ^ 2 * cost z := mul_le_mul_of_nonneg_left hRows (sq_nonneg _)
  have hBudget' : (∫⁻ z, ENNReal.ofReal (‖residual z‖ ^ 2) ∂releaseMeasure I R) ≤
      ENNReal.ofReal budget :=
    (lintegral_mono_ae (hFibre.mono fun _ h => ENNReal.ofReal_le_ofReal h)).trans hIntegral
  have hResidual : MemLp residual 2 (releaseMeasure I R) := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hMeas]
    have he (z : ReleaseIndex) : ‖residual z‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (‖residual z‖ ^ 2) := by
      rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
      norm_cast
    simp_rw [ENNReal.toReal_ofNat, he]
    apply ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    exact (hBudget'.trans_lt ENNReal.ofReal_lt_top).ne
  let residualOut := I.released.fourier R true (hResidual.toLp residual)
  have hEq (a : JoinOldRemovalIndex V) :
      releasedCappedRemoval V U I (I.released.fourier R true (hg.toLp g)) a -
        target a =
        releasedCappedRemoval V U I residualOut a := by
    apply U.symm.injective
    rw [map_sub]
    apply PiLp.ext
    intro j
    change
      (U.symm (releasedCappedRemoval V U I (I.released.fourier R true (hg.toLp g)) a)).ofLp j -
        (U.symm (target a)).ofLp j =
        (U.symm (releasedCappedRemoval V U I
          (I.released.fourier R true (hResidual.toLp residual)) a)).ofLp j
    rw [releasedCappedRemoval_section_entry V U I hg a j,
      releasedCappedRemoval_section_entry V U I hResidual a j, hPair a j, mul_sub, sub_sub_cancel]
  have hZero (a : JoinOldRemovalIndex V) : releasedCappedRemoval V U I 0 a = 0 := by
    simp [releasedCappedRemoval, receiptCappedRemovalFromTests]
    rfl
  have hNorm : ‖hResidual.toLp residual‖ ^ 2 ≤ budget := by
    apply (ENNReal.ofReal_le_ofReal_iff hBudget).mp
    rw [ofReal_norm_sq_L2]
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hBudget'
    filter_upwards [hResidual.coeFn_toLp] with z hz
    rw [hz]
  have hRead := releasedCappedRemoval_difference_le V U S₀ I residualOut 0
  simp_rw [hZero, sub_zero] at hRead
  simp only [hEq]
  apply hRead.trans
  change (‖S₀‖ ^ 2 * V.oldReceipt.cap) * ‖I.released.fourier R true (hResidual.toLp residual)‖ ^ 2 ≤ _
  rw [LinearIsometry.norm_map]
  exact mul_le_mul_of_nonneg_left hNorm (by positivity)

end QG.Scalar.Records
