import QG.Scalar.Measurements.Stations.Readout.StationMarkAccess
import QG.Scalar.Measurements.Stations.Recovery.StationJointFlag
import QG.Scalar.Measurements.Stations.Recovery.StationChecked
import QG.Scalar.Measurements.Stations.Recovery.StationBandRead

/-! Marked access through a supplied band decoder on the displaced field. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Spectral QG.Scalar.Records
open QG.Canonical.StationRows QG.Canonical.MarkRead
open private markOther_eq from QG.Scalar.Measurements.Stations.Recovery.StationSurvivorMark
open private markLabColumns_total from QG.Scalar.Measurements.Stations.Readout.StationMarkAccess

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {w : Field x} {N : ℕ} {k : Scale N}
  {L : ℝ} {axis : k.Ports → Bool → Amp} {patch : Fin 5 → Algebra x.H}
  {C₅ : Encoder}

private theorem stationBandMark_aligned {F : Frame w k L axis patch} {P : Apparatus x}
    {Q : Mask} (G : SurvivorMarkFactors F P Q) (R : StationBandRead C₅ k Q)
    (hC : FiveCode C₅) (hQ : Q.card = 3) {D : Channel P.H (Logical k)}
    (hPull : ∀ X, D.pull X = G.input.left.pull (R.split.left.pull X)) :
    InnerReads F P C₅ Q D := by
  let index (m : Missing k Q) (j : Fin k.s) := R.index (stationBandMissing k Q m j)
  have hIndex : Function.Injective index := by
    intro m m' he
    funext p j d
    exact congrFun (congrFun (congrFun (R.index.injective (congrFun he j)) p) 0) d
  intro rest v a hv ha
  let u₀ := G.equipment.pair (G.field.restSplit.pair (stationCountBasis _
    (survivorMarkIndex k Q rest).2) v) a
  have hu₀ : ‖u₀‖ = 1 := by
    rw [pairNorm, pairNorm, (stationCountBasis _).orthonormal.1, hv, ha, one_mul, mul_one]
  refine ⟨fun i m => G.input.pair (survivorNumberCol C₅ Q i m) u₀, ?_, ?_, ?_⟩
  · intro i m
    rw [pairNorm, hu₀, mul_one]
    exact (survivorNumberCol_orthonormal C₅ hC Q hQ).1 (i,m)
  · intro i m n u b
    rw [← G.column n u b, G.input.inner]
    dsimp only [u₀]
    rw [G.equipment.inner, G.field.restSplit.inner, stationBasis_inner, survivorNumberCol_entry,
      survivorColumn_weighted C₅ Q i m (fun d bit => (letterCoeff k.level bit (n d) : ℂ))]
    rw [ite_congr (markOther_eq Q n rest).eq (fun _ => rfl) (fun _ => rfl)]
    split
    · simp only [one_mul]
      ac_rfl
    · simp only [zero_mul, mul_zero]
  · intro i i' m m' X
    have hnorm : ⟪u₀,u₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu₀]; norm_num
    rw [hPull, G.input.first, G.input.inner, hnorm, mul_one, ← R.column, ← R.column,
      R.split.first, R.split.inner, stationBasis_inner]
    by_cases hm : m = m'
    · rw [ite_eq_left (congrArg index hm), ite_eq_left hm, mul_one]
    · rw [ite_eq_right (fun he => hm (hIndex he)), ite_eq_right hm, mul_zero]

theorem stationBandMark (F : Frame w k L axis patch) (P : Apparatus x) (E : Code k C₅)
    (hC : FiveCode C₅) (Q : Mask) (hQ : Q.card = 3) (R : StationBandRead C₅ k Q) :
    ∃ (D : QG.Canonical.MarkRead.Read F P E Q (stationMarkAccess P patch Q))
      (G : SurvivorMarkFactors F P Q),
      ∀ X, D.checked.inner.pull X = G.input.left.pull (R.split.left.pull X) := by
  obtain ⟨G⟩ := survivorMarkFactors_exists F P Q
  obtain ⟨_, ⟨S⟩⟩ := hasSplit (StationCountRegister (Fin k.s → ℕ)) G.residual
  obtain ⟨J, _, hLeft, _, _⟩ := reassociateSplit_exists R.split G.input S
  let I : Iso P.H P.H := LinearIsometry.id
  let C := stationChecked E J I
  have hPull (X : Op (Logical k)) :
      C.inner.pull X = G.input.left.pull (R.split.left.pull X) := by
    change (postChannel (inclusionChannel I) J.left).pull X = _
    rw [postChannel_pull, station_inclusion_pull, ← hLeft]
    apply ContinuousLinearMap.ext
    intro u
    change I.toContinuousLinearMap.adjoint (I (J.left.pull X u)) = J.left.pull X u
    exact adjointIso I _
  have hAccess : Accessible (stationMarkAccess P patch Q) C.inner.pull := by
    intro X
    rw [hPull]
    exact G.selected_access _
  have hProjection : IsStarProjection C.flag := ⟨C.flagProjection.2, C.flagProjection.1⟩
  obtain ⟨flag,hMarginal,hBranch⟩ := stationJointFlag_exists C.code C.flag hProjection
  let joint := postChannel C.inner (postChannel (inclusionChannel C.outer) flag)
  let msg := postChannel joint (stationFlagSplit k.Data).left
  have hjoint (X : Op (Register (k.Data × Bit))) :
      joint.pull X = C.inner.pull (isometry C.outer (flag.pull X)) := by
    simp only [joint, postChannel_pull, station_inclusion_pull]
  refine ⟨{
    checked := C
    innerAligned := stationBandMark_aligned G R hC hQ hPull
    innerAccess := hAccess
    finiteSplit := stationFlagSplit k.Data
    joint := joint
    jointAccess := fun X => by rw [hjoint]; exact hAccess _
    message := msg
    messageMarginal := fun _ => rfl
    sameMessage := fun X => ?_
    flagBranches := fun i X => ?_
  }, G, hPull⟩
  · change joint.pull ((stationFlagSplit k.Data).left.pull X) = C.message X
    rw [hjoint, hMarginal, C.message_eq]
  · let Y : Op C.syndrome := if i = 0 then 1 - C.flag else C.flag
    have hY : (if i = 0 then 1 - C.failure else C.failure) = C.retained.left.pull Y := by
      by_cases hi : i = 0 <;> simp [Y, hi, Checked.failure, Channel.total]
    have hRegroup := C.regroup X Y 1
    simp only [Channel.total, mul_one] at hRegroup
    rw [hjoint, hBranch, hY, hRegroup, C.logical]

theorem stationBandMark_field {F : Frame w k L axis patch} {P : Apparatus x} {Q : Mask}
    (G : SurvivorMarkFactors F P Q) (X : Op (SurvivorNumber k Q)) :
    G.input.left.pull X = P.split.left.pull (G.displaced.left.pull X) := by
  let e := survivorMarkIndex k Q
  have hField (n : k.Ports → ℕ) (u : F.osc.rem.E) :
      G.displaced.pair (stationCountBasis _ (e n).1)
        (G.field.restSplit.pair (stationCountBasis _ (e n).2) u) = F.column n u := by
    rw [G.displacement]
    change (w.W (L • dilate L F.centre)).symm.symm
      (G.field.split.pair (stationCountBasis _ (e n).1)
        (G.field.restSplit.pair (stationCountBasis _ (e n).2) u)) = _
    rw [G.field.column, LinearIsometryEquiv.symm_symm]
    rfl
  have hPair (m : SurvivorMarkRest k Q) (u : F.osc.rem.E) (b : P.equipment.E)
      (q : (SurvivorNumber k Q).E) :
      let v := G.field.restSplit.pair (stationCountBasis _ m) u
      G.input.pair q (G.equipment.pair v b) = P.split.pair (G.displaced.pair q v) b := by
    let v := G.field.restSplit.pair (stationCountBasis _ m) u
    apply DFunLike.congr_fun (onTotal (basisTotal (stationCountBasis _))
      (T := pairWith G.input (G.equipment.pair v b))
      (U := (pairWith P.split b).comp (pairWith G.displaced v)) ?_) q
    intro a
    let n := e.symm (a,m)
    have hn : e n = (a,m) := e.apply_symm_apply (a,m)
    have h := G.column n u b
    change G.input.pair (stationCountBasis _ (e n).1)
      (G.equipment.pair (G.field.restSplit.pair (stationCountBasis _ (e n).2) u) b) = _ at h
    rw [hn] at h
    have h' := hField n u
    rw [hn] at h'
    change G.input.pair (stationCountBasis _ a) (G.equipment.pair v b) =
      P.split.pair (G.displaced.pair (stationCountBasis _ a) v) b
    rw [h, h']
  apply onTotal (markLabColumns_total G)
  rintro ⟨⟨n,u⟩,b⟩
  change G.input.left.pull X (P.split.pair (F.column n u) b) =
    P.split.left.pull (G.displaced.left.pull X) (P.split.pair (F.column n u) b)
  nth_rw 1 [← G.column n u b]
  rw [G.input.first, P.split.first, ← hField n u, G.displaced.first]
  exact hPair (e n).2 u b _

end QG.Scalar.Measurements.Stations
