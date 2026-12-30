import QG.Scalar.Measurements.Stations.Pulses.StationPredictionWriterFold
import QG.Scalar.Measurements.Stations.Pulses.StationPredictionPath

/-! The reader stock has zero occupation on the very same prediction path
and the full written state is retained during regrouping. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Boson QG.Recognition QG.Witness
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.ScalarModel.Stations (Record)
open private pair_left_total from QG.Scalar.BlackHoles.Records.Memory.Triangle
open private changeNumber_other from QG.Scalar.Laboratory.Controls.LabOpeningLocality

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x}
  {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
  {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
  {C₅ : Encoder} {L C : ℝ}
variable {A : Slots P k} {E : Code k C₅} {θ : P.box} {T : PilotPlan w P N L C}
  {D : Reader w S A T} {W : Writer w S P A E θ L C}

private theorem stationPredictionRegroup_field (K : PredictedBatteryPath D W) (B : Op x.H) :
    K.reader.left.pull (D.lab.split.left.pull B) = K.incoming.left.pull (W.lab.split.left.pull B) := by
  apply onTotal (pair_left_total (pairTotal W.lab.split) K.incoming)
  rintro ⟨⟨a,u⟩,v⟩
  change K.reader.left.pull (D.lab.split.left.pull B) (K.incoming.pair (W.lab.split.pair a u) v) =
    K.incoming.left.pull (W.lab.split.left.pull B) (K.incoming.pair (W.lab.split.pair a u) v)
  conv_lhs => rw [K.regroup, K.reader.first, D.lab.split.first, ← K.regroup]
  rw [K.incoming.first, W.lab.split.first]

private theorem stationPredictionRegroup_equipment (K : PredictedBatteryPath D W)
    (B : Op D.lab.equipment) :
    K.reader.left.pull (D.lab.split.right.pull B) = K.incoming.right.pull B := by
  apply onTotal (pair_left_total (pairTotal W.lab.split) K.incoming)
  rintro ⟨⟨a,u⟩,v⟩
  change K.reader.left.pull (D.lab.split.right.pull B) (K.incoming.pair (W.lab.split.pair a u) v) =
    K.incoming.right.pull B (K.incoming.pair (W.lab.split.pair a u) v)
  conv_lhs => rw [K.regroup, K.reader.first, D.lab.split.second, ← K.regroup]
  rw [K.incoming.second]

private theorem stationPredictionReaderStock_occupation (K : PredictedBatteryPath D W) :
    (∀ i : A.layout.Ports, stationColumnProjection D.ports {a | a.1 i ≤ 0} K.stock = K.stock) ∧
    (∀ j : AxisIndex A.layout.Ports, ⟪K.stock, stationBoundedQuadrature D.ports 0 j K.stock⟫_ℂ = 0) ∧
    ∀ j l : AxisIndex A.layout.Ports,
      (⟪stationBoundedQuadrature D.ports 0 j K.stock,stationBoundedQuadrature D.ports 0 l K.stock⟫_ℂ).re =
        if j = l then 1 else 0 := by
  obtain ⟨z,hz,hRead⟩ := D.flagStockStart
  let v := D.flagIncoming.column 0 z
  let y : D.flagIncoming.idle.E := z
  let R := D.ports
  let rem := D.flagIncoming.embed y
  let n (i : A.layout.Ports) := changeNumber 0 i 1
  let q (j : AxisIndex A.layout.Ports) :=
    (if j.2 then Complex.I else (1 : ℂ)) • R.V (n j.1, fun _ => true) rem
  let B := stationBoundedQuadrature R 0
  have hReads (X : Op D.lab.equipment) : ev K.stock X = ev v X :=
    (K.stockRead X).symm.trans (hRead X)
  have hB (j : AxisIndex A.layout.Ports) : B j v = q j := by
    change stationBoundedQuadrature R 0 j (R.V (0, fun _ => true) rem) = _
    rw [stationBoundedQuadrature_apply]
    rcases j with ⟨j,_|_⟩ <;> simp [q, n]
  have hUnit : ⟪rem,rem⟫_ℂ = 1 := by
    rw [D.flagIncoming.embed.inner_map_map, inner_self_eq_norm_sq_to_K, hz, RCLike.ofReal_one, one_pow]
  have hn (i : A.layout.Ports) : n i i = 1 := by simp [n, changeNumber]
  have hn0 (i j : A.layout.Ports) (h : j ≠ i) : n i j = 0 := by
    exact changeNumber_other 0 1 h
  have hOther (j : AxisIndex A.layout.Ports) : ⟪v,q j⟫_ℂ = 0 := by
    unfold q
    rw [inner_smul_right]
    change _ * ⟪R.V (0,fun _ => true) rem,R.V (n j.1,fun _ => true) rem⟫_ℂ = 0
    rw [R.orthogonal _ _ (fun he => by
      have hh := congrArg (fun a : StationRows.RegisterIndex A.layout => a.1 j.1) he
      simp [hn] at hh), mul_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    let Q := stationColumnProjection R {a | a.1 i ≤ 0}
    let Z := Q - 1
    have hQ : Q v = v := by
      change stationColumnProjection R _ (R.V (0,fun _ => true) rem) = _
      rw [stationColumnProjection_apply]
      simp [v, R, rem, y, FlagStock.Incoming.column]
    have hZ : Z v = 0 := by change Q v - v = 0; rw [hQ, sub_self]
    have h := hReads (Z.adjoint.comp Z)
    change ⟪K.stock,Z.adjoint (Z K.stock)⟫_ℂ = ⟪v,Z.adjoint (Z v)⟫_ℂ at h
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      hZ, inner_zero_left] at h
    exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℂ)).mp h)
  · intro j
    have h := hReads (B j)
    change ⟪K.stock,B j K.stock⟫_ℂ = ⟪v,B j v⟫_ℂ at h
    rw [hB, hOther] at h
    exact h
  · intro j l
    have h := hReads ((B j).adjoint.comp (B l))
    change ⟪K.stock,(B j).adjoint (B l K.stock)⟫_ℂ = ⟪v,(B j).adjoint (B l v)⟫_ℂ at h
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right, hB, hB] at h
    rw [show (⟪B j K.stock, B l K.stock⟫_ℂ).re = (⟪q j,q l⟫_ℂ).re from congrArg Complex.re h]
    rcases j with ⟨j,s⟩
    rcases l with ⟨l,t⟩
    by_cases hj : j = l
    · subst l
      unfold q
      rw [inner_smul_left, inner_smul_right, (R.V _).inner_map_map, hUnit]
      cases s <;> cases t <;> norm_num [Complex.mul_re]
    · have he : (n j, (fun _ : A.layout.Keys => true)) ≠ (n l, (fun _ : A.layout.Keys => true)) := by
        intro he
        have hval : n j j = n l j := congrFun (Prod.mk.inj he).1 j
        rw [show n j j = 1 from hn j, show n l j = 0 from hn0 l j hj] at hval
        contradiction
      simp only [q, inner_smul_left, inner_smul_right, R.orthogonal _ _ he, mul_zero,
        Complex.zero_re, Prod.mk.injEq, hj, false_and, ite_false]

def stationReaderPrefixOrbit (K : PredictedBatteryPath D W) (f : Amp) (t : ℝ) : Op K.joint :=
  K.reader.left.pull (stationPrefixOrbit D.lab f t)

def stationReaderPrefixEquipment (K : PredictedBatteryPath D W) (j : AxisIndex A.layout.Ports) :
    Op K.joint :=
  K.reader.left.pull (D.lab.split.right.pull (stationBoundedQuadrature D.ports 0 j))

def stationReaderPrefixCut (K : PredictedBatteryPath D W) (i : A.layout.Ports) : Op K.joint :=
  K.reader.left.pull (D.lab.split.right.pull (stationColumnProjection D.ports {a | a.1 i ≤ 0}))

theorem stationPredictionReaderStock (K : PredictedBatteryPath D W) (F : Sectors x.H)
    (hF : x.F = F.fock c.hbar) (hL : 0 < L) (v : k.Message.E) (hv : ‖v‖ = 1) :
    Nonempty (StationPrefixMoments (stationReaderPrefixOrbit K) (stationReaderPrefixEquipment K)
      Set.univ (K.initial D W v) (stationPredictionWriterCovariance W) 1) ∧
      ∀ i, stationReaderPrefixCut K i (K.initial D W v) = K.initial D W v := by
  obtain ⟨M⟩ := stationPredictionWriterFold W F hF hL v hv
  obtain ⟨hc,hz,hcov⟩ := stationPredictionReaderStock_occupation K
  let u := stationPredictionWritten W v
  let e := K.stock
  let B := stationBoundedQuadrature D.ports 0
  have he : ⟪e,e⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, K.stockNorm, RCLike.ofReal_one, one_pow]
  have hu : ‖u‖ = 1 := by
    have aux (l : List (Fin k.s)) (z : W.lab.H.E) :
        ‖l.foldl (fun z j => stationPrefixReturned (W.returned j) (W.sharp j) z) z‖ = ‖z‖ := by
      induction l generalizing z with
      | nil => rfl
      | cons j l ih => rw [List.foldl_cons, ih, LinearIsometryEquiv.norm_map]
    have h := aux (List.ofFn fun j : Fin k.s => j) (W.lab.split.pair x.o (W.encoded v))
    unfold u stationPredictionWritten
    rw [List.ofFn_comp' (fun j : Fin k.s => j)
      (fun j => pullOp (W.returned j).identify (unitaryOp (W.sharp j))), List.foldl_map]
    change ‖(List.ofFn fun j : Fin k.s => j).foldl
      (fun z j => stationPrefixReturned (W.returned j) (W.sharp j) z)
      (W.lab.split.pair x.o (W.encoded v))‖ = 1
    rw [h, pairNorm, W.encoded.norm_map, hv, QG.Cutoffs.vacuumNorm x.D, mul_one]
  have hui : ⟪u,u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu, RCLike.ofReal_one, one_pow]
  have hStart : K.initial D W v = K.incoming.pair u e := rfl
  have hB (j : AxisIndex A.layout.Ports) : stationReaderPrefixEquipment K j (K.initial D W v) =
      K.incoming.pair u (B j e) := by
    rw [stationReaderPrefixEquipment, stationPredictionRegroup_equipment, hStart, K.incoming.second]
  refine ⟨⟨⟨fun f => K.incoming.pair (M.field f) e, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩, ?_⟩
  · intro f hf
    let V := pairWith K.incoming e
    have h := (V.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (M.derivative f hf)
    change HasDerivAt (fun t => V (stationPrefixOrbit W.lab f t u)) (V (Complex.I • M.field f)) 0 at h
    rw [map_smul] at h
    apply h.congr_of_eventuallyEq
    apply Filter.Eventually.of_forall
    intro t
    change K.reader.left.pull (stationPrefixOrbit D.lab f t) (K.initial D W v) =
      V (stationPrefixOrbit W.lab f t u)
    rw [stationPrefixOrbit_op, stationPredictionRegroup_field, hStart,
      K.incoming.first, stationPrefixOrbit_op]
    rfl
  · intro f hf
    rw [hStart, K.incoming.inner, M.centered f hf, zero_mul]
  · intro f g hf hg
    rw [K.incoming.inner, he, mul_one, M.covariance f g hf hg]
  · intro j _
    rw [hB, hStart, K.incoming.inner, hz j, mul_zero]
  · intro f j hf _
    rw [hB, K.incoming.inner, hz j, mul_zero, Complex.zero_re]
  · intro j l _ _
    rw [hB, hB, K.incoming.inner, hui, one_mul, hcov j l]
    by_cases h : j = l <;> simp [h]
  · intro i
    rw [stationReaderPrefixCut, stationPredictionRegroup_equipment, hStart, K.incoming.second, hc i]

end QG.Scalar.Measurements.Stations
