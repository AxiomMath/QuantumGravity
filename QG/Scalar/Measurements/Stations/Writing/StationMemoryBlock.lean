import QG.Scalar.Measurements.Stations.Recovery.StationReceiverAccess
import QG.Scalar.Measurements.Stations.Recovery.StationSurvivorFactor
import QG.Scalar.Measurements.Stations.Recovery.StationReceiverMemory
import QG.Scalar.BlackHoles.Records.Memory.Algebra

/-! Record slices of the actual memory bicommutant retain the complementary labels. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Scalar.Records
open QG.ScalarModel.Null QG.Canonical.Null QG.Canonical.StationRows QG.Canonical.Stations
open private stationColumns_total from QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeColumns

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {N : ℕ} {k : Scale N} {B : Hilbert}

private def stationMemoryBlock_flag (A : Layout k) (M : Mask) (j : A.Keys) : Prop :=
  ∃ i ∈ M, ∃ r, j.2 = some (i,r)

private abbrev stationMemoryBlock_kept (A : Layout k) (M : Mask) :=
  ({j : A.Ports // A.inMask M j} → ℕ) × ({j : A.Keys // stationMemoryBlock_flag A M j} → Bool)

private abbrev stationMemoryBlock_rest (A : Layout k) (M : Mask) :=
  ({j : A.Ports // ¬ A.inMask M j} → ℕ) × ({j : A.Keys // ¬ stationMemoryBlock_flag A M j} → Bool)

private def stationMemoryBlock_index (A : Layout k) (M : Mask) :
    RegisterIndex A ≃ stationMemoryBlock_kept A M × stationMemoryBlock_rest A M :=
  (Equiv.prodCongr (Equiv.piEquivPiSubtypeProd (A.inMask M) (fun _ => ℕ))
    (Equiv.piEquivPiSubtypeProd (stationMemoryBlock_flag A M) (fun _ => Bool))).trans
    (Equiv.prodProdProdComm _ _ _ _)

private def stationMemoryBlock_trim (A : Layout k) (M : Mask) (p : RegisterIndex A) :
    RegisterIndex A :=
  (receiverTruncate A M p.1, receiverFlags A M p.2)

private def stationMemoryBlock_base (A : Layout k) (M : Mask) : stationMemoryBlock_rest A M :=
  (fun _ => 0, fun _ => true)

private theorem stationMemoryBlock_trim_index (A : Layout k) (M : Mask) (p : RegisterIndex A) :
    stationMemoryBlock_index A M (stationMemoryBlock_trim A M p) =
      ((stationMemoryBlock_index A M p).1, stationMemoryBlock_base A M) := by
  apply Prod.ext
  · apply Prod.ext
    · exact funext fun j => ite_eq_left j.property
    · exact funext fun j => ite_eq_left j.property
  · apply Prod.ext
    · exact funext fun j => ite_eq_right j.property
    · exact funext fun j => ite_eq_right j.property

private theorem stationMemoryBlock_rest_eq (A : Layout k) (M : Mask)
    (a b : A.Ports → ℕ) (y z : A.Keys → Bool) :
    (stationMemoryBlock_index A M (a,y)).2 = (stationMemoryBlock_index A M (b,z)).2 ↔
      receiverUntouched A M a b y z := by
  change ((fun j : {j : A.Ports // ¬ A.inMask M j} => a j.val),
          (fun j : {j : A.Keys // ¬ stationMemoryBlock_flag A M j} => y j.val)) =
      ((fun j : {j : A.Ports // ¬ A.inMask M j} => b j.val),
          (fun j : {j : A.Keys // ¬ stationMemoryBlock_flag A M j} => z j.val)) ↔ _
  rw [Prod.ext_iff]
  constructor
  · rintro ⟨hn,hf⟩
    exact ⟨fun j hj => congrFun hn ⟨j,hj⟩,
      fun j hj => congrFun hf ⟨j,fun ⟨i,hi,r,hr⟩ => hj i hi r hr⟩⟩
  · rintro ⟨hn,hf⟩
    exact ⟨funext fun j => hn j.val j.property,
      funext fun j => hf j.val (fun i hi r hr => j.property ⟨i,hi,r,hr⟩)⟩

private theorem stationMemoryBlock_entry (A : Layout k) (M : Mask)
    {T : Columns B (RegisterIndex A)} (F : StationColumnFactor T (stationMemoryBlock_index A M))
    (Y : Op (StationCountRegister (stationMemoryBlock_kept A M)))
    (a b : A.Ports → ℕ) (y z : A.Keys → Bool) (u v : T.rem.E) :
    ⟪T.V (a,y) u, F.split.left.pull Y (T.V (b,z) v)⟫_ℂ =
      if receiverUntouched A M a b y z then
        ⟪stationCountBasis _ (stationMemoryBlock_index A M (a,y)).1,
          Y (stationCountBasis _ (stationMemoryBlock_index A M (b,z)).1)⟫_ℂ * ⟪u,v⟫_ℂ
      else 0 := by
  rw [← F.column (a,y) u, ← F.column (b,z) v, F.split.first,
    F.split.inner, F.restSplit.inner, stationBasis_inner]
  rw [ite_congr (stationMemoryBlock_rest_eq A M a b y z).eq (fun _ => rfl) (fun _ => rfl)]
  by_cases h : receiverUntouched A M a b y z
  · rw [ite_eq_left h, ite_eq_left h, one_mul]
  · rw [ite_eq_right h, ite_eq_right h, zero_mul, mul_zero]

private theorem stationMemoryBlock_factor (A : Layout k) (M : Mask)
    {T : Columns B (RegisterIndex A)} (F : StationColumnFactor T (stationMemoryBlock_index A M))
    (u₀ : T.rem.E) (h₀ : ‖u₀‖ = 1) (Y : Op B)
    (f : RegisterIndex A → RegisterIndex A → ℂ)
    (hY : ∀ a b y z u v, ⟪T.V (a,y) u, Y (T.V (b,z) v)⟫_ℂ =
      if receiverUntouched A M a b y z then
        f (stationMemoryBlock_trim A M (a,y)) (stationMemoryBlock_trim A M (b,z)) * ⟪u,v⟫_ℂ
      else 0) :
    ∃ W, F.split.left.pull W = Y := by
  let e := stationMemoryBlock_index A M
  let trim := stationMemoryBlock_trim A M
  let w₀ := F.restSplit.pair (stationCountBasis _ (stationMemoryBlock_base A M)) u₀
  let W := sandwich (pairWith F.split w₀) Y
  have hTrim (p : RegisterIndex A) :
      e (trim p) = ((e p).1,stationMemoryBlock_base A M) :=
    stationMemoryBlock_trim_index A M p
  have hIdem (p : RegisterIndex A) : trim (trim p) = trim p := by
    apply e.injective
    rw [hTrim, hTrim]
  have hPair (p : RegisterIndex A) :
      pairWith F.split w₀ (stationCountBasis _ (e p).1) = T.V (trim p) u₀ := by
    rw [← F.column (trim p) u₀]
    change F.split.pair (stationCountBasis _ (e p).1) w₀ =
      F.split.pair (stationCountBasis _ (e (trim p)).1)
        (F.restSplit.pair (stationCountBasis _ (e (trim p)).2) u₀)
    rw [hTrim]
  have hW (p q : RegisterIndex A) :
      ⟪stationCountBasis _ (e p).1, W (stationCountBasis _ (e q).1)⟫_ℂ =
        f (trim p) (trim q) := by
    change ⟪stationCountBasis _ (e p).1,
      (pairWith F.split w₀).adjoint (Y (pairWith F.split w₀ (stationCountBasis _ (e q).1)))⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right, hPair, hPair]
    have hEq : (e (trim p)).2 = (e (trim q)).2 := by rw [hTrim, hTrim]
    have hn := (stationMemoryBlock_rest_eq A M (trim p).1 (trim q).1 (trim p).2 (trim q).2).mp hEq
    have h := hY (trim p).1 (trim q).1 (trim p).2 (trim q).2 u₀ u₀
    rw [ite_eq_left hn, inner_self_eq_norm_sq_to_K, h₀] at h
    change ⟪T.V (trim p) u₀, Y (T.V (trim q) u₀)⟫_ℂ =
      f (trim (trim p)) (trim (trim q)) * ((1 : ℝ) : ℂ)^2 at h
    simpa only [Complex.ofReal_one, one_pow, mul_one, hIdem] using h
  refine ⟨W, onTotal (stationColumns_total T) ?_⟩
  rintro ⟨⟨b,z⟩,v⟩
  apply eqByTotal (stationColumns_total T)
  rintro ⟨⟨a,y⟩,u⟩
  change ⟪T.V (a,y) u, F.split.left.pull W (T.V (b,z) v)⟫_ℂ = ⟪T.V (a,y) u,Y (T.V (b,z) v)⟫_ℂ
  rw [stationMemoryBlock_entry A M F W, hY, hW (a,y) (b,z)]

private theorem stationMemoryBlock_generated {H K : Hilbert}
    (L : Op H → Op K) (hL : ∀ Y, L Y.adjoint = (L Y).adjoint)
    {M : Algebra K} {X : Op K} (hX : X ∈ generated M)
    (h : ∀ Y, L Y ∈ commutant M) (Y : Op H) : Commute X (L Y) := by
  apply hX
  rintro Z (hZ | ⟨Z,hZ,rfl⟩)
  · exact h Y _ hZ
  · have hc := h Y.adjoint Z hZ
    rw [hL] at hc
    exact hc.star_right

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : QG.Canonical.Background x} {χ : Test} {b C L : ℝ} {ℋ : Harmonics}
  {P : Prior e χ b ℋ} {A : Slots P k} {T : PilotPlan w P N L C}

private theorem stationMemoryBlock_commute (D : Reader w S A T) (r : ↥T.records)
    (X : Op D.output) (Y : Op D.lab.equipment) (h : Commute X (D.record.right.pull Y)) :
    Commute (D.blockRead X r) Y := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  change ⟪u,D.blockRead X r (Y v)⟫_ℂ = ⟪u,Y (D.blockRead X r v)⟫_ℂ
  calc
    _ = ⟪D.record.pair (ket r) u, X (D.record.right.pull Y (D.record.pair (ket r) v))⟫_ℂ := by
      rw [D.blockSpec, D.record.second]
    _ = ⟪D.record.pair (ket r) u, D.record.right.pull Y (X (D.record.pair (ket r) v))⟫_ℂ :=
      congrArg (fun t => ⟪D.record.pair (ket r) u,t⟫_ℂ)
        (DFunLike.congr_fun h.eq (D.record.pair (ket r) v))
    _ = _ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← pullAdjoint, D.record.second, ← D.blockSpec,
        ContinuousLinearMap.adjoint_inner_left]

theorem stationMemoryBlock (D : Reader w S A T) (M : Mask)
    (r : ↥T.records) (X : Op D.output) (hX : X ∈ memoryAlgebra D M)
    (u₀ : D.ports.rem.E) (hu₀ : ‖u₀‖ = 1) :
    ∃ f : RegisterIndex A.layout → RegisterIndex A.layout → ℂ, ∀ a b y z u v,
      ⟪D.ports.V (a,y) u, D.blockRead X r (D.ports.V (b,z) v)⟫_ℂ =
        if receiverUntouched A.layout M a b y z then
          f (receiverTruncate A.layout M a, receiverFlags A.layout M y)
            (receiverTruncate A.layout M b, receiverFlags A.layout M z) * ⟪u,v⟫_ℂ
        else 0 := by
  let e := stationMemoryBlock_index A.layout M
  obtain ⟨F⟩ := stationColumnFactor_exists D.ports e
  let W (Y : Op F.rest) := D.record.right.pull (F.split.right.pull Y)
  have hAdj (Y : Op F.rest) : W Y.adjoint = (W Y).adjoint := by
    dsimp only [W]
    rw [pullAdjoint, pullAdjoint]
  have hComm (Y : Op F.rest) : Commute X (W Y) := by
    unfold memoryAlgebra at hX
    apply stationMemoryBlock_generated W hAdj hX
    intro Z
    rintro _ (⟨r',rfl⟩ | ⟨Y,hY,rfl⟩)
    · exact (split_commute D.record _ _).symm
    · obtain ⟨f,hf⟩ := hY
      have hForm (a b : A.layout.Ports → ℕ) (y z : A.layout.Keys → Bool) (u v : D.ports.rem.E) :
          ⟪D.ports.V (a,y) u, Y (D.ports.V (b,z) v)⟫_ℂ =
            if receiverUntouched A.layout M a b y z then
              f (stationMemoryBlock_trim A.layout M (a,y)) (stationMemoryBlock_trim A.layout M (b,z)) *
                ⟪u,v⟫_ℂ
            else 0 := by
        by_cases h : receiverUntouched A.layout M a b y z
        · rw [ite_eq_left h, hf]
          unfold receiverUntouched at h
          rw [ite_eq_left h]
          congr 1
        · rw [ite_eq_right h, hf]
          unfold receiverUntouched at h
          rw [ite_eq_right h]
      obtain ⟨V,rfl⟩ := stationMemoryBlock_factor A.layout M F u₀ hu₀ Y f hForm
      exact receiverSplit_right_commute D.record (split_commute F.split V Z).symm
  let w₀ := F.restSplit.pair (stationCountBasis _ (stationMemoryBlock_base A.layout M)) u₀
  have hw₀ : ‖w₀‖ = 1 := by
    rw [show ‖w₀‖ = ‖F.restSplit.pair (stationCountBasis _ (stationMemoryBlock_base A.layout M)) u₀‖
      from rfl, pairNorm, (stationCountBasis _).orthonormal.1, hu₀, one_mul]
  let Z := sandwich (pairWith F.split w₀) (D.blockRead X r)
  have hBlock : F.split.left.pull Z = D.blockRead X r :=
    left_of_commute F.split w₀ hw₀ _ (fun Y => stationMemoryBlock_commute D r X _ (hComm Y))
  let f (p q : RegisterIndex A.layout) :=
    ⟪stationCountBasis _ (e p).1, Z (stationCountBasis _ (e q).1)⟫_ℂ
  refine ⟨f, fun a b y z u v => ?_⟩
  rw [← hBlock, stationMemoryBlock_entry A.layout M F Z]
  have hTrim (p : RegisterIndex A.layout) :
      e (stationMemoryBlock_trim A.layout M p) = ((e p).1,stationMemoryBlock_base A.layout M) :=
    stationMemoryBlock_trim_index A.layout M p
  change _ = if receiverUntouched A.layout M a b y z then
    f (stationMemoryBlock_trim A.layout M (a,y)) (stationMemoryBlock_trim A.layout M (b,z)) *
      ⟪u,v⟫_ℂ else 0
  simp only [f, hTrim]
  rfl

end QG.Scalar.Measurements.Stations
