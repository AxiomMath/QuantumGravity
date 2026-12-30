import QG.Scalar.Measurements.Stations.Writing.StationMemoryBlock

/-! Band labels for the full number-and-flag factor of masked memory. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Scalar.Records
open QG.ScalarModel.Null QG.Canonical.Null QG.Canonical.StationRows QG.Canonical.Stations
open private stationMemoryBlock_flag stationMemoryBlock_kept stationMemoryBlock_rest
  stationMemoryBlock_index stationMemoryBlock_trim stationMemoryBlock_base
  stationMemoryBlock_trim_index stationMemoryBlock_rest_eq
  from QG.Scalar.Measurements.Stations.Writing.StationMemoryBlock
open private stationColumns_total from QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeColumns

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {N : ℕ} {k : Scale N}

abbrev StationPairLabel (A : Layout k) (Q : Mask) :=
  (((Fin A.rows × Fin k.cols) × ↥Q) → ℕ) × (↥Q × Fin A.rows → Bool)

def stationPairPart (A : Layout k) (Q : Mask) (x : RegisterIndex A) (j : Fin k.s) : StationPairLabel A Q :=
  (fun p => x.1 (p.1,j,p.2.val),fun p => x.2 (j,some (p.1.val,p.2)))

abbrev StationPairRest (A : Layout k) (Q : Mask) :=
  stationMemoryBlock_rest A Q

private def stationPairPort (A : Layout k) (Q : Mask) :
    (Fin k.s × ((Fin A.rows × Fin k.cols) × ↥Q)) ≃ {p : A.Ports // A.inMask Q p} where
  toFun p := ⟨(p.2.1,p.1,p.2.2.val),p.2.2.property⟩
  invFun p := (p.val.2.1,p.val.1,⟨p.val.2.2,p.property⟩)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private def stationPairFlag (A : Layout k) (Q : Mask) :
    (Fin k.s × (↥Q × Fin A.rows)) ≃ {p : A.Keys // stationMemoryBlock_flag A Q p} :=
  Equiv.ofBijective (fun p => ⟨(p.1,some (p.2.1.val,p.2.2)),p.2.1.val,p.2.1.property,p.2.2,rfl⟩)
    ⟨by
      intro p q h
      have hv := congrArg Subtype.val h
      have hflag := Option.some.inj (congrArg Prod.snd hv)
      exact Prod.ext (congrArg (fun v : A.Keys => v.1) hv)
        (Prod.ext (Subtype.ext (congrArg Prod.fst hflag))
          (congrArg (fun v : Fin 5 × Fin A.rows => v.2) hflag)), by
      rintro ⟨⟨j,flag⟩,hf⟩
      obtain ⟨i,hi,r,he⟩ := hf
      exact ⟨(j,⟨i,hi⟩,r),Subtype.ext (Prod.ext rfl he.symm)⟩⟩

private def stationPairKept (A : Layout k) (Q : Mask) :
    stationMemoryBlock_kept A Q ≃ (Fin k.s → StationPairLabel A Q) :=
  (Equiv.prodCongr
    ((Equiv.piCongrLeft' (fun _ => ℕ) (stationPairPort A Q).symm).trans (Equiv.curry _ _ _))
    ((Equiv.piCongrLeft' (fun _ => Bool) (stationPairFlag A Q).symm).trans
      (Equiv.curry _ _ _))).trans
    { toFun := fun p j => (p.1 j,p.2 j)
      invFun := fun p => (fun j => (p j).1,fun j => (p j).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def stationPairIndex (A : Layout k) (Q : Mask) :
    RegisterIndex A ≃ (Fin k.s → StationPairLabel A Q) × StationPairRest A Q :=
  (stationMemoryBlock_index A Q).trans (Equiv.prodCongr (stationPairKept A Q) (Equiv.refl _))

theorem stationPairIndex_part (A : Layout k) (Q : Mask) (x : RegisterIndex A) :
    (stationPairIndex A Q x).1 = stationPairPart A Q x := rfl

theorem stationPairIndex_rest (A : Layout k) (Q : Mask) (a b : A.Ports → ℕ) (y z : A.Keys → Bool) :
    (stationPairIndex A Q (a,y)).2 = (stationPairIndex A Q (b,z)).2 ↔ receiverUntouched A Q a b y z :=
  stationMemoryBlock_rest_eq A Q a b y z

private theorem stationPairIndex_trim (A : Layout k) (Q : Mask) (p : RegisterIndex A) :
    stationPairIndex A Q (stationMemoryBlock_trim A Q p) =
      ((stationPairIndex A Q p).1,stationMemoryBlock_base A Q) := by
  change (Equiv.prodCongr (stationPairKept A Q) (Equiv.refl _))
    (stationMemoryBlock_index A Q (stationMemoryBlock_trim A Q p)) = _
  rw [stationMemoryBlock_trim_index]
  rfl

private theorem stationPairPart_trim (A : Layout k) (Q M : Mask) (hs : Q ⊆ M) (p : RegisterIndex A) :
    stationPairPart A Q (stationMemoryBlock_trim A M p) = stationPairPart A Q p := by
  funext j
  apply Prod.ext
  · exact funext fun i => ite_eq_left (hs i.2.property)
  · exact funext fun i => ite_eq_left ⟨i.1.val,hs i.1.property,i.2,rfl⟩

private theorem stationPairUntouched_trim (A : Layout k) (Q M : Mask) (hs : Q ⊆ M)
    (a b : A.Ports → ℕ) (y z : A.Keys → Bool) :
    receiverUntouched A Q a b y z ↔ receiverUntouched A M a b y z ∧
      receiverUntouched A Q (receiverTruncate A M a) (receiverTruncate A M b)
        (receiverFlags A M y) (receiverFlags A M z) := by
  constructor
  · intro hQ
    refine ⟨⟨fun i hi => hQ.1 i (fun h => hi (hs h)),
      fun j hj => hQ.2 j (fun i hi r => hj i (hs hi) r)⟩, ?_⟩
    constructor
    · intro i hi
      by_cases h : A.inMask M i
      · simpa only [receiverTruncate, ite_eq_left h] using hQ.1 i hi
      · simp only [receiverTruncate, ite_eq_right h]
    · intro j hj
      by_cases h : ∃ i ∈ M, ∃ r, j.2 = some (i,r)
      · simpa only [receiverFlags, ite_eq_left h] using hQ.2 j hj
      · simp only [receiverFlags, ite_eq_right h]
  · rintro ⟨hM,hTrim⟩
    constructor
    · intro i hi
      by_cases h : A.inMask M i
      · simpa only [receiverTruncate, ite_eq_left h] using hTrim.1 i hi
      · exact hM.1 i h
    · intro j hj
      by_cases h : ∃ i ∈ M, ∃ r, j.2 = some (i,r)
      · simpa only [receiverFlags, ite_eq_left h] using hTrim.2 j hj
      · exact hM.2 j (fun i hi r he => h ⟨i,hi,r,he⟩)

private theorem stationPairIndex_entry (A : Layout k) (Q : Mask)
    {H : Hilbert} {V : Columns H (RegisterIndex A)}
    (F : StationColumnFactor V (stationPairIndex A Q))
    (Z : Op (StationCountRegister (Fin k.s → StationPairLabel A Q)))
    (a b : A.Ports → ℕ) (y z : A.Keys → Bool) (u v : V.rem.E) :
    ⟪V.V (a,y) u, F.split.left.pull Z (V.V (b,z) v)⟫_ℂ =
      if receiverUntouched A Q a b y z then
        ⟪stationCountBasis _ (stationPairPart A Q (a,y)),
          Z (stationCountBasis _ (stationPairPart A Q (b,z)))⟫_ℂ * ⟪u,v⟫_ℂ
      else 0 := by
  rw [← F.column (a,y) u, ← F.column (b,z) v, F.split.first,
    F.split.inner, F.restSplit.inner, stationBasis_inner, stationPairIndex_part, stationPairIndex_part]
  by_cases h : receiverUntouched A Q a b y z
  · rw [ite_eq_left h, ite_eq_left ((stationPairIndex_rest A Q a b y z).mpr h), one_mul]
  · rw [ite_eq_right h, ite_eq_right (fun he => h ((stationPairIndex_rest A Q a b y z).mp he)),
      zero_mul, mul_zero]

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : QG.Canonical.Background x} {χ : Test} {b C L : ℝ} {ℋ : Harmonics}
  {P : Prior e χ b ℋ} {U : Slots P k} {T : PilotPlan w P N L C}

theorem stationPairBlock (D : Reader w S U T) (Q : Mask)
    (F : StationColumnFactor D.ports (stationPairIndex U.layout Q))
    (u : D.ports.rem.E) (hu : ‖u‖ = 1) (r : ↥T.records) (X : Op D.output)
    (hX : X ∈ memoryAlgebra D Q) :
    ∃ Z, F.split.left.pull Z = D.blockRead X r := by
  obtain ⟨f,hf⟩ := stationMemoryBlock D Q r X hX u hu
  let A := U.layout
  let trim := stationMemoryBlock_trim A Q
  let rest := F.restSplit.pair (stationCountBasis _ (stationMemoryBlock_base A Q)) u
  let Z := sandwich (pairWith F.split rest) (D.blockRead X r)
  have hTrim (p : RegisterIndex A) : trim (trim p) = trim p := by
    apply (stationPairIndex A Q).injective
    rw [stationPairIndex_trim, stationPairIndex_trim]
  have hPair (p : RegisterIndex A) :
      pairWith F.split rest (stationCountBasis _ (stationPairPart A Q p)) =
        D.ports.V (trim p) u := by
    rw [← F.column (trim p) u]
    change F.split.pair (stationCountBasis _ (stationPairPart A Q p)) rest = _
    rw [stationPairIndex_trim, ← stationPairIndex_part]
  have hZ (p q : RegisterIndex A) :
      ⟪stationCountBasis _ (stationPairPart A Q p), Z (stationCountBasis _ (stationPairPart A Q q))⟫_ℂ =
        f (trim p) (trim q) := by
    rw [show Z = sandwich (pairWith F.split rest) (D.blockRead X r) from rfl,
      sandwichEntry, hPair, hPair]
    have he : receiverUntouched A Q (trim p).1 (trim q).1 (trim p).2 (trim q).2 :=
      (stationPairIndex_rest A Q _ _ _ _).mp (by rw [stationPairIndex_trim, stationPairIndex_trim])
    have hUnit : ⟪u,u⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hu]
    have h := hf (trim p).1 (trim q).1 (trim p).2 (trim q).2 u u
    rw [ite_eq_left he, hUnit, mul_one] at h
    change _ = f (trim (trim p)) (trim (trim q)) at h
    simpa only [hTrim] using h
  refine ⟨Z, onTotal (stationColumns_total D.ports) ?_⟩
  rintro ⟨⟨b,z⟩,v⟩
  apply eqByTotal (stationColumns_total D.ports)
  rintro ⟨⟨a,y⟩,q⟩
  change ⟪D.ports.V (a,y) q, F.split.left.pull Z (D.ports.V (b,z) v)⟫_ℂ =
    ⟪D.ports.V (a,y) q, D.blockRead X r (D.ports.V (b,z) v)⟫_ℂ
  rw [stationPairIndex_entry A Q F Z, hf, hZ (a,y) (b,z)]
  rfl

theorem stationPairIn (D : Reader w S U T) (Q M : Mask) (hs : Q ⊆ M)
    (F : StationColumnFactor D.ports (stationPairIndex U.layout Q))
    (Z : Op (StationCountRegister (Fin k.s → StationPairLabel U.layout Q))) :
    D.record.right.pull (F.split.left.pull Z) ∈ memoryAlgebra D M := by
  let A := U.layout
  let f (p q : RegisterIndex A) :=
    if receiverUntouched A Q p.1 q.1 p.2 q.2 then
      ⟪stationCountBasis _ (stationPairPart A Q p), Z (stationCountBasis _ (stationPairPart A Q q))⟫_ℂ
    else 0
  refine fun Y hY => (hY _ (Or.inl (Or.inr ⟨_,⟨f,?_⟩,rfl⟩))).symm
  intro a b y z u v
  change _ = if (∀ i, ¬A.inMask M i → a i = b i) ∧
      (∀ j : A.Keys, (∀ i ∈ M, ∀ r, j.2 ≠ some (i,r)) → y j = z j) then
    f (stationMemoryBlock_trim A M (a,y)) (stationMemoryBlock_trim A M (b,z)) * ⟪u,v⟫_ℂ else 0
  rw [stationPairIndex_entry A Q F Z, (stationPairUntouched_trim A Q M hs a b y z).eq]
  dsimp only [f]
  rw [stationPairPart_trim A Q M hs, stationPairPart_trim A Q M hs]
  by_cases hM : receiverUntouched A M a b y z
  · have hM' := hM
    unfold receiverUntouched at hM'
    rw [ite_eq_left hM']
    by_cases hQ : receiverUntouched A Q
        (stationMemoryBlock_trim A M (a,y)).1 (stationMemoryBlock_trim A M (b,z)).1
        (stationMemoryBlock_trim A M (a,y)).2 (stationMemoryBlock_trim A M (b,z)).2
    · have hKeep : receiverUntouched A Q (receiverTruncate A M a) (receiverTruncate A M b)
          (receiverFlags A M y) (receiverFlags A M z) := hQ
      rw [ite_eq_left ⟨hM,hKeep⟩, ite_eq_left hQ]
    · have hKeep : ¬receiverUntouched A Q (receiverTruncate A M a) (receiverTruncate A M b)
          (receiverFlags A M y) (receiverFlags A M z) := hQ
      rw [ite_eq_right (fun h => hKeep h.2), ite_eq_right hQ, zero_mul]
  · have hM' := hM
    unfold receiverUntouched at hM'
    rw [ite_eq_right (fun h => hM h.1), ite_eq_right hM']

end QG.Scalar.Measurements.Stations
