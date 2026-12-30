import QG.Scalar.Measurements.Stations.Writing.StationNumberLocal
import QG.Scalar.Measurements.Stations.Writing.StationFlagSlice
import QG.Scalar.Measurements.Stations.Recovery.StationReceiverAccess

/-! One bounded retained-count operator on each fixed retained flag slice. -/

noncomputable section
open scoped Classical InnerProductSpace

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Canonical.StationRows

set_option autoImplicit false

namespace QG.Scalar.Measurements.Stations

open private stationColumns_total from QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeColumns

/-- Compress the memory block on the complementary vacuum with one normalized
multiplicity vector, and use its retained-count action on all matching slices. -/
theorem stationMemorySlice {N : ℕ} {k : Scale N} {H : Hilbert}
    (A : Layout k) (T : Columns H (RegisterIndex A)) (M : Mask)
    (X : Op H) (hX : ∃ f : RegisterIndex A → RegisterIndex A → ℂ, ∀ a b y z u v,
      ⟪T.V (a,y) u, X (T.V (b,z) v)⟫_ℂ =
        if receiverUntouched A M a b y z then
          f (receiverTruncate A M a, receiverFlags A M y)
            (receiverTruncate A M b, receiverFlags A M z) * ⟪u,v⟫_ℂ
        else 0)
    (y₀ : A.Keys → Bool) (u₀ : T.rem.E) (hu₀ : ‖u₀‖ = 1) :
    let ρ := {i : A.Ports // A.inMask M i}
    let e : ρ ↪ A.Ports := ⟨Subtype.val,Subtype.val_injective⟩
    ∀ F : StationColumnFactor T (stationPortIndex A e),
    ∃ W : Op (StationCountRegister (ρ → ℕ)), ∀ y, receiverFlags A M y = receiverFlags A M y₀ →
      ∀ v : T.rem.E, ‖v‖ = 1 →
        sandwich (stationFlagSlice T y v) X =
          sandwich (stationFlagSlice T y v) (F.split.left.pull W) := by
  intro ρ e F
  obtain ⟨f,hf⟩ := hX
  let extend (p : ρ → ℕ) (i : A.Ports) : ℕ :=
    if hi : A.inMask M i then p ⟨i,hi⟩ else 0
  let restrict (a : A.Ports → ℕ) : ρ → ℕ := fun i => a i.val
  let P := stationPortIndex A e
  let Complement := {j : A.Ports // j ∉ Set.range e}
  have outside (i : Complement) : ¬A.inMask M i.val :=
    fun hi => i.property ⟨⟨i.val,hi⟩, rfl⟩
  have notInRange (i : A.Ports) (hi : ¬A.inMask M i) : i ∉ Set.range e := by
    rintro ⟨j,rfl⟩
    exact hi j.property
  have truncate_eq (a : A.Ports → ℕ) :
      receiverTruncate A M a = extend (restrict a) := by
    funext i
    by_cases hi : A.inMask M i
    · simp only [receiverTruncate, ite_eq_left hi, extend, dite_eq_left hi, restrict]
    · simp only [receiverTruncate, ite_eq_right hi, extend, dite_eq_right hi]
  have restrict_extend (p : ρ → ℕ) : restrict (extend p) = p := by
    funext i
    exact dite_eq_left i.property
  have untouched_same (a b : A.Ports → ℕ) (y : A.Keys → Bool) :
      receiverUntouched A M a b y y ↔ (P (a,y)).2 = (P (b,y)).2 := by
    constructor
    · intro h
      change ((fun j : Complement => a j.val), y) = ((fun j : Complement => b j.val), y)
      exact congrArg (fun p => (p,y)) (funext fun j => h.1 j (outside j))
    · intro h
      refine ⟨fun i hi => ?_, fun _ _ => rfl⟩
      exact congrFun (congrArg Prod.fst h) ⟨i,notInRange i hi⟩
  let rest₀ := F.restSplit.pair (stationCountBasis _ (0,y₀)) u₀
  let W := sandwich (pairWith F.split rest₀) X
  have hRef (p : ρ → ℕ) :
      F.split.pair (stationCountBasis _ p) rest₀ = T.V (extend p,y₀) u₀ := by
    have hOther : (P (extend p,y₀)).2 = (0,y₀) := by
      change ((fun j : Complement => extend p j.val), y₀) = (0,y₀)
      exact congrArg (fun a => (a,y₀)) (funext fun j => dite_eq_right (outside j))
    have hColumn := F.column (extend p,y₀) u₀
    change F.split.pair (stationCountBasis _ (restrict (extend p)))
      (F.restSplit.pair (stationCountBasis _ (P (extend p,y₀)).2) u₀) = _ at hColumn
    rw [restrict_extend, hOther] at hColumn
    exact hColumn
  have hW (p q : ρ → ℕ) :
      ⟪stationCountBasis _ p, W (stationCountBasis _ q)⟫_ℂ =
        f (extend p, receiverFlags A M y₀) (extend q, receiverFlags A M y₀) := by
    dsimp only [W]
    rw [sandwichEntry (pairWith F.split rest₀) X
      (stationCountBasis _ p) (stationCountBasis _ q)]
    change ⟪F.split.pair (stationCountBasis _ p) rest₀,
      X (F.split.pair (stationCountBasis _ q) rest₀)⟫_ℂ = _
    have hout : receiverUntouched A M (extend p) (extend q) y₀ y₀ :=
      ⟨fun i hi => by simp only [extend, dite_eq_right hi], fun _ _ => rfl⟩
    have hUnit : ⟪u₀,u₀⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hu₀]
    rw [hRef, hRef, hf, ite_eq_left hout, truncate_eq, truncate_eq,
      restrict_extend, restrict_extend, hUnit, mul_one]
  refine ⟨W, fun y hy v hv => ?_⟩
  have hAgree (a b : A.Ports → ℕ) :
      ⟪T.V (a,y) v, X (T.V (b,y) v)⟫_ℂ =
      ⟪T.V (a,y) v, F.split.left.pull W (T.V (b,y) v)⟫_ℂ := by
    rw [hf, truncate_eq, truncate_eq, hy]
    conv_rhs =>
      rw [← F.column (a,y), ← F.column (b,y), F.split.first, F.split.inner,
        F.restSplit.inner, stationBasis_inner]
    have hSelected (n : A.Ports → ℕ) : (stationPortIndex A e (n,y)).1 = restrict n := rfl
    rw [hSelected, hSelected, hW]
    by_cases hout : receiverUntouched A M a b y y
    · have he := (untouched_same a b y).mp hout
      rw [ite_eq_left hout, ite_eq_left he, one_mul]
    · have he := fun he => hout ((untouched_same a b y).mpr he)
      rw [ite_eq_right hout, ite_eq_right he, zero_mul, mul_zero]
  apply onTotal (stationColumns_total T)
  rintro ⟨⟨b,z⟩,s⟩
  apply eqByTotal (stationColumns_total T)
  rintro ⟨⟨a,w⟩,r⟩
  rw [sandwichEntry, sandwichEntry, stationFlagSlice_apply T y v hv,
    stationFlagSlice_apply T y v hv]
  by_cases hw : w = y
  · by_cases hz : z = y
    · subst w
      subst z
      rw [ite_eq_left rfl, ite_eq_left rfl]
      simp only [map_smul, inner_smul_left, inner_smul_right, hAgree]
    · simp only [ite_eq_right hz, map_zero, inner_zero_right]
  · simp only [ite_eq_right hw, inner_zero_left]

end QG.Scalar.Measurements.Stations
