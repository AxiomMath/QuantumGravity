import QG.Scalar.Measurements.Stations.Writing.StationMemorySlice
import QG.Scalar.Measurements.Stations.Writing.StationCountBridge

/-! Raw entry comparison for bounded memory blocks on matching flag slices. -/

noncomputable section
open scoped Classical InnerProductSpace

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Canonical.StationRows

set_option autoImplicit false

namespace QG.Scalar.Measurements.Stations

open private stationLeft_mul from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

/-- The common retained-count action gives equal entries across slices on which
the comparison operator and its adjoint match the paired vectors. -/
theorem stationMemoryEntry {N : ℕ} {k : Scale N} {H K Y : Hilbert}
    (A : Layout k) (T : Columns H (RegisterIndex A)) (M : Mask)
    (X : Op H) (hX : ∃ f : RegisterIndex A → RegisterIndex A → ℂ, ∀ a b y z u v,
      ⟪T.V (a,y) u, X (T.V (b,z) v)⟫_ℂ =
        if receiverUntouched A M a b y z then
          f (receiverTruncate A M a, receiverFlags A M y)
            (receiverTruncate A M b, receiverFlags A M z) * ⟪u,v⟫_ℂ
        else 0)
    (J : Split H K Y) (D : Op Y)
    (hD : ∀ j : A.Ports, A.inMask M j → ∀ n m, Commute D (J.left.pull (stationNumberMove T j n m)))
    (y z : A.Keys → Bool) (hy : receiverFlags A M y = receiverFlags A M z)
    (u v : T.rem.E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (a b a' b' : Y.E) (ha : D.adjoint a' = a) (hb : D b = b') :
    let P := J.left.pull (stationFlagSlice T y u)
    let Q := J.left.pull (stationFlagSlice T z v)
    P a = a → P b = b → Q a' = a' → Q b' = b' →
      ⟪a,J.left.pull X b⟫_ℂ = ⟪a',J.left.pull X b'⟫_ℂ := by
  intro P Q hPa hPb hQa hQb
  let ρ := {i : A.Ports // A.inMask M i}
  let e : ρ ↪ A.Ports := ⟨Subtype.val, Subtype.val_injective⟩
  obtain ⟨F⟩ := stationColumnFactor_exists T (stationPortIndex A e)
  obtain ⟨W,hW⟩ := stationMemorySlice A T M X hX y u hu F
  let B := F.split.left.pull W
  have hComm : Commute D (J.left.pull B) :=
    stationPortBridge T J e F D (fun j => hD j.val j.property) W
  have hPull (S C : Op H) :
      J.left.pull (sandwich S C) = sandwich (J.left.pull S) (J.left.pull C) := by
    change J.left.pull (S.adjoint * (C * S)) =
      (J.left.pull S).adjoint * (J.left.pull C * J.left.pull S)
    rw [← stationLeft_mul, ← stationLeft_mul, pullAdjoint J.left.toOperation]
  have hEntry (S : Op H) (p q : Y.E)
      (hp : J.left.pull S p = p) (hq : J.left.pull S q = q)
      (hS : sandwich S X = sandwich S B) :
      ⟪p,J.left.pull X q⟫_ℂ = ⟪p,J.left.pull B q⟫_ℂ := by
    have hLift := congrArg (fun C : Op H => J.left.pull C) hS
    rw [hPull, hPull] at hLift
    have hValue := congrArg (fun C : Op Y => ⟪p,C q⟫_ℂ) hLift
    simpa only [sandwichEntry, hp, hq] using hValue
  have hMove : D (J.left.pull B b) = J.left.pull B (D b) :=
    DFunLike.congr_fun hComm.eq b
  calc
    ⟪a,J.left.pull X b⟫_ℂ = ⟪a,J.left.pull B b⟫_ℂ :=
      hEntry _ a b hPa hPb (hW y rfl u hu)
    _ = ⟪a',J.left.pull B b'⟫_ℂ := by
      rw [← ha, ContinuousLinearMap.adjoint_inner_left, hMove, hb]
    _ = ⟪a',J.left.pull X b'⟫_ℂ :=
      (hEntry _ a' b' hQa hQb (hW z hy.symm v hv)).symm

end QG.Scalar.Measurements.Stations
