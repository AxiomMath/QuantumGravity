import QG.Scalar.Measurements.Stations.Recovery.StationSurvivorFactor
import QG.Scalar.Measurements.Stations.Recovery.StationSurvivorLift
import QG.Canonical.MarkRead

/-! The marked occupation decoder in the physical displaced frame, with
unselected modes, field multiplicity, and apparatus equipment retained. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Scalar.Records
open QG.Canonical.StationRows

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {w : Field x} {N : ℕ} {k : Scale N}
  {L : ℝ} {axis : k.Ports → Bool → Amp} {patch : Fin 5 → Algebra x.H}

abbrev SurvivorMarkRest (k : Scale N) (Q : Mask) :=
  {j : k.Ports // j.2.2 ∉ Q} → ℕ

def survivorMarkIndex (k : Scale N) (Q : Mask) :
    (k.Ports → ℕ) ≃ (SurvivorPorts k Q → ℕ) × SurvivorMarkRest k Q :=
  Equiv.piEquivPiSubtypeProd (fun j : k.Ports => j.2.2 ∈ Q) (fun _ => ℕ)

private theorem markOther_eq (Q : Mask) (n rest : k.Ports → ℕ) :
    (survivorMarkIndex k Q n).2 = (survivorMarkIndex k Q rest).2 ↔
      ∀ j : k.Ports, j.2.2 ∉ Q → n j = rest j := by
  exact ⟨fun h j hj => congrFun h ⟨j,hj⟩, fun h => funext fun j => h j.val j.property⟩

structure SurvivorMarkFactors (F : QG.Canonical.MarkRead.Frame w k L axis patch)
    (P : Apparatus x) (Q : Mask) where
  field : StationColumnFactor F.osc.toColumns (survivorMarkIndex k Q)
  displaced : Split (SurvivorNumber k Q) field.rest x.H
  displacement : displaced =
    transportSplit field.split (w.W (L • dilate L F.centre)).symm
  residual : Hilbert
  equipment : Split field.rest P.equipment residual
  input : Split (SurvivorNumber k Q) residual P.H
  column : ∀ n u b,
    input.pair (stationCountBasis _ (fun j : SurvivorPorts k Q => n j.val))
      (equipment.pair (field.restSplit.pair (stationCountBasis _ (survivorMarkIndex k Q n).2) u) b) =
      P.split.pair (F.column n u) b

theorem survivorMarkFactors_exists (F : QG.Canonical.MarkRead.Frame w k L axis patch)
    (P : Apparatus x) (Q : Mask) :
    Nonempty (SurvivorMarkFactors F P Q) := by
  obtain ⟨G⟩ := stationColumnFactor_exists F.osc.toColumns (survivorMarkIndex k Q)
  let B := transportSplit G.split (w.W (L • dilate L F.centre)).symm
  obtain ⟨R, ⟨S⟩⟩ := hasSplit G.rest P.equipment
  obtain ⟨J, hJ, _, _, _⟩ := reassociateSplit_exists B P.split S
  refine ⟨⟨G, B, rfl, R, S, J, fun n u b => ?_⟩⟩
  rw [hJ]
  change P.split.pair ((w.W (L • dilate L F.centre)).symm.symm
    (G.split.pair (stationCountBasis _ (survivorMarkIndex k Q n).1)
      (G.restSplit.pair (stationCountBasis _ (survivorMarkIndex k Q n).2) u))) b =
    P.split.pair (F.column n u) b
  rw [G.column, LinearIsometryEquiv.symm_symm]
  rfl

theorem SurvivorMarkFactors.aligned {F : QG.Canonical.MarkRead.Frame w k L axis patch}
    {P : Apparatus x} {Q : Mask} (G : SurvivorMarkFactors F P Q)
    {C : Encoder} (hC : FiveCode C) (hQ : Q.card = 3)
    {D : SurvivorRead C k Q} (V : SurvivorLift D G.input) :
    QG.Canonical.MarkRead.InnerReads F P C Q V.channel := by
  intro rest v a hv ha
  let u₀ := G.equipment.pair (G.field.restSplit.pair (stationCountBasis _
    (survivorMarkIndex k Q rest).2) v) a
  have hu₀ : ‖u₀‖ = 1 := by
    rw [pairNorm, pairNorm, (stationCountBasis _).orthonormal.1, hv, ha, one_mul, mul_one]
  refine ⟨fun i m => G.input.pair (survivorNumberCol C Q i m) u₀, ?_, ?_, ?_⟩
  · intro i m
    rw [pairNorm, hu₀, mul_one]
    exact (survivorNumberCol_orthonormal C hC Q hQ).1 (i,m)
  · intro i m n u b
    rw [← G.column n u b, G.input.inner]
    dsimp only [u₀]
    rw [G.equipment.inner, G.field.restSplit.inner, stationBasis_inner, survivorNumberCol_entry,
      survivorColumn_weighted C Q i m (fun d bit => (letterCoeff k.level bit (n d) : ℂ))]
    rw [ite_congr (markOther_eq Q n rest).eq (fun _ => rfl) (fun _ => rfl)]
    split
    · simp only [one_mul]
      ac_rfl
    · simp only [zero_mul, mul_zero]
  · intro i i' m m' X
    exact V.normalized_entry u₀ hu₀ i i' m m' X

theorem survivorMarkRead_exists (F : QG.Canonical.MarkRead.Frame w k L axis patch)
    (P : Apparatus x) (C : Encoder) (hC : FiveCode C) (Q : Mask) (hQ : Q.card = 3) :
    ∃ (G : SurvivorMarkFactors F P Q) (D : SurvivorRead C k Q)
      (V : SurvivorLift D G.input), QG.Canonical.MarkRead.InnerReads F P C Q V.channel := by
  obtain ⟨G⟩ := survivorMarkFactors_exists F P Q
  obtain ⟨D⟩ := survivorRead_exists C hC k Q hQ
  obtain ⟨V⟩ := survivorLift_exists D G.input
  exact ⟨G, D, V, G.aligned hC hQ V⟩

end QG.Scalar.Measurements.Stations
