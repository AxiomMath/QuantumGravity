import QG.Scalar.Measurements.Stations.Recovery.StationBandFactor
import QG.Scalar.Measurements.Stations.Writing.StationCopySlice
import QG.Scalar.Measurements.Stations.Writing.StationCopySeparate
import QG.Scalar.Measurements.Stations.Writing.StationWriterBand
import QG.Scalar.Measurements.Stations.Recovery.StationBandLocal

/-! Logical factorization of field tests after writing on distinct copies. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Witness QG.Recognition QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.Scalar.Records (swapLegs split_commute)
open private slice slice_left slice_right from QG.Scalar.BlackHoles.Evaporation.Observations.SortedSlotAlgebra
open private stationLeft_mul from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn
open private stationEquipmentEntry_commute from QG.Scalar.Measurements.Stations.Writing.StationEquipmentApart
open private stationEquipmentLab_commute from QG.Scalar.Measurements.Stations.Writing.StationEquipmentLabs
open private stationOrdinaryCommand_commute_equipment
  from QG.Scalar.Measurements.Stations.Writing.StationEquipmentCommand
open private patch_adjoint_commute_left from QG.Scalar.Measurements.NullFaces.Operators.PatchWeyl

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4200000

private theorem markVacuum_one {c : Constants} {x : Realized c} {K Y : Hilbert}
    (R : Split x.H K Y) : stationVacuum x R 1 = 1 := by
  apply operatorDiag
  intro v
  simp only [stationVacuum, sandwichEntry, one_apply_eq_self]
  change ⟪R.pair x.o v, R.pair x.o v⟫_ℂ = ⟪v, v⟫_ℂ
  rw [R.inner, inner_self_eq_norm_sq_to_K, Cutoffs.vacuumNorm x.D]
  simp

/-- Vacuum compression gives the ordered product of the compressed operators. -/
private theorem markVacuumProduct {c : Constants} {x : Realized c} {ι α : Type}
    {Z : ι → Submodule ℂ RealFrameAmbient} [∀ i, CompleteSpace (Z i)] {K Y : Hilbert}
    (P₀ : StationCopies x Z) (R : Split x.H K Y) (row : α → ι)
    (hrow : Function.Injective row) (F : α → Op Y) (l : List α) (hl : l.Nodup) :
    stationVacuum x R (l.map (fun j => ((P₀.own (row j)).install R).left.pull (F j))).prod =
      (l.map (fun j => stationVacuum x R (F j))).prod := by
  let install (j : α) := (P₀.own (row j)).install R
  let lift (j : α) := (install j).left.pull (F j)
  change stationVacuum x R (l.map lift).prod = _
  induction l with
  | nil => exact markVacuum_one R
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := List.nodup_cons.mp hl
    let C := P₀.own (row j)
    let D := (l.map lift).prod
    have hD (X : Op x.H) : Commute D (R.left.pull (C.J.left.pull X)) := by
      apply Commute.list_prod_left
      intro E hE
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hE
      have hne : row j ≠ row m := fun h => hj (by rw [hrow h]; exact hm)
      exact P₀.separate R hne (F m) X
    have hInitial (G : Op Y) :
        stationVacuum x R G = stationVacuum x R (slice (install j) G C.z C.z) := by
      apply operatorDiag
      intro v
      simp only [stationVacuum, sandwichEntry]
      change ⟪R.pair x.o v, G (R.pair x.o v)⟫_ℂ =
        ⟪R.pair x.o v, sandwich (pairWith (install j) C.z) G (R.pair x.o v)⟫_ℂ
      rw [sandwichEntry]
      change _ = ⟪(C.install R).pair (R.pair x.o v) C.z,
        G ((C.install R).pair (R.pair x.o v) C.z)⟫_ℂ
      rw [C.initial R v]
    have hSlice : slice (install j) D C.z C.z = R.right.pull (stationVacuum x R D) :=
      C.slice R D hD
    change stationVacuum x R ((install j).left.pull (F j) * D) =
      stationVacuum x R (F j) * (l.map (fun j => stationVacuum x R (F j))).prod
    rw [hInitial ((install j).left.pull (F j) * D), slice_left, hSlice, ← ih hl]
    exact slice_right (swapLegs R) (F j) (stationVacuum x R D) x.o x.o

private theorem markAdjointProductCommute {Y : Hilbert} (l : List (Op Y)) (T : Op Y)
    (h : ∀ X ∈ l, Commute X.adjoint T) : Commute l.prod.adjoint T := by
  induction l with
  | nil =>
    change Commute (star (1 : Op Y)) T
    rw [star_one]
    exact Commute.one_left T
  | cons X l ih =>
    change Commute (star (X * l.prod)) T
    rw [star_mul]
    exact (ih fun A hA => h A (List.mem_cons_of_mem X hA)).mul_left
      (h X List.mem_cons_self)

private theorem markSandwichProduct {Y : Hilbert} {α : Type} (U : α → Unitary Y Y)
    (X : α → Op Y)
    (hU : ∀ j m, j ≠ m → Commute (unitaryOp (U j)) (unitaryOp (U m)))
    (hX : ∀ j m, j ≠ m → Commute (unitaryOp (U j)) (X m))
    (l : List α) (hl : l.Nodup) :
    sandwich (l.map (fun j => unitaryOp (U j))).prod (l.map X).prod =
      (l.map (fun j => sandwich (unitaryOp (U j)) (X j))).prod := by
  let W (j : α) := unitaryOp (U j)
  change sandwich (l.map W).prod (l.map X).prod = _
  induction l with
  | nil =>
    change star (1 : Op Y) * (1 * 1) = 1
    simp
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := List.nodup_cons.mp hl
    let D := (l.map W).prod
    let F := (l.map X).prod
    let M := sandwich (W j) (X j)
    have hF : Commute (W j) F := by
      apply Commute.list_prod_right
      intro E hE
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hE
      exact hX j m (fun h => hj (h ▸ hm))
    have hD : Commute D.adjoint M := by
      apply markAdjointProductCommute
      intro E hE
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hE
      have hne : m ≠ j := fun h => hj (h ▸ hm)
      have hWW := hU m j hne
      change Commute (W m).adjoint ((W j).adjoint * (X j * W j))
      exact hWW.star_star.mul_right
        ((patch_adjoint_commute_left (U m) (X j) (hX m j hne)).mul_right
          (patch_adjoint_commute_left (U m) (W j) hWW))
    change sandwich (W j * D) (X j * F) =
      M * (l.map (fun j => sandwich (W j) (X j))).prod
    rw [← ih hl]
    change star (W j * D) * ((X j * F) * (W j * D)) = M * (star D * (F * D))
    rw [star_mul]
    calc
      _ = star D * ((star (W j) * (X j * (F * W j))) * D) := by simp only [mul_assoc]
      _ = star D * (M * (F * D)) := by rw [hF.symm.eq]; simp only [M, mul_assoc]; rfl
      _ = _ := by
        have hSwap : star D * M = M * star D := hD.eq
        rw [← mul_assoc, hSwap, mul_assoc]

private theorem markSingleProduct {α M : Type} [Monoid M]
    (l : List α) (hl : l.Nodup) (j : α) (hj : j ∈ l) (F : α → M)
    (hF : ∀ m, m ≠ j → F m = 1) : (l.map F).prod = F j := by
  induction l with
  | nil => simp at hj
  | cons m l ih =>
    obtain ⟨hm, hl⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.prod_cons]
    rcases eq_or_ne m j with rfl | hne
    · have hTail : (l.map F).prod = 1 := by
        apply List.prod_eq_one
        intro A hA
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hA
        exact hF i (fun h => hm (h ▸ hi))
      rw [hTail, mul_one]
    · rw [hF m hne, one_mul, ih hl ((List.mem_cons.mp hj).resolve_left hne.symm)]

private theorem markLiftProduct {α : Type} {H K Y : Hilbert} (R : Split H K Y)
    (X : α → Op H) (l : List α) :
    R.left.pull (l.map X).prod = (l.map (fun j => R.left.pull (X j))).prod := by
  induction l with
  | nil => exact R.left.total
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [← stationLeft_mul, ih]

private theorem markLiftSandwich {H K Y : Hilbert} (R : Split H K Y) (U X : Op H) :
    sandwich (R.left.pull U) (R.left.pull X) = R.left.pull (sandwich U X) := by
  change (R.left.pull U).adjoint * (R.left.pull X * R.left.pull U) =
    R.left.pull (U.adjoint * (X * U))
  have hAdj : R.left.pull U.adjoint = (R.left.pull U).adjoint :=
    pullAdjoint R.left.toOperation U
  rw [← hAdj, stationLeft_mul, stationLeft_mul]

variable {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
    {T : PilotPlan w P N L C}

namespace StationSharpRows

variable {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
    {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y)
    (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis)

private theorem markLocal (j : Fin k.s) (U : ℝ → Unitary Y Y)
    (hU : StationSolution (B.writeDrive sh sectors basis hx j) 0 U)
    (t : ℝ) (X : Op x.H) :
    B.BandLocal j (stationVacuum x B.R (sandwich (unitaryOp (U t)) (B.R.left.pull X))) := by
  let lift (Z : Op B.writeLab.equipment) := B.U.left.pull (B.X.left.pull Z)
  let ho := Cutoffs.vacuumNorm x.D
  have hDisjoint (K : Op B.rest) (hK : ∀ Z, Commute K (lift Z)) (s : ℝ) :
      Commute (B.writeDrive sh sectors basis hx j s) (B.R.right.pull K) := by
    unfold writeDrive
    apply stationEquipmentLab_commute x.o ho B.writeLab.split B.J₀
    · intro X
      rw [← B.field₀ X]
      exact (split_commute B.R X K).symm
    · intro Z
      rw [← B.equip₀ Z]
      exact stationPrefixIdle_commute (swapLegs B.R) (hK Z)
  have hLocal (Z : Op B.writeLab.equipment)
      (hZ : ∀ s, Commute (pullOp (stationCopyBattery B.writeLab L 0 s) (B.writeExchange j).cut)
        (B.writeLab.split.right.pull Z)) (s : ℝ) :
      Commute (B.writeDrive sh sectors basis hx j s) (B.R.right.pull (lift Z)) := by
    change Commute _ (B.R.right.pull (B.U.left.pull (B.X.left.pull Z)))
    rw [B.equip₀ Z]
    unfold writeDrive
    apply stationPrefixIdle_commute B.J₀
    apply stationOrdinaryCommand_commute_equipment
    · exact (B.writeReturn sh sectors basis hx j s).equipment
    · exact hZ s
  have hCompression (K : Op B.rest)
      (hK : ∀ s, Commute (B.writeDrive sh sectors basis hx j s) (B.R.right.pull K)) :
      Commute (stationVacuum x B.R (sandwich (unitaryOp (U t)) (B.R.left.pull X))) K := by
    let test := B.R.right.pull K
    have hUt := hU.commutes test hK t
    apply stationEquipmentEntry_commute B.R _ x.o x.o
    change Commute ((unitaryOp (U t)).adjoint * (B.R.left.pull X * unitaryOp (U t))) test
    exact (patch_adjoint_commute_left (U t) test hUt).mul_left
      ((split_commute B.R X K).mul_left hUt)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X
    exact hCompression _ (hDisjoint _ fun Z => (split_commute B.U (B.X.left.pull Z) X).symm)
  · intro p hp
    exact hCompression _ (hLocal _ fun s => B.writeWait_tag j s p hp)
  · intro p _
    exact hCompression _ (hDisjoint _ fun Z =>
      (stationPrefixIdle_commute B.U (split_commute B.X Z (stationTagTest p))).symm)
  · intro i hi n m
    exact hCompression _ (hLocal _ fun s => B.writeWait_numberMove j s i hi n m)

private theorem markApart (U : Fin k.s → ℝ → Unitary Y Y)
    (hU : ∀ j, StationSolution (B.writeDrive sh sectors basis hx j) 0 (U j))
    (t : ℝ) (j m : Fin k.s) (hjm : j ≠ m) :
    StationEquipmentApart B.R (unitaryOp (U j t)) (unitaryOp (U m t)) := by
  let ho := Cutoffs.vacuumNorm x.D
  have hGen (s : ℝ) : StationEquipmentApart B.R
      (B.writeDrive sh sectors basis hx m s) (unitaryOp (U j t)) := by
    apply StationEquipmentApart.symm _ x.o ho
    intro F hF hTest
    exact (hU j).commutes F (fun r => (B.writerApart sh sectors basis hx j m hjm r).1 s F hF hTest) t
  apply StationEquipmentApart.symm _ x.o ho
  intro F hF hTest
  exact (hU m).commutes F (fun s => hGen s F hF hTest) t

/-- A product of field tests on distinct writer copies has logical entries
equal to the product of its one-band entries with the other inputs zero. -/
theorem markProduct (y : B.idle.E) (hy : ‖y‖ = 1) {ι : Type}
    {Z : ι → Submodule ℂ RealFrameAmbient} [∀ i, CompleteSpace (Z i)] (P₀ : StationCopies x Z)
    (row : Fin k.s → ι) (hrow : Function.Injective row)
    (U : Fin k.s → ℝ → Unitary Y Y)
    (hU : ∀ j, StationSolution (B.writeDrive sh sectors basis hx j) 0 (U j))
    (t : ℝ) (T₀ : Fin k.s → Op x.H) (i h : k.Places → Shares.String k.s) :
    let order := (Finset.univ : Finset (Fin k.s)).toList
    let run := (order.map fun j => ((P₀.own (row j)).install B.R).left.pull (unitaryOp (U j t))).prod
    let single := fun j => (P₀.own (row j)).J.left.pull (T₀ j)
    let read := fun X => stationVacuum x B.R (sandwich run (B.R.left.pull X))
    let e := stationBandBits k
    let embed := fun j x => e.symm (Function.update (fun _ => (0 : StationBandBits k)) j x)
    ⟪B.innerInput y (ket i),read (order.map single).prod (B.innerInput y (ket h))⟫_ℂ =
      ∏ j, ⟪B.innerInput y (ket (embed j (e i j))),read (single j)
        (B.innerInput y (ket (embed j (e h j))))⟫_ℂ := by
  intro order run single read e embed
  let I (j : Fin k.s) := (P₀.own (row j)).install B.R
  let V (j : Fin k.s) := stationPrefixIdleLift (I j) (U j t)
  let field (F : Fin k.s → Op x.H) (j : Fin k.s) := (P₀.own (row j)).J.left.pull (F j)
  let localEntry (j : Fin k.s) (X : Op x.H) :=
    stationVacuum x B.R (sandwich (unitaryOp (U j t)) (B.R.left.pull X))
  have hNodup : order.Nodup := Finset.nodup_toList _
  have hUU (j m : Fin k.s) (hne : j ≠ m) : Commute (unitaryOp (V j)) (unitaryOp (V m)) := by
    simp only [V, stationPrefixIdleLift_op]
    exact P₀.independent B.R (fun h => hne (hrow h)) _ _
      (B.markApart sh sectors basis hx U hU t j m hne)
  have hFactor (F : Fin k.s → Op x.H) :
      read (order.map (field F)).prod = (order.map (fun j => localEntry j (F j))).prod := by
    have hUF (j m : Fin k.s) (hne : j ≠ m) :
        Commute (unitaryOp (V j)) (B.R.left.pull (field F m)) := by
      simp only [V, stationPrefixIdleLift_op]
      exact P₀.separate B.R (fun h => hne (hrow h).symm) (unitaryOp (U j t)) (F m)
    change stationVacuum x B.R (sandwich run (B.R.left.pull (order.map (field F)).prod)) = _
    rw [markLiftProduct B.R, show run = (order.map (fun j => unitaryOp (V j))).prod
      by simp only [run, V, I, stationPrefixIdleLift_op]]
    rw [markSandwichProduct V (fun j => B.R.left.pull (field F j)) hUU hUF order hNodup]
    have hInstalled (j : Fin k.s) :
        sandwich (unitaryOp (V j)) (B.R.left.pull (field F j)) =
          (I j).left.pull (sandwich (unitaryOp (U j t)) (B.R.left.pull (F j))) := by
      rw [show unitaryOp (V j) = (I j).left.pull (unitaryOp (U j t)) from
        stationPrefixIdleLift_op _ _, ← (P₀.own (row j)).field B.R (F j)]
      exact markLiftSandwich (I j) _ _
    simp only [hInstalled]
    exact markVacuumProduct P₀ B.R row hrow _ order hNodup
  have hOne (j : Fin k.s) : read (single j) = localEntry j (T₀ j) := by
    let F := fun m => if m = j then T₀ j else 1
    have hj : j ∈ order := Finset.mem_toList.mpr (Finset.mem_univ _)
    have hField : (order.map (field F)).prod = single j := by
      rw [markSingleProduct order hNodup j hj (field F)]
      · simp [field, F, single]
      · intro m hne
        simp only [field, F, ite_eq_right hne, (P₀.own (row m)).J.left.total]
    have hEntry : (order.map (fun m => localEntry m (F m))).prod = localEntry j (T₀ j) := by
      rw [markSingleProduct order hNodup j hj (fun m => localEntry m (F m))]
      · simp [F]
      · intro m hne
        simp only [F, ite_eq_right hne, localEntry, B.R.left.total]
        rw [show sandwich (unitaryOp (U m t)) 1 = 1 by
          ext v : 1
          change (unitaryOp (U m t)).adjoint (U m t v) = v
          rw [show (unitaryOp (U m t)).adjoint = unitaryOp (U m t).symm from
            (U m t).adjoint_eq_symm]
          exact (U m t).symm_apply_apply v]
        exact markVacuum_one B.R
    simpa only [hField, hEntry] using hFactor F
  let localTest (j : Fin k.s) := localEntry j (T₀ j)
  have hBand (j : Fin k.s) : B.BandLocal j (localTest j) :=
    B.markLocal sh sectors basis hx j (U j) (hU j) t (T₀ j)
  obtain ⟨f, hf⟩ := B.bandDiagonal y localTest hBand
  obtain ⟨h₁, h₂⟩ := B.bandEntries y hy localTest hBand f hf
  change ⟪B.innerInput y (ket i), read (order.map (field T₀)).prod (B.innerInput y (ket h))⟫_ℂ = _
  rw [hFactor T₀, B.bandCompression y localTest f h₁ h₂ i h]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact congrArg (fun X : Op B.rest => ⟪B.innerInput y (ket (embed j (e i j))),
    X (B.innerInput y (ket (embed j (e h j))))⟫_ℂ) (hOne j).symm

end StationSharpRows

end QG.Scalar.Measurements.Stations
