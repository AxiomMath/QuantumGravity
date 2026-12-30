import QG.Scalar.Measurements.Stations.Readout.StationMarkFactor
import QG.Scalar.Measurements.Stations.Readout.StationMarkLift
import QG.Scalar.Measurements.Stations.Recovery.StationBandRecovery
import QG.Scalar.Measurements.Stations.Writing.StationCopyWork

/-! Recovery on the common occupied writer via the independently copied marked bands. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open scoped Classical ComplexConjugate InnerProductSpace
open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Witness QG.Recognition QG.Boson QG.Spectral
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.Scalar.Records (ErrorLE_triangle postChannel postChannel_pull swapLegs)
open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors)
open private markFactorRun from QG.Scalar.Measurements.Stations.Readout.StationMarkFactor
open private stationMoveAmplify_pull from QG.Scalar.Measurements.Stations.Writing.StationMoveAmplify
open private stationLeft_mul stationPull_apply from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 5000000

private theorem markRecovery_entryError {Y : Hilbert} (A : Op Y) (hA : ‖A‖ ≤ 1)
    (v w v' w' : Y.E) (hv : ‖v'‖ = 1) (hw : ‖w‖ = 1)
    {d : ℝ} (hV : ‖v - v'‖ ≤ d) (hW : ‖w - w'‖ ≤ d) :
    ‖⟪v,A w⟫_ℂ - ⟪v',A w'⟫_ℂ‖ ≤ 2*d := by
  have hEntry : ⟪v,A w⟫_ℂ - ⟪v',A w'⟫_ℂ =
      ⟪v-v',A w⟫_ℂ + ⟪v',A (w-w')⟫_ℂ := by
    rw [map_sub, inner_sub_left, inner_sub_right]
    abel
  have hContraction (u : Y.E) : ‖A u‖ ≤ ‖u‖ :=
    (A.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg _) hA)
  rw [hEntry]
  calc
    _ ≤ ‖⟪v-v',A w⟫_ℂ‖ + ‖⟪v',A (w-w')⟫_ℂ‖ := norm_add_le _ _
    _ ≤ ‖v-v'‖ * ‖A w‖ + ‖v'‖ * ‖A (w-w')‖ :=
      add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ d+d := by
      rw [hv, one_mul]
      refine add_le_add ?_ ((hContraction _).trans hW)
      exact (mul_le_of_le_one_right (norm_nonneg _) ((hContraction w).trans hw.le)).trans hV
    _ = 2*d := (two_mul d).symm

private theorem markRecovery_phaseEntry {Y : Hilbert} (z : ℂ) (hz : ‖z‖ = 1)
    (A : Op Y) (a b : Y.E) : ⟪z • a,A (z • b)⟫_ℂ = ⟪a,A b⟫_ℂ := by
  have hUnit : z * conj z = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, hz, one_pow, Complex.ofReal_one]
  simp only [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, hUnit, one_mul]

private theorem markRecovery_pull {H K Y : Hilbert}
    (J₀ : Split H K Y) (U : Unitary H H) (A : Op H) :
    pullOp (stationPrefixIdleLift J₀ U) (J₀.left.pull A) = J₀.left.pull (pullOp U A) := by
  have h := stationMoveAmplify_pull J₀ U
  simp only [stationPrefixIdleLift, pullOp, ← h.1, ← h.2, ← stationLeft_mul]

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

/-- Transfer the marked product decoder to the common occupied writer, including the failure effect. -/
theorem markRecovery (y : B.idle.E) (hy : ‖y‖ = 1) {ι : Type}
    {Z : ι → Submodule ℂ RealFrameAmbient} [∀ i, CompleteSpace (Z i)] (P₀ : StationCopies x Z)
    (row : Fin k.s → ι) (hrow : Function.Injective row)
    (U : Fin k.s → ℝ → Unitary Y Y)
    (hU : ∀ j, StationSolution (B.writeDrive sh sectors basis hx j) 0 (U j))
    (t : ℝ) {Q : Mask} (hQ : Q.card = 3) (R : StationBandRead C₅ k Q)
    (T₁ : Columns x.H (k.Ports → ℕ)) (F₁ : StationColumnFactor T₁ (survivorMarkIndex k Q))
    (T₀ : Columns x.H (k.Ports → ℕ)) (F₀ : StationColumnFactor T₀ (survivorMarkIndex k Q))
    (hCopy : ∀ (i : k.Ports) n m, ∃ X : Op x.H,
      stationMarkMove T₀ i n m = (P₀.own (row i.2.1)).J.left.pull X)
    (U₀ : Unitary x.H x.H) {liftPrice A₀ δ r η : ℝ} (hLiftPrice : 0 ≤ liftPrice) (hr : 0 ≤ r)
    (hLift : StationLiftBound x U₀ liftPrice)
    (hTest : ∀ X : Op (SurvivorNumber k Q),
      pullOp U₀ (F₀.split.left.pull X) = P₀.common.J.left.pull (F₁.split.left.pull X))
    (W₀ V : Unitary Y Y) (hCost : StationWeylCost (originalSectors x) B.R (unitaryOp W₀) A₀)
    (z : ℂ) (hz : ‖z‖ = 1) (hSharp : ∀ v ∈ B.inputs, ‖W₀ v - z • V v‖ ≤ r)
    (hMove : ∀ i : k.Ports, i.2.2 ∈ Q → ∀ n m p y,
      B.R.left.pull (stationMarkMove T₁ i n m) (V (B.number p y)) =
      if p i = n then V (B.number (changeNumber p i m) y) else 0)
    {K : Hilbert} (D₀ : StationRows.Checked E K) (Φ : Pull k.Message K) :
    let order := (Finset.univ : Finset (Fin k.s)).toList
    let run := (order.map fun j => ((P₀.own (row j)).install B.R).left.pull (unitaryOp (U j t))).prod
    StationColumnChange x B.R ((P₀.common.install B.R).left.pull (unitaryOp W₀)) run δ →
    let input := (stationStockInsert (Records.swapLegs B.R) x.o (Cutoffs.vacuumNorm x.D)).comp
      ((B.logicalInput y hy).comp (tensorRegisterIso E.outer))
    let full : Pull k.Message (StationRows.Logical k) := fun X => isometry input
      (pullOp W₀ (B.R.left.pull (F₁.split.left.pull (R.split.left.pull X))))
    ErrorLE (Φ ∘ D₀.inner.pull) full η →
    let cost := δ + liftPrice*(1+A₀)
    let ε := 2*(r+cost)
    Real.sqrt (2*ε) ≤ 1 →
    let loss := stationBandLoss k.s ε + (η + 2*cost)
    BellError (Φ ∘ D₀.message) loss ∧
      ∀ ρ : State k.Message, (ρ.read (Φ D₀.failed)).re ≤ loss := by
  intro order run hRunChange input full hFull cost ε hs loss
  let Logical := StationRows.Logical k
  let outerCode : Iso k.Message Logical := tensorRegisterIso E.outer
  let vacuum : Iso Logical Y := (stationStockInsert (swapLegs B.R) x.o
    (Cutoffs.vacuumNorm x.D)).comp (B.logicalInput y hy)
  let install := P₀.common.install B.R
  let copyUnit (j : Fin k.s) := stationPrefixIdleLift ((P₀.own (row j)).install B.R) (U j t)
  let evolution := order.foldr (fun j tail => tail.trans (copyUnit j)) (LinearIsometryEquiv.refl ℂ Y.E)
  let installed := stationPrefixIdleLift install W₀
  let moved := stationPrefixIdleLift B.R U₀
  let copied : Iso Logical Y := evolution.toLinearIsometry.comp vacuum
  let compared : Iso Logical Y := moved.toLinearIsometry.comp (installed.toLinearIsometry.comp vacuum)
  let read : Channel Y Logical := postChannel B.R.left (postChannel F₀.split.left R.split.left)
  have hRun : unitaryOp evolution = run := by
    simpa only [evolution, copyUnit, stationPrefixIdleLift_op] using markFactorRun copyUnit order
  have hInstalled : unitaryOp installed = install.left.pull (unitaryOp W₀) :=
    stationPrefixIdleLift_op install W₀
  have hInstallPair (v : Y.E) (a : P₀.common.K.E) : installed (install.pair v a) = install.pair (W₀ v) a := by
    change unitaryOp installed (install.pair v a) = _
    rw [hInstalled, install.first]
    rfl
  have hInstalledVac (v : Logical.E) :
      installed (vacuum v) = install.pair (W₀ (vacuum v)) P₀.common.z := by
    rw [← hInstallPair]
    exact congrArg installed (P₀.common.initial B.R (B.innerInput y v)).symm
  have hCopiedEntry (X : Op Logical) (u v : Logical.E) :
      ⟪u,(process read copied).pull X v⟫_ℂ =
        ⟪B.innerInput y u, stationVacuum x B.R (sandwich run (read.pull X)) (B.innerInput y v)⟫_ℂ := by
    change ⟪u,sandwich copied.toContinuousLinearMap (read.pull X) v⟫_ℂ = _
    rw [sandwichEntry, stationVacuum, sandwichEntry, ← hRun, sandwichEntry]
    rfl
  obtain ⟨Ψ,hΨEntry,hProd⟩ := B.markFactor sh sectors basis hx y hy P₀ row hrow U hU t R T₀ F₀ hCopy
  have hΨ (X : Op Logical) : Ψ.pull X = (process read copied).pull X := by
    apply operatorDiag
    intro u
    exact (hΨEntry X u u).trans (hCopiedEntry X u u).symm
  have hRead (X : Op Logical) :
      pullOp moved (read.pull X) = install.left.pull (B.R.left.pull (F₁.split.left.pull (R.split.left.pull X))) := by
    simp only [read, postChannel_pull]
    rw [markRecovery_pull B.R U₀, hTest, P₀.common.field B.R]
  have hComparedEntry (X : Op Logical) (u v : Logical.E) :
      ⟪compared u,read.pull X (compared v)⟫_ℂ =
        ⟪W₀ (vacuum u),B.R.left.pull (F₁.split.left.pull (R.split.left.pull X)) (W₀ (vacuum v))⟫_ℂ := by
    change ⟪moved (installed (vacuum u)), read.pull X (moved (installed (vacuum v)))⟫_ℂ = _
    have hPullEntry (a b : Y.E) :
        ⟪a, pullOp moved (read.pull X) b⟫_ℂ = ⟪moved a,read.pull X (moved b)⟫_ℂ := by
      rw [← moved.inner_map_map a (pullOp moved (read.pull X) b), stationPull_apply,
        moved.apply_symm_apply]
    rw [← hPullEntry, hRead, hInstalledVac u, hInstalledVac v, install.first, install.inner]
    simp only [inner_self_eq_norm_sq_to_K, P₀.common.unit, RCLike.ofReal_one, one_pow, mul_one]
  have hCostNonneg : 0 ≤ cost := add_nonneg hRunChange.1 (mul_nonneg hLiftPrice (by linarith [hCost.1]))
  have hClose (v : Logical.E) (hv : ‖v‖ = 1) : ‖compared v - copied v‖ ≤ cost := by
    have hRest := (B.innerInput_unit y hy v hv).1
    have hReach := P₀.common.reached (R := B.R) hRunChange (B.innerInput y v)
    rw [hRest, mul_one] at hReach
    change ‖run (vacuum v) - install.pair (W₀ (vacuum v)) P₀.common.z‖ ≤ δ at hReach
    rw [← hInstalledVac v, ← hRun] at hReach
    have hPrice := (P₀.common.cost B.R hCost).number x (B.innerInput y v)
    rw [hRest, mul_one, ← hInstalled, ← show x.o = x.F.o from x.Q.vacuum] at hPrice
    have hNumber : StationSplitNumberBound x B.R (installed (vacuum v)) (1+A₀) :=
      hPrice.mono (add_le_add (stationUnitaryNorm installed) le_rfl)
    have hMoveBound : ‖moved (installed (vacuum v)) - installed (vacuum v)‖ ≤ liftPrice*(1+A₀) :=
      (hLift B.R _ hNumber).1
    change ‖moved (installed (vacuum v)) - evolution (vacuum v)‖ ≤ cost
    have hTriangle := dist_triangle (moved (installed (vacuum v))) (installed (vacuum v))
      (evolution (vacuum v))
    simp only [dist_eq_norm, norm_sub_rev (installed (vacuum v))] at hTriangle
    exact hTriangle.trans ((add_le_add hMoveBound hReach).trans_eq (add_comm _ _))
  have hLogicalClose (X : Op Logical) (hX : ‖X‖ ≤ 1) (u v : Logical.E)
      (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
      ‖⟪u,Ψ.pull X v⟫_ℂ - ⟪u,X v⟫_ℂ‖ ≤ ε := by
    let unread := B.R.left.pull (F₁.split.left.pull (R.split.left.pull X))
    have hReadNorm : ‖read.pull X‖ ≤ 1 := (pullNorm read.toOperation X).trans hX
    have hUnreadNorm : ‖unread‖ ≤ 1 := (pullNorm B.R.left.toOperation _).trans
      ((pullNorm F₁.split.left.toOperation _).trans ((pullNorm R.split.left.toOperation _).trans hX))
    have hCopyCost : ‖⟪copied u,read.pull X (copied v)⟫_ℂ -
        ⟪compared u,read.pull X (compared v)⟫_ℂ‖ ≤ 2*cost := by
      apply markRecovery_entryError _ hReadNorm
      · rw [compared.norm_map, hu]
      · rw [copied.norm_map, hv]
      · rw [norm_sub_rev]; exact hClose u hu
      · rw [norm_sub_rev]; exact hClose v hv
    have hSharpCost : ‖⟪W₀ (vacuum u),unread (W₀ (vacuum v))⟫_ℂ -
        ⟪V (vacuum u),unread (V (vacuum v))⟫_ℂ‖ ≤ 2*r := by
      rw [← markRecovery_phaseEntry z hz unread (V (vacuum u)) (V (vacuum v))]
      apply markRecovery_entryError _ hUnreadNorm
      · rw [norm_smul, hz, V.norm_map, vacuum.norm_map, hu, one_mul]
      · rw [W₀.norm_map, vacuum.norm_map, hv]
      · exact hSharp _ (B.innerInput_unit y hy u hu).2
      · exact hSharp _ (B.innerInput_unit y hy v hv).2
    have hExact : ⟪V (vacuum u),unread (V (vacuum v))⟫_ℂ = ⟪u,X v⟫_ℂ := by
      have hEntry := B.markEntry hQ T₁ F₁ R V hMove X u v y y
      rw [inner_self_eq_norm_sq_to_K, hy, RCLike.ofReal_one, one_pow, mul_one] at hEntry
      exact hEntry
    rw [hΨ]
    change ‖⟪u,sandwich copied.toContinuousLinearMap (read.pull X) v⟫_ℂ - ⟪u,X v⟫_ℂ‖ ≤ _
    rw [sandwichEntry, ← hExact]
    have hSharpCost' : ‖⟪compared u,read.pull X (compared v)⟫_ℂ -
        ⟪V (vacuum u),unread (V (vacuum v))⟫_ℂ‖ ≤ 2*r := by
      rw [hComparedEntry]
      exact hSharpCost
    have hTriangle := dist_triangle
      ⟪copied u,read.pull X (copied v)⟫_ℂ
      ⟪compared u,read.pull X (compared v)⟫_ℂ
      ⟪V (vacuum u),unread (V (vacuum v))⟫_ℂ
    simp only [dist_eq_norm] at hTriangle
    exact hTriangle.trans ((add_le_add hCopyCost hSharpCost').trans_eq (by dsimp [ε]; ring))
  have hComparison : ErrorLE full (isometry outerCode ∘ Ψ.pull) (2*cost) := by
    let left := compared.comp outerCode
    let right := copied.comp outerCode
    have hNorm : ‖left.toContinuousLinearMap - right.toContinuousLinearMap‖ ≤ cost := by
      apply ContinuousLinearMap.opNorm_le_of_unit_norm hCostNonneg
      intro v hv
      exact hClose (outerCode v) ((outerCode.norm_map v).trans hv)
    refine ⟨process read left, process read right, fun X => ⟨?_,?_⟩,
      (processedDistance read left right Set.univ).trans (mul_le_mul_of_nonneg_left hNorm zero_le_two)⟩
    · apply operatorDiag
      intro v
      change ⟪v,sandwich input.toContinuousLinearMap
        (pullOp W₀ (B.R.left.pull (F₁.split.left.pull (R.split.left.pull X)))) v⟫_ℂ =
        ⟪v,sandwich left.toContinuousLinearMap (read.pull X) v⟫_ℂ
      rw [sandwichEntry, sandwichEntry]
      change ⟪vacuum (outerCode v), pullOp W₀ _ (vacuum (outerCode v))⟫_ℂ =
        ⟪compared (outerCode v), read.pull X (compared (outerCode v))⟫_ℂ
      rw [hComparedEntry, ← W₀.inner_map_map (vacuum (outerCode v)) (pullOp W₀ _ (vacuum (outerCode v))),
        stationPull_apply, W₀.apply_symm_apply]
    · apply operatorDiag
      intro v
      change ⟪v,sandwich outerCode.toContinuousLinearMap (Ψ.pull X) v⟫_ℂ =
        ⟪v,sandwich right.toContinuousLinearMap (read.pull X) v⟫_ℂ
      rw [hΨ, sandwichEntry, sandwichEntry]
      change ⟪outerCode v,sandwich copied.toContinuousLinearMap (read.pull X) (outerCode v)⟫_ℂ = _
      rw [sandwichEntry]
      rfl
  obtain ⟨F,hF,hUnit⟩ := stationBandChannels Ψ hLogicalClose
  have hFactor : let e := stationBandBits k
      ∀ i h a b : k.Places → Shares.String k.s, ⟪ket i, Ψ.pull (mu a b) (ket h)⟫_ℂ =
        ∏ j, ⟪ket (e i j),(F j).pull (mu (e a j) (e b j)) (ket (e h j))⟫_ℂ := by
    intro e i h a b
    rw [hProd i h a b]
    exact Finset.prod_congr rfl fun j _ => (hUnit j _ _ _ _).symm
  exact stationBandCertified D₀ Φ Ψ F (by dsimp [ε]; positivity) hs hF hFactor
    (ErrorLE_triangle hFull hComparison)

end StationSharpRows

end QG.Scalar.Measurements.Stations
