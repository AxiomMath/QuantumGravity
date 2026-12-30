import QG.Scalar.Integration.ClockLines.RegisteredLineInstallation
import QG.Scalar.Integration.Experiments.RegisteredMarkedInstallation
import QG.Scalar.Integration.Experiments.RegisteredMarkedFamily
import QG.Scalar.Integration.Placement.RegisteredFixedBypass

/-! The two canonical products, old analysis and past trim on the
smaller chart. The same fixed summand has the chronological price
uniformly before choosing the incident dilation. -/

noncomputable section

namespace QG.Scalar.Integration.Marked.Opening

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation QG.Scalar.Binding
open RegisteredHead (OnStrips Mixed Rows fieldPrefix)
open Canonical.MovingProduct (Cell Old)
open OccupiedReserve (marked)
open MovingOldAnalysis (lineProjection)
open RegisteredClockBlocks (ofClock)
open Scattering.RadialRegistration (base)
open ChartRestriction (markedTable)

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {n : ℕ} {τ : ℝ}
    {S : PrivateSchedule.Schedule (elementaryInputs c).witness radiusCalibration τ}
    {T : PrivateBinding.Table S n} {O : RegisteredReserveInputs (.marked T)}
    (L : Opening O) (H : L.Bounds) (P : PrincipalFactors c)
    {axes : WeightedAxes} {m : ℕ → ℕ}
    (p : CutPlan (L.family H P).finalLaws axes m) (o : OperatingData completedHilbert)
    {s : ℝ} (hs : 0 < s) (hr : s ≤ (finalCut (L.family H P) p o).Q.cutoff.chart.radius)
    (hV : OnStrips (base c) n P.placement.map)
    (hZ : OnStrips (base c) n P.regular.map)

local notation "F" => L.family H P
local notation "X" => finalCut F p o
local notation "f" => registeredFactors F p o
local notation "Y" => ChartRestriction.cut X hs hr
local notation "g" => ChartRestriction.maps X hs hr f
local notation "S₀" => PrivateRegistered.schedule F p o S
local notation "T₀" => PrivateRegistered.table T F p o
local notation "T₁" => markedTable X hs hr S₀ T₀

include hV hZ in
/-- Both projections on the smaller chart act on the original source
and all the moving coefficients, with the installed inverse on the
untrimmed old image. -/
theorem restrictedProducts {packets : Packets X} {A : CollisionData}
    (R : Canonical.RadialProduct.Data packets A f)
    {J : ℝ} (d : Canonical.BH.HighClock X f J)
    (Z : ∀ a : Cell, Between (d.H a.dyad) (OccupiedSynthesis.E c n a))
    (hLine : ∀ a v, Z a (lineProjection d a v) = Z a v)
    (read : O.analyse = (ofClock F p o d).markedRead P.placement T Z) :
    let d' := ChartRestriction.clock X hs hr d
    let hC : 0 < S.C := (by norm_num : (0 : ℝ) < 3).trans_le S.constant
    ∃ K : FixedCompression.Completion (T₁).fixed g,
      let M := FixedCompression.assignment (T₁).fixed K
      let W := OccupiedReserve.product (marked T₁) K hC S.width
      let I := O.markedCarrierInstallation F p o hs hr rfl K
      M.fixed = T.fixed.fixed ∧ M.moving = T.fixed.moving ∧
      Nonempty (Canonical.BindingRanges.Binding M) ∧ RapidFixedPriceGraph Y M.fixed M.compressed ∧
      (∀ a, (W.row a).attach = PrivateMovingRows.attachment T.schedule a) ∧
      (∃ old : Old (MovingInstallation.oldImage I) W d',
        ∀ a u, old.analyse a u = (marked T₁).fromState K hC S.width a (Z a u)) ∧
      ∀ j v, O.Q j v = v → Canonical.LateRanges.pastTrim d' j v →
        M.moving ((g).occupied.symm v) = 0 := by
  intro d' hC
  obtain ⟨K₀, _, _, K, hM, b, _, _, rapid, attached⟩ :=
    restrictedBinding T F p o R rfl (L.fixed H P) hV hZ hs hr
  obtain ⟨old, value, _, trimmed⟩ :=
    O.restrictedOld F p o hs hr rfl rfl K hC d Z hLine read
  refine ⟨K, ?_, ?_, ⟨b⟩, rapid, attached hC, ⟨old, value⟩, trimmed⟩
  · rw [hM]
    exact PrivateRegistered.same_fixed T F p o
  · rw [hM]
    exact PrivateRegistered.same_moving T F p o

include hV hZ in
/-- The full final inverse at the restricted chart has the two-copy
price with the elementary fixed projection. The rest retains both
shifts and the positive clock turn, in chronological order. -/
theorem restrictedHead {packets : Packets X} {A : CollisionData}
    (R : Canonical.RadialProduct.Data packets A f)
    (strips : OnStrips (base c) n (fieldPrefix F)) {K : ℝ} (hK : 1 ≤ K)
    (rows : Rows c n K) {D : ℝ} (hD : 1 ≤ D) {v y : completedHilbert.E}
    (hy : Graph ((completedSectors.fock c.hbar).energy.power (23/15)) v y) :
    let u : completedHilbert.E := completedSectors.scaling D v
    let a : completedHilbert.E := (F).binding.map.symm ((fieldPrefix F).symm u)
    let head : completedHilbert.E := T.fixed.fixed a
    let rest : completedHilbert.E := (F).emission.map.symm ((F).occupied.map.symm ((F).clockRotation.map (a - head)))
    (Y).J.symm u = head + rest ∧ Mixed c head (4*K*(4/c.mass)^(23/15 : ℝ)*‖y‖) := by
  have h := L.fixed H P
  have hPlace : OnStrips X n (f).placement := hV
  have hReg : OnStrips X n (f).regular := hZ
  intro u a head rest
  have e : head = (T₀).fixed.fixed a :=
    DFunLike.congr_fun (PrivateRegistered.same_fixed T F p o).symm a
  unfold rest
  rw [e]
  exact RegisteredHead.marked_chronological T F p o R rfl (fun z => (h z).1)
    (fun z => (h z).2.1) (fun z => (h z).2.2)
    hPlace.eventually hReg.eventually hK rows strips hD hy

end QG.Scalar.Integration.Marked.Opening
