import QG.Scalar.Integration.Placement.RegisteredMarkedHead
import QG.Scalar.Integration.Charts.RegisteredMarkedRestriction

/-! The localized binding is installed using the three unmoved
identities of the chosen product. Both chains and the rapid graph
are retained when the common chart is restricted. -/

noncomputable section

namespace QG.Scalar.Integration.Marked

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation QG.Scalar.Binding Recognition
open RegisteredHead (OnStrips)
open QG.Scalar.Binding.OccupiedReserve (marked)
open ChartRestriction (markedTable)

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {n : ℕ} {τ : ℝ}
    {S : PrivateSchedule.Schedule (elementaryInputs c).witness radiusCalibration τ}
    (T : PrivateBinding.Table S n)
    {axes : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws axes m)
    (o : OperatingData completedHilbert)

local notation "X" => @finalCut c axes m F p o
local notation "f" => @registeredFactors c axes m F p o
local notation "S₀" => PrivateRegistered.schedule F p o S
local notation "T₀" => @PrivateRegistered.table c n τ S T axes m F p o

variable {packets : Packets (finalCut F p o)} {A : CollisionData}
    (R : Canonical.RadialProduct.Data packets A (registeredFactors F p o))
    (hBind : F.binding.map = (PrivateBinding.bind T).map)
    (hFixed : ∀ v, F.occupied.map (T.fixed.fixed v) = T.fixed.fixed v ∧
      F.clockRotation.map (T.fixed.fixed v) = T.fixed.fixed v ∧
      F.emission.map (T.fixed.fixed v) = T.fixed.fixed v)
    (hV : OnStrips (finalCut F p o) n (registeredFactors F p o).placement)
    (hZ : OnStrips (finalCut F p o) n (registeredFactors F p o).regular)

variable {s : ℝ} (hs : 0 < s) (hr : s ≤ (finalCut F p o).Q.cutoff.chart.radius)

local notation "Y" => ChartRestriction.cut X hs hr
local notation "g" => ChartRestriction.maps X hs hr f
local notation "T₁" => markedTable X hs hr S₀ T₀

include R hBind hFixed hV hZ in
/-- Retain the marker and levels of both installed chains. The physical
attachment of every row is the one chosen on the elementary carrier. -/
theorem restrictedBinding :
    ∃ K₀ : FixedCompression.Completion (T₀).fixed f,
    let M₀ := FixedCompression.assignment (T₀).fixed K₀
    ∃ b₀ : Canonical.BindingRanges.Binding M₀,
    RapidFixedPriceGraph X M₀.fixed M₀.compressed ∧
    ∃ K : FixedCompression.Completion (T₁).fixed g,
      let M := FixedCompression.assignment (T₁).fixed K
      M = ChartRestriction.marker X hs hr M₀ ∧
      ∃ b : Canonical.BindingRanges.Binding M,
        b.firstChain.level = b₀.firstChain.level ∧
        b.assignedChain.level = b₀.assignedChain.level ∧
        RapidFixedPriceGraph Y M.fixed M.compressed ∧
        ∀ hC : 0 < S.C, ∀ a, ((OccupiedReserve.product (marked T₁) K hC S.width).row a).attach =
          PrivateMovingRows.attachment T.schedule a := by
  have hO := fun v => (hFixed v).1
  have hC := fun v => (hFixed v).2.1
  have hE := fun v => (hFixed v).2.2
  have hPlace := @OnStrips.eventually c X n (f).placement hV
  have hReg := @OnStrips.eventually c X n (f).regular hZ
  let I := PrivateRegistered.install T F p o hO hC hE R hBind hPlace hReg
  have hprice₀ := PrivateRegistered.rapid T F p o hO hC hE R hBind hPlace hReg
  refine ⟨I.1, I.2.1, hprice₀, ?_⟩
  obtain ⟨K, hM, b, hfirst, hassigned, hprice, _⟩ :=
    ChartRestriction.markedReserve X hs hr S₀ T₀ I.1 I.2.1 hprice₀
  refine ⟨K, hM, b, hfirst, hassigned, hprice, fun _ a => ?_⟩
  exact (ChartRestriction.markedRows X hs hr S₀ T₀ a).trans
    (PrivateRegistered.same_attachment T F p o a)

end QG.Scalar.Integration.Marked
