import QG.Scalar.Scattering.PhysicalRadialFit
import QG.Scalar.Scattering.RadialRegistrationFactor
import QG.Scalar.Scattering.AnnularFrames.CellContinuationClock

/-! The signed comparison on the elementary boundary. Choose the
calibration on the selected windows before specifying the continuation
lists. Registration and the operating schedule come last. -/

noncomputable section
open Set Filter
namespace QG.Scalar.Scattering.RadialRegistration
open ScalarModel Witness Boson QG.Approximation Canonical RadialDelay AnnularFrame

/-- Data fixed before the finite continuation tests. The lower insertion
and the Einstein fit use the same adjusted collision spectrum. -/
structure Selection (c : Constants) (A : CollisionData) where
  core : FullCollisionCoreBounds (packets (base c)) A
  ceilings : Ceilings core.fullSignedPackets A
  gain : LowerGainOrdinaryRows core.fullSignedPackets A
  separation : WindowSeparation A c
  deflection : DeflectionLaw core.fullSignedPackets A
  mesh : RadialDelay.UpperMesh
  design : Design c mesh
  blocks : CellReserve.Blocks mesh
  reserve : 1 ≤ blocks.Eres
  low : LowerClock.Data core.fullSignedPackets A (trialPhysicalLogCutoff c)
    canonicalActiveBands (c.mass * mesh.B)
  fit : UpperClock.Fit design
    (physicalReserveData core.fullSignedRealization blocks (trialPhysicalLogCutoff c) reserve)
  bounds : ∀ U : UpperClock.Data design
    (physicalReserveData core.fullSignedRealization blocks (trialPhysicalLogCutoff c) reserve),
    U.fit = fit → PhysicalRadialBounds low U

set_option maxHeartbeats 1800000 in
/-- Retain the unadjusted datum for the separate fit. All later profiles,
mesh prices, and admissible delay widths can be chosen after its
smooth adjustment. -/
theorem exists_selection (c : Constants) (T₀ cap : ℝ) (hT₀ : T₀ ∈ Ioo (0 : ℝ) 1)
    (hcap : 0 < cap) (budget : ℕ → ℝ) (hb : ∀ n, 0 < budget n)
    (μ contact g C₀ : ℝ) (hμ : 0 < μ) (hg : 0 < g) :
    ∃ A : CollisionData, A.χ = step ∧ A.μ = μ ∧ A.contact = contact ∧ A.fixedPoint = g ∧
      A.bump = ⇑bump ∧ A.adjust = 0 ∧ A.ratio = ratio ∧
      (∀ n, A.R n < budget n) ∧ max (A.R 5) A.Rs < cap ∧
      ∃ T < T₀, ∃ D : SmoothMixedCollision c A T,
      let B' := adjusted A D.adjustment
      OrderedChargeEquation c B' ∧
      ∃ a₀ > (0 : ℝ), ∃ B₀ > (0 : ℝ), ∀ {a : ℝ}, a ∈ Ioc 0 a₀ →
      ∀ (price : ℕ → ℕ → ℝ),
      ∃ b : ℕ → ℕ, Monotone b ∧ Tendsto b atTop atTop ∧
        (∀ j ≥ 1, b (j+1) ≤ b j + 1) ∧
        (∀ᶠ j in atTop, b j ≤ j ∧
          ∀ i ≤ b j, |price (b j) i| ^ (b j * b j) ≤ Real.log (j : ℝ)) ∧
      ∀ (L cost : ℕ → ℝ), (∀ᶠ j in atTop, 0 < L j) →
      ∀ {B εM high δ carrierStart : ℝ}, B ∈ Ioc 0 B₀ → 0 < εM → B < high →
        δ ∈ Ioo 0 1 → 0 < carrierStart → ∀ (fastStart : ℕ) (floor : ℝ),
      ∃ W : Windows, W.high = high ∧ W.δ = δ ∧ W.fastStart = fastStart ∧
        (∀ r, 3 ≤ W.stage r) ∧
      ∀ (d R : ℕ → ℝ), (∀ n : ℕ, d n ∈ Ioc (0 : ℝ) ((2 : ℝ)^(-(n : ℝ)))) →
        (∀ n : ℕ, (2 : ℝ)^(4*n) ≤ R n) → ∀ α ∈ Ioo (0 : ℝ) 1,
      ∃ S : Selection c B', S.mesh.B = B ∧ S.mesh.ε = εM ∧ S.design.windows = W ∧
        S.design.d = d ∧ S.design.D = R ∧ S.blocks.a = a ∧ floor < S.blocks.Eres ∧
        16 ≤ S.blocks.Eres ∧ 16/a ≤ S.blocks.Eres ∧
        (∀ r ≥ S.blocks.Eres, (W.stage r : ℝ) ≤ 1 + Real.log (1+r)) ∧
        (∀ r ≥ CellRegion.scale S.blocks.trialPower, cost (W.stage r) ≤ r) ∧
        S.fit.region.carrierStart = carrierStart ∧
        PhysicalFittedMatch S.fit α ∧ FittedCountBound S.fit := by
  obtain ⟨A,hχ,hu,hc,hg',hβ,h0,hρ,hR,hcap',T,hT,D,hcharge,hdata⟩ :=
    exists_smoothRadialCollision c T₀ cap hT₀ hcap budget hb μ contact g hμ hg
  obtain ⟨h,hr,_,_,hCeil,hSep,hDef⟩ := hdata (packets (base c))
  obtain ⟨a₀,ha₀,B₀,hB₀,hFit⟩ := h.exists_physicalRadialFit hr C₀
  refine ⟨A,hχ,hu,hc,hg',hβ,h0,hρ,hR,hcap',T,hT,D,hcharge,a₀,ha₀,B₀,hB₀,?_⟩
  intro a ha price
  obtain ⟨b,hb₁,hb₂,hb₃,hb₄⟩ := exists_slowReserveIndex price
  refine ⟨b,hb₁,hb₂,hb₃,hb₄,?_⟩
  intro L cost hL B εM high δ carrierStart hB hε hh hδ hC fastStart floor
  obtain ⟨M,W,C,hRes,Y,hMB,hMε,hWh,hWδ,hWf,hCa,hFloor,h16,hSoft,hstage,hslow,hcost,_,_,hF⟩ :=
    hFit ha b hb₂ (hb₄.mono fun _ h' => h'.1) L cost hL hB hε hh hδ hC fastStart floor
  refine ⟨W,hWh,hWδ,hWf,hstage,?_⟩
  intro d R hd hR' α hα
  let design : Design c M := { physicalDelayDesign c M W with
    d := d, D := R, d_bounds := hd, D_bounds := hR' }
  obtain ⟨F,hcarrier,hphysical,hcount,_,hbounds⟩ := hF design rfl α hα
  exact ⟨⟨h,hCeil,hr.gain,hSep,hDef,M,design,C,hRes,Y,F,hbounds⟩,hMB,hMε,rfl,rfl,rfl,
    hCa,hFloor,h16,hSoft,hslow,hcost,hcarrier,hphysical,hcount⟩

namespace Selection
variable {c : Constants} {A : CollisionData} (S : Selection c A)
local notation "X" => S.core.fullSignedRealization
local notation "V" => physicalReserveData X S.blocks (trialPhysicalLogCutoff c) S.reserve

set_option maxHeartbeats 1600000 in
/-- Close the six factors on both signed lists. Any subsequent placement
using this radial factor inherits the physical radial product, signed
generator, deflection, both ends and both joint graph estimates. -/
theorem exists_factor {massFloor : ℝ} (hm : S.mesh.B < massFloor)
    (hh : S.mesh.B < S.design.windows.high) (first : ℕ) (hfirst : 0 < first)
    (hStart : (2 : ℝ)^(first+1) ≤ S.design.windows.high)
    {ι : Type*} (N : ℕ → ℕ) (T : ℕ → Bool → ι → ℕ → Op completedHilbert)
    (K : ℕ → Bool → Set completedHilbert.E)
    (hK : ∀ i b, TotallyBounded (K i b))
    (hN : ∀ i k, k < N i → ∀ b a, ‖T i b a k‖ ≤ 1)
    (hT : ∀ i k, k < N i → ∀ v,
      TotallyBounded (range (fun q : Bool × ι => T i q.1 q.2 k v))) :
    ∃ U : UpperClock.Data S.design V, ∃ b : PhysicalRadialBounds S.low U,
      let high := S.design.windows.high
      let G := U.frame
      let Y := U.fit.map.trans S.low.apply
      let W := G.injection.profile
      U.fit = S.fit ∧ G.massFloor = massFloor ∧ G.high = high ∧ W.firstLayer = first ∧
      (∀ i k : ℕ, ContDiff ℝ k (W.wave i)) ∧
      (∃ D, G.Qa = fittedPolynomialProjection S.fit massFloor high D) ∧
      G.Jw * G.Qa = (physicalSourceInjection G (trialPhysicalLogCutoff c)).map * G.Qa ∧
      (∀ j u, u ∈ fittedContinuationList S.fit j N T K →
        ‖fittedSourceCut S.fit massFloor high j u - cellProjection X S.mesh j (G.Qa u)‖ <
          Real.exp (-((2 : ℝ)^fittedCellLayer S.mesh j))) ∧
      (∀ i (E : ℝ), E ∈ Ico ((2 : ℝ)^i) (2^(i+1)) →
        ∀ u, W.atEnergy E u ≠ 0 → ∀ v ∈ signedContinuationList (x := X) i (N i) (T i) (K i),
          ‖((Y.trans ((X).F.boost (rotationlessBoost u))).trans Y.symm).symm v - v‖ <
            Real.exp (-((2 : ℝ)^i))) ∧
      ∀ (F : FactorFamily (elementaryBoundary c)), F.radial = factor S.core b →
        ∀ {P : WeightedAxes} {m : ℕ → ℕ} (plan : CutPlan F.finalLaws P m)
          (o : OperatingData completedHilbert),
        let ops := operating S.core o
        Installed (atCut F plan ops S.core.fullSignedPackets) A (QG.Scalar.Integration.registeredFactors F plan ops) := by
  obtain ⟨U,hU,hG,hH,hW,hsm,hQ,hJ,_,hsource,hboost⟩ :=
    exists_upperContinuationData S.core S.fit hm hh S.reserve first hfirst hStart S.low.apply
      N T K hK hN hT
  let b := S.bounds U hU
  exact ⟨U,b,hU,hG,hH,hW,hsm,hQ,hJ,hsource,hboost,
    fun F hF _ _ plan o => install S.core b S.ceilings S.separation S.deflection F hF plan o⟩

end Selection

end QG.Scalar.Scattering.RadialRegistration
