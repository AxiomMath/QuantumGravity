import QG.Scalar.Dynamics.Einstein.Opening.OpeningCentre
import QG.Scalar.Dynamics.Einstein.Fluctuations.FittedPlacement
import QG.Scalar.Dynamics.Einstein.Fluctuations.RapidCharge

/-! Polynomial true-energy powers and rapid placement for shrinking openings. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Witness Boson Fields QG.Approximation
open QG.Geometry (freeEnergy)
open QG.Scalar.Geometry (energyData_zero xNorm_zero xNorm_eq_of_ae)
open private kick_toAmp from QG.Scalar.Dynamics.Einstein.MarkedWords.CutKick

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {c : Constants} {r₀ cap horizon : ℝ}
    (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon) {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)

local notation "X₀" => D.final F p o
local notation "W" => D.field F p o
local notation "E" => D.background F p o

/-- Each shrinking launch is the vacuum column in its fitted cut frame.
The installed frame has polynomial true-energy powers and rapid placement error. -/
theorem opening_placement (orders : QG.Scalar.Integration.RegisteredCutOrders X₀)
    {J : ℝ} (hProtect : Canonical.BH.protectedCentres W E J)
    (hLow : NewtonLowSquare (D.factors F p o) completedSectors J)
    {n : ℕ} (z : Fin n → Label) (L b : ℕ → ℝ) (u : ℕ → Label)
    (hL : Tendsto L atTop atTop) (hp : ∀ k, 0 < L k) (hb : Tendsto b atTop (𝓝 0))
    (hu : ∀ k, u k ∈ Submodule.span ℝ (range z) ∧ freeEnergy (u k) = 1 ∧
      0 < b k ∧ smallData D.s (b k • u k)) :
    let v (k : ℕ) := launch W (b k • u k) (L k)
    PolynomialColumn (X₀).D.energy L v ∧ ∀ a > (0 : ℝ), ∀ᶠ k in atTop,
      ‖v k - unplacedFrame W (D.factors F p o) (L k) (energyData c (b k • u k)) (X₀).o‖ ≤
        L k ^ (-a) := by
  intro v
  let a (k : ℕ) := b k • u k
  let K := insert (0 : Label) (range a)
  have ha (k : ℕ) : a k ∈ K := mem_insert_of_mem _ (mem_range_self k)
  have hK : IsCompact K := opening_shrinking_compact z b u hb fun k => ⟨(hu k).1, (hu k).2.1⟩
  have hSpan : K ⊆ Submodule.span ℝ (range z) := by
    intro x hx
    rcases mem_insert_iff.mp hx with rfl | ⟨k, rfl⟩
    · exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (hu k).1
  have hSize : ∀ x ∈ K, xNorm 6 (energyData c x) ≤ D.δ := by
    intro x hx
    rcases mem_insert_iff.mp hx with rfl | ⟨k, rfl⟩
    · rw [energyData_zero, xNorm_zero]
      exact D.entranceSize.1.le
    · exact (D.entrance _ (hu k).2.2.2).2.1
  let d (k : ℕ) : History := [(a k, 0)]
  let U : Set History := (fun x : Label => [(x, (0 : ℝ))]) '' K
  have hGood : Canonical.GoodFamily E U := opening_goodFamily E z K hK hSpan D.entranceSize hSize
  have hd (k : ℕ) : d k ∈ U := mem_image_of_mem _ (ha k)
  have hm (k : ℕ) : Mark (d k) (d k) := by
    exact Or.inr ⟨0, by simp [d], 0, ⟨le_rfl, zero_le_one⟩, by simp [d, prefixAt]⟩
  let y (k : ℕ) := energyData c (a k)
  have hCentre : FittedCentre c L y := by
    exact fittedCentre_opening c z hL hb fun k => ⟨(hu k).1, (hu k).2.1⟩
  have hClose : Tendsto (fun k => xNorm 6 (y k - Canonical.follow E (d k))) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr
    intro k
    have hAe : Canonical.follow E (d k) =ᵐ[MeasureTheory.volume] y k := by
      have hInit := ((E).evolution (y k) D.δ (hCentre.smooth k) (hSize _ (ha k))
        ⟨D.entranceSize.1, D.entranceSize.2.le⟩).1.1
      simpa only [d, Canonical.follow, List.foldl_cons, List.foldl_nil, zero_add, y] using hInit
    rw [xNorm_eq_of_ae 6 (EventuallyEq.rfl.sub hAe), sub_self, xNorm_zero]
  have hθ : (X₀).θ.boundary = (lateShear c).boundary completedSectors whiteBasis := rfl
  have hF : (X₀).F = completedSectors.fock c.hbar := rfl
  have hJ : (X₀).J (X₀).o = (X₀).o := F.finalLaws.field.1
  have hAssign : Assigned X₀ (D.factors F p o) :=
    (F.finalLaws.registeredAssignment p o (QG.Scalar.Integration.registeredFactors F p o) rfl rfl).1.2.2
  have ho : (X₀).o = completedSectors.vac :=
    (show (X₀).o = (X₀).F.o from (X₀).Q.vacuum).trans (by rw [hF]; rfl)
  have hv : JointColumn (completedSectors.jointEnergy c.hbar 1) L (fun _ => (X₀).o) := by
    rw [ho]
    exact JointColumn.vacuum completedSectors c.hbar hL
  have hLaunch (k : ℕ) : cutFrame W (L k) (y k) (X₀).o = v k := by
    simp only [cutFrame, LinearIsometryEquiv.trans_apply, cutEntry_vacuum hJ (hp k),
      y, kick_toAmp, v, launch, a]
  constructor
  · simpa only [hLaunch] using cutFrame_true_powers W hθ hF orders hL hCentre.moments hv
  · simpa only [hLaunch] using
      cutFrame_placement W hAssign hθ hF hProtect hLow hGood hL hp hd hm hCentre hClose hv

end QG.Scalar.Dynamics.Einstein
