import QG.Scalar.Measurements.Stations.Readout.StationSharpMask
import QG.Scalar.Measurements.Stations.Readout.StationSharpLists
import QG.Scalar.Measurements.Stations.Readout.StationSharpRate

/-! Joint calibrated alignment on the physical bare input ball. -/

noncomputable section
namespace QG.Scalar.Measurements.Stations

open Filter QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.ScalarModel.Stations (Record)
open scoped Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {S : History → Tangent} {F : Geometry.EinsteinFlow c}

/-- On one record, the same near unitary serves every receiver decoder
and every port for which all radii are enabled. The estimate is uniform
over the whole bare ball, with arbitrary idle and the actual fitted offset. -/
theorem stationSharpInstalled (hF : QG.Scalar.Integration.PilotBounds F e S)
    {b γ G R : ℝ} (hb : 0 < b) (hγ : 0 < γ) (hG : 0 ≤ G) (hR : 0 ≤ R)
    {n : ℕ} (hn : 14 ≤ n) :
    ∃ K ≥ (1:ℝ), ∀ᶠ N : ℕ in atTop, ∀ {χ : Test} {H : Harmonics}
      {P : Prior e χ b H} {k : Scale N} (A : Slots P k),
    k.level = n → (A.layout.rows:ℝ) ≤ γ*N → (k.cols:ℝ)*k.s ≤ γ*(N:ℝ)^2 →
    let h := fun (θ : P.box) i s => (P.right θ.val θ.property).f (A.rowSample θ i s)
    (∀ θ, stationBoundedAxesOn N b G (h θ)) → StationVaryArray S P N R h →
    ∀ {w : Field x} {L C : ℝ} {C₅ : Encoder} {E : Code k C₅} {T : PilotPlan w P N L C}
      {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
      {β : P.box} {Y : Hilbert} (Z : StationSharpRows D W β Y),
    (W β).approximationError ≤ pilotDecay N 6 → D.approximationError ≤ pilotDecay N 6 →
    ∀ (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis),
    ∀ hx : x.θ.boundary = sh.boundary sectors basis,
    ∀ r : ↥T.records, ‖(T.estimate r.val).val-β.val‖ ≤ pilotDecay N (31/8) →
    ∃ V : Mask → Unitary Y Y,
      (∀ mask, Z.Transfers mask r.val r.property (V mask) ∧
        ∀ y ∈ Z.inputs, ‖V mask y - Z.received mask r.val r.property y‖ ≤
          K*(pilotDecay N (3/2) + pilotDecay N (-5/2)*‖(T.estimate r.val).val-β.val‖)) ∧
      (¬D.vetoed five r.val → ∀ mask,
        Z.RawAligned sh sectors basis hx mask r (V mask) (V five)) := by
  let M := Real.sqrt 2*(G+1)
  have hM : 1 ≤ M :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (by norm_num))
      (le_add_of_nonneg_left hG)
  obtain ⟨K₀,hK₀,lists⟩ := stationSharpLists hF
  obtain ⟨H₀,hH₀,align⟩ := stationSharpAlignment hn hM
  obtain ⟨K,hK,rate⟩ := stationSharpRate hb hγ hK₀ hR hM hH₀
  refine ⟨K,hK,?_⟩
  filter_upwards [rate] with N bound
  intro χ H P k A hLevel hRows hCols h hAxes hVary w L C C₅ E T D W β Y Z hW hD
    sh sectors basis hx r hGood
  obtain ⟨δ,hδ,h₀,h₁,hCount,hCount',hSmall,hTri,hCost,hPrice⟩ :=
    bound A.layout hRows hCols hW hD (norm_nonneg _) hGood
  obtain ⟨d,f,u,u₀,v,v₀,hf,hI,hu,hv,hU,hU₀,hV₀,hRow,hMix,h₁',h₂',h₃',h₄',hDiff,hDiff'⟩ :=
    lists D W Z.scale hG hAxes hVary r.val r.property β hδ.1 h₀ h₁
  have hSize : Real.sqrt 2*(G+δ) ≤ M :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl hδ.2) (Real.sqrt_nonneg _)
  choose V hTransfer hClose hAxes' using fun mask =>
    align Z hLevel sh sectors basis hx mask r.val r.property f hf hI u u₀ v v₀ hu hv
      hU hU₀ hV₀ hRow hMix (h₁'.trans hSize) (h₂'.trans hSize) (h₃'.trans hSize) (h₄'.trans hSize)
      hDiff hDiff' N hCount hCount' hSmall hTri hCost
  refine ⟨V,fun mask => ⟨hTransfer mask,fun y hy => (hClose mask y hy).trans hPrice⟩,?_⟩
  intro hPass mask
  exact Z.raw_aligned sh sectors basis hx mask r hPass hV₀ _ _ (hAxes' mask) (hAxes' five)

end QG.Scalar.Measurements.Stations
