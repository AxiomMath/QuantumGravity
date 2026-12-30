import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorComparison
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorRawVacuum
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorThinning
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerPortLayout

/-! The canonical stationary partner walk on the installed augmented
body, with both transmissions and strong exits on that body. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical Topology ComplexConjugate InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic.StationaryExterior

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
variable {s : IdleLaw.Setting} {d : Mesh s}
variable {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
variable {P : PartnerPorts.Data x H F d D}
variable (G : StationaryContactData d) (A : Allocation d) (B : StationaryPartnerDesign P)
variable (E : ExteriorFallbackMargins d)
variable (hmargin : 3 * (P.C * PartnerPorts.bandScale s) + (7/2 : ℝ) * spacing s ≤ threshold s)
variable (decay : ∀ m > 0, Tendsto (fun n : ℕ =>
  ‖visitVacuumMatrix d (stationaryGates G A F) m ^ n‖) atTop (𝓝 0))

include B in
private theorem usedCrossing {m : ℕ} (hm : m ∈ stationaryUsed d)
    (j : Fin (dimension d m)) (e : PartnerWalk.Edge d)
    (h : PartnerWalk.crossing s m e.level)
    (hc : (stationaryGatesWithExterior (F := F) G A E).C e.address (m,j.val,0) ≠ 0) :
    PartnerPorts.crosses s m := by
  rw [stationaryGatesWithExterior_vacuum_unchanged G A E (fun he => exteriorFallback_not_used he hm)] at hc
  exact stationaryUsed_crossing_edge P.spacingPositive B.crossingLow hm j e h hc

include B in
private theorem usedCrossingBands {m : ℕ} (hm : m ∈ stationaryUsed d ∨ mass s m ≤ threshold s)
    (j : Fin (dimension d m)) (e : PartnerWalk.Edge d)
    (h : PartnerWalk.crossing s m e.level)
    (hc : (stationaryGatesWithExterior (F := F) G A E).C e.address (m,j.val,0) ≠ 0) :
    PartnerWalk.disjointLines P e.word.val := by
  have hu := hm.resolve_right h.1.not_ge
  rw [stationaryGatesWithExterior_vacuum_unchanged G A E (fun he => exteriorFallback_not_used he hu)] at hc
  exact stationaryPartnerCrossing_disjoint P G A B.lengthPositive B.ordinaryPorts B.partnerLower
    B.partnerUpper m j e.address h hc

private theorem portsPositive : ∀ ν ∈ P.usedWords, ∀ i ∈ ν.support, 0 < i.2 := by
  intro ν hν i hi
  have h := P.usedLines ν hν i hi
  have hcenter : mass s i.2 ∈ PartnerPorts.portBand d i.2 := by
    rw [partnerPortBand_eq_cell d P.spacingPositive]
    exact ⟨by linarith [P.spacingPositive], by linarith [P.spacingPositive]⟩
  have hlo := (P.bands i.2 h hcenter).1
  have hb : 0 < PartnerPorts.bandScale s / P.C := by
    unfold PartnerPorts.bandScale r
    exact div_pos (by positivity) (by linarith [P.large])
  have hm : 0 < mass s i.2 := hb.trans_le hlo
  exact Nat.cast_pos.mp (pos_of_mul_pos_left hm P.spacingPositive.le)

/-- The actual canonical partner walk, using the same stationary
gate, grid, physical slot and spectator in every field. -/
def data :
    PartnerWalk.Data (walk (x := x) (H := H) G A E decay) P := by
  let Y := walk (x := x) (H := H) G A E decay
  let U₀ := comparison G A B E hmargin decay
  let U₁ := transmitted G A B E hmargin decay
  let S := partnerBodyFree x d D Y.S
  let U := U₀.map.trans S
  let Uphys := U₁.map.trans S
  have exits := both_exits G A B E hmargin decay
  let out := exits.choose
  let outPhys := exits.choose_spec.choose
  refine {
    K := partnerBodyHilbert x d D
    body := partnerBody x d D
    empty := partnerEmpty x d D
    ground := partnerBody_ground x d D
    invalid := partnerBody_invalid x d D
    isometry := partnerBody_norm x d D
    separate := partnerBody_separate x d D
    dense := partnerBody_dense x d D
    energy := partnerGridEnergy x d D
    grid := partnerGridEnergy_column x d D
    comparison := U₀
    physical := U₁
    used := stationaryUsed d
    usedCrossings := fun _ h => usedCrossing G A B E h
    portsPositive := portsPositive (P := P)
    crossingBands := fun _ h => usedCrossingBands G A B E h
    normalized := partnerAppend_normalized Y P
    vacuumColumn := fun _ h => vacuumColumn G A B E hmargin decay h
    unused := ?_
    coherentReturn := stationaryPartnerReturn G A F
    originalVacuum := ?_
    physicalVacuum := fun m h j k a b ha hb =>
      transmitted_vacuum_crossing G A B E hmargin decay h (j,⟨a,ha⟩) (k,⟨b,hb⟩)
    physicalNonempty := coefficient_crossing_nonempty G A B E hmargin decay
    outside := coefficient_other G A B E hmargin decay
    compareVacuum := fun m h v hv => compareVacuum G A B E hmargin decay h v hv
    Sfull := S
    free := partnerBodyFree_column x d D Y.S
    U := U
    visit := fun _ => rfl
    Uphys := Uphys
    visitPhys := fun _ => rfl
    out := out
    exitWave := exits.choose_spec.choose_spec.1
    outPhys := outPhys
    exitWavePhys := exits.choose_spec.choose_spec.2
    circle := visitCircle U
    spectral := ⟨visitCircle_branch U,visitCircle_cis U⟩
    circlePhys := visitCircle Uphys
    spectralPhys := ⟨visitCircle_branch Uphys,visitCircle_cis Uphys⟩ }
  · intro m hm hu
    obtain ⟨hd,j,z,w,hw,_,_,h⟩ := selected_mono G A B E hmargin decay (fun _ => 1)
      (fun _ => ⟨zero_le_one,le_rfl⟩) (exteriorFallback_of_unused B hm hu)
    exact ⟨hd,j,z,w,hw,h⟩
  · intro m h j k a b ha hb
    change (contact G A B E hmargin decay (fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩)).coefficients
      (PartnerWalk.emptyAddress m j a) (PartnerWalk.emptyAddress m k b) = _
    exact (vacuum_read G A B E hmargin decay _ _ m (j,⟨a,ha⟩) (k,⟨b,hb⟩)).trans
      (stationaryExteriorPartnerLevels_crossing G A B E hmargin _ _ h (j,⟨a,ha⟩) (k,⟨b,hb⟩))

end QG.Scalar.Microscopic.StationaryExterior
