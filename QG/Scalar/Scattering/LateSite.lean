import QG.Scalar.Scattering.RegisteredSoft
import QG.Scalar.Scattering.LateTime.Groups.LateOrdinaryRows
import QG.Scalar.Integration.Experiments.RegisteredDatedFloor
import QG.Scalar.Integration.Operations.RegisteredBaseClock
import QG.Scalar.Laboratory.NewtonBindingTail
import QG.Scalar.Laboratory.Newton.Flow.NewtonSelectWord
import QG.Scalar.Laboratory.Newton.Flow.NewtonWordFrame

/-! A physical realization for the local scattering tests. Use the
selected Newton word and the marked binding at the same schedule.
Choose the upper continuation on the signed field units of this word. -/

noncomputable section
open Filter Set
open scoped Topology NNReal

namespace QG.Scalar.Scattering.RadialRegistration

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation ParticleCalibration Fields QG.Scalar.Integration QG.Scalar.Laboratory
open RegisteredSplitting RegisteredSplitting.ColourSeries RegisteredNearby RegisteredContinuation
open AnnularFrame
open private pairSchedule from QG.Scalar.Scattering.RegisteredBookPair
open private square_interval from QG.Scalar.Integration.Experiments.RegisteredDatedFloor

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

private theorem late_binding (c : Constants) :
    ∃ (τ : ℝ) (sched : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ)
      (N : ℕ) (T : QG.Scalar.Binding.PrivateBinding.Table sched N), ∃ e > (0 : ℝ),
      ∀ v, boundedEnergy (base c) e v → (QG.Scalar.Binding.PrivateBinding.bind T).map v = v := by
  obtain ⟨sched,_⟩ := QG.Scalar.Binding.PrivateSchedule.exists_schedule (elementaryInputs c).witness
    QG.Scalar.Binding.radiusCalibration (τ := 1/2048) (by norm_num) le_rfl Nat.succ
  obtain ⟨_,_,_,_,tables⟩ := Marked.eventually_tables c sched.width sched
  obtain ⟨e,he,hcap⟩ := square_interval c (J := 1) one_pos one_pos
  obtain ⟨N,⟨T,_⟩,hN⟩ := (tables.and (SquareCap.eventually_markedRows c
    (Real.sqrt (1/2)) (Real.sqrt_nonneg _))).exists
  exact ⟨_,sched,N,T,e,he.1,fun v hv => (hN T (hcap v hv)).2.2.2⟩

set_option maxHeartbeats 4500000 in
/-- Choose the adjusted data with their degree prices, rotation, upper
clock, physical word, field tail and six simultaneous energy identities.
The two cut plans and their operating data are still free. -/
theorem exists_late_site (c : Constants) :
    ∃ (A : CollisionData) (τ : ℝ) (D : SmoothMixedCollision c A τ),
      A.adjust = 0 ∧
      (∀ {x : Realized c} (p : Packets x), LateOrdinaryRows p (adjusted A D.adjustment)) ∧
    ∃ S : Selection c (adjusted A D.adjustment), FittedFieldAction S.fit ∧
    ∃ (σ : ℝ) (table : Table c),
      Nonempty (Calibration c S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower table) ∧
    ∃ U : Canonical.UpperClock.Data S.design (physicalReserveData S.core.fullSignedRealization
      S.blocks (trialPhysicalLogCutoff c) S.reserve), U.fit = S.fit ∧
    ∃ (n j₀ : ℕ) (cube : WickVertexCubeFamily n) (ε : ℝ)
      (_Z : Choice c cube 25 ε j₀ S.design.windows)
      (Q V B K O E : FactorMap (elementaryBoundary c)), FieldTail Q V B K O E ∧
    ∃ e > (0 : ℝ), ∀ Y ∈ [E.map,O.map,K.map.symm,B.map,V.map,Q.map],
      ∀ v, boundedEnergy (base c) e v → Y v = v := by
  obtain ⟨cap,_,hcap,_,hrows⟩ := late_ordinary_ceilings (fun _ => 1) (fun _ => one_pos)
  obtain ⟨D₀⟩ := exists_registeredSlab c zero_lt_one zero_lt_one zero_lt_one
  have half : (1/2:ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  obtain ⟨A,τ,D,h₀,_,hsizes,_,_,_,_,_,_,visible,_,_,_,_,_,_,select⟩ :=
    newton_select_word c D₀ (1/2) 1 half one_pos cap hcap
      1 1 1 1 one_pos one_pos one_pos 1 1 one_pos one_pos
      (fun j i => registeredClockGrowth (j+i)) pairSchedule registeredClockGrowth registeredClockGrowth
      registeredClockGrowth_slow.1 registeredClockGrowth registeredClockGrowth_slow.2.2
      half.1 half.1 half 1 1 16 16
  obtain ⟨S,Z,Y,_,_,_,_,hm,hh,hLayer,_,act,_,calibration,words⟩ :=
    select (fun j => (2:ℝ)^(-(j:ℝ))) (fun j => (2:ℝ)^(4*j))
      (fun _ => ⟨by positivity,le_rfl⟩) (fun _ => le_rfl)
  obtain ⟨cal⟩ := calibration 1
  obtain ⟨_,_,N,T,e,he,hfixed⟩ := late_binding c
  let s := registeredBaseClock N registeredClockGrowth registeredClockGrowth
    registeredClockGrowth_slow registeredClockGrowth_slow registeredClockGrowth_aperture
  obtain ⟨_,⟨_,choose⟩,_⟩ := ((words s).and (eventually_ge_atTop N)).exists
  obtain ⟨d,d',_,place⟩ := choose (fun _ => ∅) (fun _ => isCompact_empty) (fun j => 4+j)
    (fun j => ((2:ℝ)^j)⁻¹) (fun _ => by positivity)
  obtain ⟨_,word,_⟩ := place d d' le_rfl le_rfl
  let Q := outerWord word.U₀ word.Ug word.Sa word.Ss word.R
  obtain ⟨I,hI,tail⟩ := newton_binding_tail word T
  have compact₀ : ∀ _ : ℕ, PrecompactUnitaryFamily
      (∅ : Set (Unitary completedHilbert completedHilbert)) := by
    intro _ v
    rw [image_empty]
    exact isCompact_empty.totallyBounded
  obtain ⟨U,hU,_⟩ := newton_word_frame S cal (Z.regular Q) I (QG.Scalar.Binding.PrivateBinding.bind T) I I I
    (fun j => j+1) (fun _ => ∅) Nat.succ Nat.succ Nat.succ compact₀ hm hh 1 Nat.one_pos hLayer
  refine ⟨A,τ,D,h₀,fun p => hrows _ (fun j => (hsizes j).le) p,S,act,1,_,⟨cal⟩,U,hU,
    _,_,_,_,Z,Q,I,_,I,I,I,tail,?_⟩
  have hlow := word.bands.low
  have hb : 0 < c.mass := planck_pos c
  refine ⟨min e (c.mass * r visible / 2 / 2),lt_min he ?_,?_⟩
  · unfold r
    positivity
  intro Y hY v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hY
  rcases hY with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hI]; rfl
  · rw [hI]; rfl
  · rw [hI]; rfl
  · exact hfixed v (boundedEnergy_mono (min_le_left _ _) hv)
  · rw [hI]; rfl
  · exact (hlow v (boundedEnergy_mono (min_le_right _ _) hv)).1

end QG.Scalar.Scattering.RadialRegistration
