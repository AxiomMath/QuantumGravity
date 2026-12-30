import QG.Scalar.Integration.SlowRows.RegisteredRadialEnds
import QG.Scalar.Scattering.LowerClock.LowerClockFullEnds
import QG.Scalar.Scattering.LowerClock.LowerClockDataEnds
import QG.Scalar.Scattering.LowerClock.LowerClockEnergySupport

/-! The signed lower splice on the already installed radial factor. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Integration

open ScalarModel Witness Boson QG.Approximation QG.Recognition QG.Spectral
open QG.Canonical QG.Canonical.RadialGroup QG.Scalar.Scattering

open private totalEntry_value_unique from QG.Scalar.Scattering.LowerClock.LowerClockSpliceEntry

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

/-- The unadjusted radial band entries sum to the prescribed Wick form on the same
energy and count gate and on every finite test. -/
def LowerRadialBareEntries (p : Packets x) (A : CollisionData) (d : ActiveBands.Data) (B : ℝ) : Prop :=
  ∀ N (u v : collisionCoreSubmodule x), finiteCount x N u → finiteCount x N v →
    HasSum (fun b =>
      ∑ a ∈ Finset.Icc 2 N, ∑ s ∈ Finset.Icc 2 N, ∑ n ∈ Finset.range (min a s - 1),
        RadialForms.lifted x
          (RadialForms.entry p (ActiveBands.block d A c b (a-n) (s-n))) n
          (LowerClock.cut x B N u) (LowerClock.cut x B N v))
      (liftElement p (prescribedBlock A c true) N (LowerClock.cut x B N u) (LowerClock.cut x B N v))

private theorem wave_eq_of_operator_eq {H : Hilbert} {S T : Spectrum H}
    (h : S.operator = T.operator) (s : ℝ) (v : H.E) :
    S.bounded (QG.Recognition.wave s) v = T.bounded (QG.Recognition.wave s) v := by
  have hr (u : H.E) : S.bounded (inverseShift id) u = T.bounded (inverseShift id) u := by
    have hs := (inverseAtI S).graph u
    rw [h] at hs
    simpa only [add_sub_cancel_right] using ((inverseAtI T _ _).mp hs).symm
  have ht (u : H.E) : Tendsto (fun _ : Unit => S.bounded (inverseShift id) u)
      (pure ()) (𝓝 (T.bounded (inverseShift id) u)) := by rw [hr]; exact tendsto_const_nhds
  have hc : Continuous (QG.Recognition.wave s) := by unfold QG.Recognition.wave; fun_prop
  exact tendsto_const_nhds_iff.mp (boundedContinuousLimits ht hc (waveBB s) v)

private theorem installedCollision_operator_eq (h : FullCollisionCoreBounds p A)
    (g : GeneratorLaw p A true) : x.K.operator = h.fullSignedRealization.K.operator := by
  let g' := h.fullSignedRealization_generator
  have hcore (u y : x.H.E) (hu : u ∈ collisionCore x) :
      Graph x.K.operator u y ↔ Graph h.fullSignedRealization.K.operator u y := by
    obtain ⟨N, D, hDu, hNu⟩ := hu
    have hg : u ∈ x.K.operator.domain := g.1 ⟨N, D, hDu, hNu⟩
    have hg' : u ∈ h.fullSignedRealization.K.operator.domain := g'.1 ⟨N, D, hDu, hNu⟩
    let a := x.K.operator ⟨u, hg⟩
    let b := h.fullSignedRealization.K.operator ⟨u, hg'⟩
    have ha : Graph x.K.operator u a := ⟨hg, rfl⟩
    have hb : Graph h.fullSignedRealization.K.operator u b := ⟨hg', rfl⟩
    have he : a = b := by
      apply (dense_collisionCore x).denseRange_val.eq_of_inner_right ℂ
      intro v
      obtain ⟨n, d, hDv, hNv⟩ := v.property
      have huE := boundedEnergy_mono (le_max_left D d) hDu
      have hvE := boundedEnergy_mono (le_max_right D d) hDv
      have huN := finiteCount_mono (le_max_left N n) hNu
      have hvN := finiteCount_mono (le_max_right N n) hNv
      exact (g.2.1 _ _ _ _ _ huE hvE huN hvN ha).trans
        (g'.2.1 _ _ _ _ _ huE hvE huN hvN hb).symm
    constructor
    · intro hy
      exact (graphUnique ha hy ▸ he) ▸ hb
    · intro hy
      exact (graphUnique hb hy ▸ he) ▸ ha
  have hSets :
      {z : x.H.E × x.H.E | z.1 ∈ collisionCore x ∧ Graph x.K.operator z.1 z.2} =
      {z : x.H.E × x.H.E | z.1 ∈ collisionCore x ∧ Graph h.fullSignedRealization.K.operator z.1 z.2} := by
    ext ⟨v, w⟩
    exact and_congr_right (hcore v w)
  apply graphExt
  intro u y
  exact (g.2.2.1 u y).trans ((congrArg (fun S => (u,y) ∈ closure S) hSets).to_iff.trans (g'.2.2.1 u y).symm)

private theorem flow_run_eq_of_entries {entry : ℕ → x.H.E → x.H.E → ℂ → Prop}
    (U V : Flow x) (hU : U.entries entry) (hV : V.entries entry)
    (hUnique : ∀ N u v {a b}, entry N u v a → entry N u v b → a = b) : U.run = V.run := by
  have hcore (u : collisionCoreSubmodule x) (y z : x.H.E)
      (hy : HasDerivAt (fun t => U.run t u) y 0)
      (hz : HasDerivAt (fun t => V.run t u) z 0) : y = z := by
    apply (dense_collisionCore x).denseRange_val.eq_of_inner_right ℂ
    intro v
    obtain ⟨n, D, huD, hun⟩ := u.property
    obtain ⟨m, E, hvE, hvm⟩ := v.property
    have huN := finiteCount_mono (le_max_left n m) hun
    have hvN := finiteCount_mono (le_max_right n m) hvm
    have hu := boundedEnergy_mono (le_max_left D E) huD
    have hv := boundedEnergy_mono (le_max_right D E) hvE
    exact hUnique (max n m) _ _ (hU _ (max D E) _ _ y hu hv huN hvN hy)
      (hV _ (max D E) _ _ z hu hv huN hvN hz)
  have hEq (u y : x.H.E) (hu : u ∈ collisionCore x) :
      HasDerivAt (fun t => U.run t u) y 0 ↔ HasDerivAt (fun t => V.run t u) y 0 := by
    constructor
    · intro hy
      obtain ⟨z, hz⟩ := V.core u hu
      exact (hcore ⟨u, hu⟩ y z hy hz) ▸ hz
    · intro hz
      obtain ⟨z, hy⟩ := U.core u hu
      exact (hcore ⟨u, hu⟩ z y hy hz) ▸ hy
  have hAll (u y : x.H.E) :
      HasDerivAt (fun t => U.run t u) y 0 ↔ HasDerivAt (fun t => V.run t u) y 0 := by
    have hSets :
        {z : x.H.E × x.H.E | z.1 ∈ collisionCore x ∧ HasDerivAt (fun t => U.run t z.1) z.2 0} =
        {z : x.H.E × x.H.E | z.1 ∈ collisionCore x ∧ HasDerivAt (fun t => V.run t z.1) z.2 0} := by
      ext ⟨v, w⟩
      exact and_congr_right (hEq v w)
    rw [U.closed, V.closed]
    exact (congrArg (fun S => (u,y) ∈ closure S) hSets).to_iff
  obtain ⟨S, hS⟩ := Boson.stone_exists U.run (fun s t v => (U.group s t v).symm) U.continuous
  obtain ⟨R, hR⟩ := Boson.stone_exists V.run (fun s t v => (V.group s t v).symm) V.continuous
  have hgen : S.operator = R.operator := graphExt fun u y =>
    ((hS.2 u y).symm.trans (hAll u (Complex.I • y))).trans (hR.2 u y)
  funext s
  exact DFunLike.ext _ _ fun v => (hS.1 s v).trans ((wave_eq_of_operator_eq hgen s v).trans (hR.1 s v).symm)

private theorem flow_run_eq_of_splice {ϑ : LogMass.Cutoff} {d : ActiveBands.Data} {B : ℝ}
    {T : Op x.H} (U V : Flow x)
    (hU : U.entries (LowerClock.splice p A ϑ d B T))
    (hV : V.entries (LowerClock.splice p A ϑ d B T)) : U.run = V.run := by
  apply flow_run_eq_of_entries U V hU hV
  intro N u v a b ha hb
  obtain ⟨k, i, s, ha, hi, _, hs, rfl⟩ := ha
  obtain ⟨a', i', s', ha', hi', _, hs', rfl⟩ := hb
  rw [totalEntry_value_unique ha ha', totalEntry_value_unique hi hi', hs.unique hs']

private theorem onInstalledLowerSplice {ϑ : LogMass.Cutoff} {d : ActiveBands.Data} {B : ℝ}
    {h : FullCollisionCoreBounds p A} {T : Op x.H} {F : Flow h.fullSignedRealization}
    (hK : x.K.operator = h.fullSignedRealization.K.operator)
    (hF : F.entries (LowerClock.splice h.fullSignedPackets A ϑ d B T)) :
    (⟨F.run, F.zero, F.group, F.continuous, F.core, F.closed⟩ : Flow x).entries
      (LowerClock.splice p A ϑ d B T) := by
  have hTotal {U : Op x.H} {u v : x.H.E} {z : ℂ} :
      RadialForms.totalEntry h.fullSignedRealization U u v z → RadialForms.totalEntry x U u v z := by
    rintro ⟨a, b, ha, hb, hz⟩
    exact ⟨a, b, hK.symm ▸ ha, hK.symm ▸ hb, hz⟩
  intro N D u v y hu hv hNu hNv hy
  obtain ⟨a, b, z, ha, hb, hd, hs, he⟩ := hF N D u v y hu hv hNu hNv hy
  exact ⟨a, b, z, hTotal ha, hTotal hb, hd, hs, he⟩

/-- A W-constructed canonical lower splice agrees with the installed
insertion at its own threshold and ordered bands. Equality of the hard
shift data also identifies the shift. -/
theorem exists_canonicalLowerClockData_with_installedFlows (h : FullCollisionCoreBounds p A)
    (g : GeneratorLaw p A true) (ϑ : LogMass.Cutoff)
    (hrows : LowerOrdinaryRows p A) (hr : OrdinaryBandReserve p A) :
    ∃ E > (0 : ℝ), ∀ B ∈ Ioc 0 E,
      ∃ L : LowerClock.Data h.fullSignedPackets A ϑ canonicalActiveBands B,
        ∀ I : LowerClock.Data p A ϑ canonicalActiveBands B,
          I.insert.run = L.insert.run ∧
          (I.shifts = L.shifts → I.shift.run = L.shift.run) ∧
          (∀ out, translates x (I.insert.run 1) out
            (RadialProduct.collisionOn (LowerClock.low x B)
              (collision x (if out then -1/2 else 1/2)))) ∧
          (∀ out, UniformTranslateGraphBound x (I.insert.run 1) out ∧
            UniformTranslateGraphBound x (I.insert.run 1).symm out) := by
  obtain ⟨E,hE,hData⟩ := h.exists_lowerClockData_with_ends ϑ hrows hr
  have hK := installedCollision_operator_eq h g
  have hCollision (t : ℝ) : collision x t = collision h.fullSignedRealization t :=
    DFunLike.ext _ _ fun v => wave_eq_of_operator_eq hK t v
  refine ⟨E,hE,fun B hB => ?_⟩
  obtain ⟨L,_,_,hEnds,hGraph⟩ := hData B hB
  refine ⟨L,fun I => ?_⟩
  let V : Flow x := ⟨L.insert.run,L.insert.zero,L.insert.group,L.insert.continuous,L.insert.core,L.insert.closed⟩
  let S : LogMass.Carrier x ϑ (fun n => some ((2 : ℝ)^(-(n : ℝ)))) :=
    ⟨L.total.op,L.total.widthValid,L.total.principalValue,L.total.wave⟩
  have hV : V.entries (LowerClock.splice p A ϑ canonicalActiveBands B S.op) :=
    onInstalledLowerSplice hK L.lifted
  rw [← I.total.op_unique S] at hV
  have hInsert : I.insert.run = L.insert.run := flow_run_eq_of_splice I.insert V I.lifted hV
  refine ⟨hInsert,fun hShift => ?_,fun out => ?_,fun out => ?_⟩
  · let W : Flow x := ⟨L.shift.run,L.shift.zero,L.shift.group,L.shift.continuous,L.shift.core,L.shift.closed⟩
    have hW : W.entries (LowerClock.shiftEntry L.shifts) := L.displaced
    rw [← hShift] at hW
    apply flow_run_eq_of_entries I.shift W I.displaced hW
    intro N u v a b ha hb
    exact ha.2.trans hb.2.symm
  · rw [hInsert,hCollision]
    exact hEnds out
  · rw [hInsert]
    exact (hGraph out).2

/-- On the original packet data, the installed splice has both signed limits in Hilbert norm
and every fixed positive energy graph. The admissible lower window is chosen before the flow. -/
theorem exists_installedLowerRadialEnds (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (ϑ : LogMass.Cutoff) (d : ActiveBands.Data) (hrows : LowerOrdinaryRows p A)
    (hr : OrdinaryBandReserve p A) :
    ∃ E > (0 : ℝ), ∀ B ∈ Ioc 0 E, LowerRadialBareEntries p A d B →
      ∀ (T : LogMass.Carrier x ϑ (fun n => some ((2 : ℝ)^(-(n : ℝ))))) (F : Flow x),
        F.entries (LowerClock.splice p A ϑ d B T.op) →
        (∀ s v, LowerClock.low x B (F.run s v - v) = F.run s v - v) ∧
        ∀ out s, translates x (F.run s) out
          (RadialProduct.collisionOn (LowerClock.low x B)
            (collision x ((if out then -1/2 else 1/2) * s))) := by
  obtain ⟨E₁, hE₁, hFree⟩ := lowerClock_hasFreeEnds_of_bareEntries p A d ϑ h.ratio_eq h.mark_radius hrows g
  obtain ⟨E₂, hE₂, hG⟩ := exists_lowerClockGatedOperator p A ϑ d h.ratio_eq h.mark_radius hrows
  obtain ⟨δ, hδ, C, hC, hsmall⟩ := lowerClock_full_smallGraph h hr
  refine ⟨min E₁ (min E₂ (min δ 1)), lt_min hE₁ (lt_min hE₂ (lt_min hδ zero_lt_one)), ?_⟩
  intro B hB hBare T F hF
  let x' := h.fullSignedRealization
  have hK : x.K.operator = x'.K.operator := installedCollision_operator_eq h g
  obtain ⟨G⟩ := hG B ⟨hB.1, hB.2.trans ((min_le_left _ _).trans' (min_le_right _ _))⟩
  have hLimit := hFree B ⟨hB.1, hB.2.trans (min_le_left _ _)⟩ hBare G
  let G' : LowerClockGatedOperator h.fullSignedPackets A ϑ d B := ⟨G.op, G.skew, G.energy, G.entry⟩
  let T' : LogMass.Carrier x' ϑ (fun n => some ((2 : ℝ)^(-(n : ℝ)))) :=
    ⟨T.op, T.widthValid, T.principalValue, T.wave⟩
  have hT : star T.op = -T.op := by
    rw [T.op_unique (lowerClockCarrier x ϑ)]
    exact lowerClockCarrier_skew x ϑ
  have hLimit' : G'.HasFreeEnds := by
    intro out u y hy
    exact hLimit out u y (hK.symm ▸ hy)
  obtain ⟨V', hV', hSupport, hEnds⟩ := h.exists_lowerClockInsertion_with_ends G' T' hT hrows hC hsmall
    ⟨hB.1, (hB.2.trans (min_le_right _ _)).trans (min_le_right _ _)⟩ hLimit'
  let V : Flow x := ⟨V'.run, V'.zero, V'.group, V'.continuous, V'.core, V'.closed⟩
  have hV : V.entries (LowerClock.splice p A ϑ d B T.op) :=
    onInstalledLowerSplice hK hV'
  have he := flow_run_eq_of_splice F V hF hV
  refine ⟨fun s v => ?_, fun out s => ?_⟩
  · rw [he]
    exact hSupport s v
  · rw [he]
    have hCollision (t : ℝ) : collision x t = collision x' t :=
      DFunLike.ext _ _ fun v => wave_eq_of_operator_eq hK t v
    rw [hCollision]
    exact hEnds out s

section Registration

variable {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (plan : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)

/-- The already registered radial product has both comparison ends and the graph bounds for
its six factors once the bare entry identity holds at its chosen lower threshold. -/
theorem registeredRadialEnds_of_bareEntries
    {p : Packets (finalCut F plan o)} {A : CollisionData}
    (R : RadialProduct.Data p A (registeredFactors F plan o))
    (g : GeneratorLaw p A true) (h : FullCollisionCoreBounds p A)
    (hrows : LowerOrdinaryRows p A) (hr : OrdinaryBandReserve p A) :
    ∃ E > (0 : ℝ), c.mass * R.M.B ∈ Ioc 0 E → LowerRadialBareEntries p A R.bands (c.mass * R.M.B) →
      RadialEnds (registeredFactors F plan o) ∧ (∀ out, R.EndGraphBounds out) := by
  obtain ⟨E, hE, hInstalled⟩ := exists_installedLowerRadialEnds h g R.ϑ R.bands hrows hr
  refine ⟨E, hE, fun hB hBare => ?_⟩
  obtain ⟨hSupport, hLower⟩ := hInstalled _ hB hBare R.low.total R.low.insert R.low.lifted
  have hGraph (out : Bool) : R.EndGraphBounds out := by
    intro U hU
    change U ∈ [R.pulse.apply, R.upper.fit.map, R.low.shift.run 1, R.low.insert.run 1,
      R.upper.frame.swap, R.upper.insert.run 1] at hU
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hU with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨uniformTranslateGraphBound_of_identity_translate _ out (R.pulseEnds out).1,
        uniformTranslateGraphBound_of_identity_translate _ out (R.pulseEnds out).2⟩
    · exact ⟨uniformTranslateGraphBound_of_identity_translate _ out (R.upper.fit.ends out).1,
        uniformTranslateGraphBound_of_identity_translate _ out (R.upper.fit.ends out).2⟩
    · exact ⟨uniformTranslateGraphBound_of_identity_translate _ out (R.shiftEnds out).1,
        uniformTranslateGraphBound_of_identity_translate _ out (R.shiftEnds out).2⟩
    · exact ⟨lowerClock_uniformTranslateGraphBound hB.1.le _ (hSupport 1) out,
        lowerClock_uniformTranslateGraphBound hB.1.le _ (lowerClock_displacement_symm _ (hSupport 1)) out⟩
    · exact R.upper.swap_uniformTranslateGraphBounds out
    · exact R.upper.insert_uniformTranslateGraphBounds out
  exact ⟨registeredRadialEnds_of_lowerAngularLimit F plan o R g h hGraph
    (fun out => by simpa only [mul_one] using hLower out 1), hGraph⟩

/-- The Wick reconstruction supplies the bare entries at the installed bands. The common
threshold is the minimum of the reconstruction and the signed graph/end windows. -/
theorem registeredRadialEnds_of_lowerOrdinaryRows
    {p : Packets (finalCut F plan o)} {A : CollisionData}
    (R : RadialProduct.Data p A (registeredFactors F plan o))
    (g : GeneratorLaw p A true) (h : FullCollisionCoreBounds p A)
    (hrows : LowerOrdinaryRows p A) (hr : OrdinaryBandReserve p A) :
    ∃ E > (0 : ℝ), c.mass * R.M.B ∈ Ioc 0 E →
      RadialEnds (registeredFactors F plan o) ∧ (∀ out, R.EndGraphBounds out) := by
  obtain ⟨E₁,hE₁,hEnds⟩ := registeredRadialEnds_of_bareEntries F plan o R g h hrows hr
  obtain ⟨E₂,hE₂,hWick⟩ := lowerClock_bareEntries_hasSum p A R.bands h.ratio_eq h.mark_radius hrows
  refine ⟨min E₁ E₂,lt_min hE₁ hE₂,fun hB => ?_⟩
  exact hEnds ⟨hB.1,hB.2.trans (min_le_left _ _)⟩ fun N u v _ _ =>
    hWick _ ⟨hB.1,hB.2.trans (min_le_right _ _)⟩ N u v

end Registration

end QG.Scalar.Integration
