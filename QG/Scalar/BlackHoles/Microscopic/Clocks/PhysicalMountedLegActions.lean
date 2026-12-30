import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalMountedPlacedActions
import QG.Scalar.Scattering.Radial.OccupationRadialPhase

/-! Separation of the original pre-cut old leg, the moved signed seed and the
two-wave join in the travelling comparisons. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Canonical
open QG.Scalar.Binding
open QG.Scalar.Scattering (fock_energy_bounded_wave)
open QG.ScalarModel.BH.IdleLaw hiding travelling moving
open QG.Canonical.BH.IdleLaw (Feed Opening travelling moving seed)
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Microscopic.PhysicalMountedLegActions

open QG.Witness (pairWith)
open QG.Scalar.Records (swapLegs)
open BindingSourceRotation (spinMix wave_boost_rest)
open private spinMix_smul from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingNeutralFilter
open private cartesianAmp cartesianRadialAmplitude_apply from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalWaveProjection
open private travellingProjection from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalWaveJoin
open private fock_expVec_congr from QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLiftPhysical

set_option autoImplicit false

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting}
  {P : Opening B s} {b : Radius} {p : Body.Calibration b} (G : Feed p P)

/-- The old section of the mounted source on the actual recoil cut. -/
def oldLeg (v : x.H.E) (q : Four) (j : Fin P.orient) : x.H.E :=
  QG.Canonical.BH.OldSource.fly x q.1 (G.precut.apply (G.old j v) q)

private theorem free_wave (t : ℝ) (v : x.H.E) (n : ℕ) :
    ∀ᵐ k ∂volume, x.F.wave n (x.F.free t v) k =
      forward c.hbar t (freeTotal c.hbar k).1 • x.F.wave n v k :=
  fock_energy_bounded_wave x.F (QG.Recognition.forwardBB c.hbar t) n v

/-- Scalar parity commutes with the physical flight on every occupation. -/
theorem free_sign (t : ℝ) (v : x.H.E) :
    x.F.free t (x.θ.boundary.symmetry.sign v) = x.θ.boundary.symmetry.sign (x.F.free t v) := by
  apply (RowTableSpectrum.sectors x).ext
  intro n
  filter_upwards [free_wave t (x.θ.boundary.symmetry.sign v) n, free_wave t v n,
    RowSign.wave_sign x.θ.boundary.symmetry n v,
    RowSign.wave_sign x.θ.boundary.symmetry n (x.F.free t v)] with k h₁ h₂ h₃ h₄
  funext σ
  change x.F.wave n (x.F.free t (x.θ.boundary.symmetry.sign v)) k σ =
    x.F.wave n (x.θ.boundary.symmetry.sign (x.F.free t v)) k σ
  rw [h₁, h₄ σ, h₂]
  simp only [Pi.smul_apply, smul_eq_mul, h₃]
  ring

/-- The proper rest action fixes the energy phase, including on the
complementary old sector of the native wave. -/
theorem free_rotation (L : Lorentz) (hL : L.L (1, 0) = (1, 0)) (t : ℝ) (v : x.H.E) :
    x.F.free t (x.F.boost L v) = x.F.boost L (x.F.free t v) := by
  let R := (vacancyLorentzRotation L hL).val
  apply (RowTableSpectrum.sectors x).ext
  intro n
  let pull := vacancyShellIsometry R.symm n
  have hPull := (vacancyShellIsometry_measurePreserving R.symm n).quasiMeasurePreserving.ae
    (free_wave t v n)
  filter_upwards [free_wave t (x.F.boost L v) n, hPull, wave_boost_rest x.F L hL n v,
    wave_boost_rest x.F L hL n (x.F.free t v)] with k h₁ h₂ h₃ h₄
  funext σ
  change x.F.wave n (x.F.free t v) (pull k) =
    forward c.hbar t (freeTotal c.hbar (pull k)).1 • x.F.wave n v (pull k) at h₂
  change x.F.wave n (x.F.free t (x.F.boost L v)) k σ =
    x.F.wave n (x.F.boost L (x.F.free t v)) k σ
  have hE : (freeTotal c.hbar (pull k)).1 = (freeTotal c.hbar k).1 := by
    simp only [QG.Boson.freeTotal_time, pull, vacancyShellIsometry_apply, R.symm.norm_map]
  rw [h₁, h₄ σ, h₂, hE, spinMix_smul]
  change forward c.hbar t (freeTotal c.hbar k).1 * x.F.wave n (x.F.boost L v) k σ =
    forward c.hbar t (freeTotal c.hbar k).1 * spinMix R (x.F.wave n v (pull k)) σ
  rw [h₃ σ]

theorem oldLeg_sign {v v' : x.H.E} {q q' : Four} (hAge : q.1 = q'.1)
    (j : Fin P.orient)
    (h : G.precut.apply (G.old j v) q =
      x.θ.boundary.symmetry.sign (G.precut.apply (G.old j v') q')) :
    oldLeg G v q j = x.θ.boundary.symmetry.sign (oldLeg G v' q' j) := by
  simp only [oldLeg, QG.Canonical.BH.OldSource.fly, h, hAge, free_sign]

theorem oldLeg_rotation (L : Lorentz) (hL : L.L (1, 0) = (1, 0))
    {v v' : x.H.E} {q q' : Four} (hAge : q.1 = q'.1) (j : Fin P.orient)
    (h : G.precut.apply (G.old j v) q = x.F.boost L (G.precut.apply (G.old j v') q')) :
    oldLeg G v q j = x.F.boost L (oldLeg G v' q' j) := by
  simp only [oldLeg, QG.Canonical.BH.OldSource.fly, h, hAge, free_rotation L hL]

/-- The signed seed after the selected body or exit action. -/
def newLeg (z : Slot) (g : Mat3) (e : PartnerFrame.Signs) (q : Four)
    (l : Option P.partnerFrame.Index) (j : Fin P.orient) : x.H.E :=
  P.axes.rotate g e (moving P G.E z (q.1 - opens s) l (seed G g e j))

/-- Equivariance of the same delayed join on both original Fock legs. -/
def CombineAction {H : QG.ScalarModel.Null.Harmonics} (C : Combine x H s)
    (U : Unitary x.H x.H) (age : ℝ) : Prop :=
  ∀ v w : x.H.E, C.mix age (C.joint.pair (U v) (U w)) =
    U (C.mix age (C.joint.pair v w))

abbrev JoinAction (U : Unitary x.H x.H) (age : ℝ) : Prop := CombineAction P.join U age

/-- A common transformation of coherent amplitudes can be checked for the
original join before extending the comparison to the full two Fock legs. -/
theorem combineAction_of_coherent {H : QG.ScalarModel.Null.Harmonics} (C : Combine x H s)
    (hValid : ∀ t a b, Amplitude a → Amplitude b → Amplitude (C.L t a b))
    (U : Unitary x.H x.H) (age : ℝ) (T : Amp → Amp)
    (hT : ∀ a, Amplitude a → Amplitude (T a))
    (hU : ∀ a, Amplitude a → U (x.F.expVec a) = x.F.expVec (T a))
    (hCombine : ∀ a b, Amplitude a → Amplitude b →
      x.F.expVec (C.L age (T a) (T b)) = x.F.expVec (T (C.L age a b))) :
    CombineAction C U age := by
  let D := C.joint
  let M := C.mix age
  let A := unitaryOp U
  have hCoherent (a b : Amp) (ha : Amplitude a) (hb : Amplitude b) :
      M (D.pair (U (x.F.expVec a)) (U (x.F.expVec b))) =
        U (M (D.pair (x.F.expVec a) (x.F.expVec b))) := by
    rw [hU a ha, hU b hb, (C.Γ age).2 _ _ (hT a ha) (hT b hb),
      (C.Γ age).2 _ _ ha hb, hU _ (hValid age a b ha hb)]
    exact hCombine a b ha hb
  have hFirst (b : Amp) (hb : Amplitude b) (v : x.H.E) :
      M (D.pair (U v) (U (x.F.expVec b))) = U (M (D.pair v (x.F.expVec b))) := by
    let left := M.comp ((pairWith D (U (x.F.expVec b))).comp A)
    let right := A.comp (M.comp (pairWith D (x.F.expVec b)))
    have h : left = right := ContinuousLinearMap.ext_on x.F.total (by
      rintro _ ⟨a, ha, rfl⟩
      exact hCoherent a b ha hb)
    exact DFunLike.congr_fun h v
  intro v w
  let left := M.comp ((pairWith (swapLegs D) (U v)).comp A)
  let right := A.comp (M.comp (pairWith (swapLegs D) v))
  have h : left = right := ContinuousLinearMap.ext_on x.F.total (by
    rintro _ ⟨b, hb, rfl⟩
    exact hFirst b hb v)
  exact DFunLike.congr_fun h w

theorem joinAction_of_coherent (U : Unitary x.H x.H) (age : ℝ) (T : Amp → Amp)
    (hT : ∀ a, Amplitude a → Amplitude (T a))
    (hU : ∀ a, Amplitude a → U (x.F.expVec a) = x.F.expVec (T a))
    (hCombine : ∀ a b, Amplitude a → Amplitude b →
      x.F.expVec (P.join.L age (T a) (T b)) = x.F.expVec (T (P.join.L age a b))) :
    JoinAction (P := P) U age :=
  combineAction_of_coherent P.join P.joinAmplitude U age T hT hU hCombine

private theorem cartesianRadialAmplitude_sign (T : Op lineHilbert) {a : Amp}
    (ha : Amplitude a) :
    cartesianRadialAmplitude T (signAmp a) =ᵐ[volume] signAmp (cartesianRadialAmplitude T a) := by
  let ha' := QG.Boson.sign_valid ha
  let d (i : Component) : ℂ := if i = sc then -1 else 1
  have hd (i : Component) (k : Space3) : signAmp a k i = d i * a k i := by
    by_cases h : i = sc <;> simp [signAmp, d, h]
  have hLp (i : Component) : cartesianAmp ha' i = d i • cartesianAmp ha i := by
    apply Lp.ext
    filter_upwards [(ha'.1 i).coeFn_toLp, (ha.1 i).coeFn_toLp,
      Lp.coeFn_smul (d i) (cartesianAmp ha i)] with k h₁ h₂ h₃
    rw [h₁, h₃, hd]
    change d i * a k i = d i * cartesianAmp ha i k
    rw [h₂]
  rw [cartesianRadialAmplitude_apply T ha']
  refine (ae_all_iff.mpr fun i => ?_).mono fun k hk => funext hk
  simp only [hLp, map_smul, cartesianRadialAmplitude_apply T ha]
  filter_upwards [Lp.coeFn_smul (d i) (cartesianRadialOperator T (cartesianAmp ha i))] with k hk
  rw [hk]
  by_cases h : i = sc <;> simp [signAmp, d, h]

private theorem travelling_merge_sign {χ : ℝ → ℝ}
    (hχ₁ : positiveBand (fun k => (χ k : ℂ))) (hχ₂ : ∀ t, χ t ∈ Set.Icc 0 1)
    (B : ℝ) {L : ℝ} (hL : 0 < L) (age : ℝ)
    {a b : Amp} (ha : Amplitude a) (hb : Amplitude b) :
    (travellingProjection hχ₁ hχ₂ B hL age).merge (signAmp a) (signAmp b) =ᵐ[volume]
      signAmp ((travellingProjection hχ₁ hχ₂ B hL age).merge a b) := by
  unfold WaveProjection.merge WaveProjection.reject travellingProjection physicalWaveProjection
  filter_upwards [cartesianRadialAmplitude_sign _ ha, cartesianRadialAmplitude_sign _ hb] with k h₁ h₂
  funext i
  have hf := congrFun h₁ i
  have hg := congrFun h₂ i
  simp only [Pi.add_apply, Pi.sub_apply] at *
  rw [hf, hg]
  by_cases h : i = sc
  · simp [signAmp, h]; ring
  · simp [signAmp, h]

/-- The physical radial two-wave join commutes with the scalar action on
both legs, including its full Fock-space closure. -/
theorem physicalCombine_sign (H : QG.ScalarModel.Null.Harmonics) (χ : ℝ → ℝ)
    (hχ₁ : positiveBand (fun k => (χ k : ℂ))) (hχ₂ : ∀ t, χ t ∈ Set.Icc 0 1)
    (age : ℝ) :
    CombineAction (physicalWaveCombine x H s χ hχ₁ hχ₂) x.θ.boundary.symmetry.sign age := by
  let C := physicalWaveCombine x H s χ hχ₁ hχ₂
  have hAmp := physicalWaveCombine_amplitude x H s χ hχ₁ hχ₂
  apply combineAction_of_coherent C (fun t _ _ => hAmp t) _ age signAmp
    (fun _ => QG.Boson.sign_valid) x.θ.boundary.symmetry.onSign
  intro a b ha hb
  apply fock_expVec_congr x.F (hAmp age (QG.Boson.sign_valid ha) (QG.Boson.sign_valid hb))
    (QG.Boson.sign_valid (hAmp age ha hb))
  exact travelling_merge_sign hχ₁ hχ₂ _ _ age ha hb

theorem openingCombine_sign (H : QG.ScalarModel.Null.Harmonics) (age : ℝ) :
    CombineAction (openingWaveCombine x H s) x.θ.boundary.symmetry.sign age :=
  physicalCombine_sign H _ _ _ age

/-- The canonical cofinal opening uses this radial join definitionally. -/
theorem stationaryOpening_join_sign {copies : ℕ} (D : PhysicalShapeDyads.Family B copies)
    (i : Fin copies) (key : D.Late) (E : PhysicalStationaryOpening.Inputs B key.val.val)
    (age : ℝ) :
    JoinAction (P := PhysicalStationaryOpening.opening D i key E) x.θ.boundary.symmetry.sign age :=
  openingCombine_sign B.H age

/-- Actions on the actual legs imply the transport of their travelling
columns, including a finite mixing of stored coordinates. -/
theorem travelling_of_legs {ι : Type} [Fintype ι]
    (U : Unitary x.H x.H) {q q' : Four} (hAge : q.1 = q'.1)
    (hJoin : JoinAction (P := P) U (q.1 - opens s))
    (z : Slot) (g g' : Mat3) (e e' : PartnerFrame.Signs) (v v' : x.H.E)
    (l : Option P.partnerFrame.Index) (l' : ι → Option P.partnerFrame.Index) (α : ι → ℂ)
    (hOld : ∀ j, oldLeg G v q j = U (oldLeg G v' q' j))
    (hNew : ∀ j, newLeg G z g e q l j = ∑ i, α i • U (newLeg G z g' e' q' (l' i) j)) :
    travelling G v g e z l q = ∑ i, α i • U (travelling G v' g' e' z (l' i) q') := by
  change (∑ j, P.join.mix (q.1 - opens s)
      (P.join.joint.pair (oldLeg G v q j) (newLeg G z g e q l j))) =
    ∑ i, α i • U (∑ j, P.join.mix (q'.1 - opens s)
      (P.join.joint.pair (oldLeg G v' q' j) (newLeg G z g' e' q' (l' i) j)))
  simp_rw [hOld, hNew]
  have hLinear (j : Fin P.orient) :
      P.join.mix (q.1 - opens s) (P.join.joint.pair (U (oldLeg G v' q' j))
        (∑ i, α i • U (newLeg G z g' e' q' (l' i) j))) =
      ∑ i, α i • U (P.join.mix (q'.1 - opens s)
        (P.join.joint.pair (oldLeg G v' q' j) (newLeg G z g' e' q' (l' i) j))) := by
    let L := pairWith (swapLegs P.join.joint) (U (oldLeg G v' q' j))
    change P.join.mix (q.1 - opens s) (L (∑ i, α i • U (newLeg G z g' e' q' (l' i) j))) = _
    simp only [map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro i _
    change α i • P.join.mix (q.1 - opens s) (P.join.joint.pair (U (oldLeg G v' q' j))
      (U (newLeg G z g' e' q' (l' i) j))) = _
    rw [hJoin, hAge]
  simp_rw [hLinear, map_sum, Finset.smul_sum]
  exact Finset.sum_comm

/-- A single moved leg can carry a phase. Taking that phase to be one
gives the comparison for the empty partner coordinate. -/
theorem travelling_of_single_leg
    (U : Unitary x.H x.H) {q q' : Four} (hAge : q.1 = q'.1)
    (hJoin : JoinAction (P := P) U (q.1 - opens s))
    (z : Slot) (g g' : Mat3) (e e' : PartnerFrame.Signs) (v v' : x.H.E)
    (l l' : Option P.partnerFrame.Index) (α : ℂ)
    (hOld : ∀ j, oldLeg G v q j = U (oldLeg G v' q' j))
    (hNew : ∀ j, newLeg G z g e q l j = α • U (newLeg G z g' e' q' l' j)) :
    travelling G v g e z l q = α • U (travelling G v' g' e' z l' q') := by
  simpa using travelling_of_legs G (ι := Unit) U hAge hJoin z g g' e e' v v' l
    (fun _ => l') (fun _ => α) hOld (by simpa using hNew)

section ComplementaryRead

open QG.Canonical.BH.IdleLaw (RecoilSpace Live)
open private insertion from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFeed

/-- The complementary old reads transform by the conjugated coefficients
of the left section action. A recoil pullback acts on the same original
volume, and it can be used before applying the translating precut. -/
theorem oldRead_of_whole
    (sections : QG.Canonical.BH.OldSource.Sections x P.frame) (D : Split x.H x.H x.H)
    (W : x.H.E →L[ℂ] RecoilSpace x.H) (U V : Unitary x.H x.H)
    (pull : Four → Four)
    (hPull : Measure.QuasiMeasurePreserving pull (volume : Measure Four) volume)
    (v v' : x.H.E) (j : Fin P.orient) (α : Fin P.orient → ℂ)
    (hW : ∀ᵐ q ∂volume, W v q = V (W v' (pull q)))
    (hSection : ∀ z, V.symm (D.pair (sections.pre (ket j)) z) =
      ∑ i, α i • D.pair (sections.pre (ket i)) (U.symm z)) :
    ∀ᵐ q ∂volume, PhysicalFeed.oldRead sections D W j v q =
      ∑ i, conj (α i) • U (PhysicalFeed.oldRead sections D W i v' (pull q)) := by
  let I := insertion sections D
  have action (y : x.H.E) : (I j).adjoint (V y) =
      ∑ i, conj (α i) • U ((I i).adjoint y) := by
    apply ext_inner_left ℂ
    intro z
    rw [ContinuousLinearMap.adjoint_inner_right]
    have hV : ⟪I j z, V y⟫_ℂ = ⟪V.symm (I j z), y⟫_ℂ := by
      simpa only [V.apply_symm_apply] using V.inner_map_map (V.symm (I j z)) y
    have hU (u : x.H.E) : ⟪z, U u⟫_ℂ = ⟪U.symm z, u⟫_ℂ := by
      simpa only [U.apply_symm_apply] using U.inner_map_map (U.symm z) u
    rw [hV, show V.symm (I j z) = ∑ i, α i • I i (U.symm z) from hSection z,
      sum_inner, inner_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_smul_left, inner_smul_right, hU, ContinuousLinearMap.adjoint_inner_right]
  have hOld (u : x.H.E) (i : Fin P.orient) :
      ∀ᵐ q ∂volume, PhysicalFeed.oldRead sections D W i u q = (I i).adjoint (W u q) :=
    (I i).adjoint.coeFn_compLp' (W u)
  filter_upwards [hW, hOld v j, hPull.ae (ae_all_iff.mpr fun i => hOld v' i)] with q hq hj hi
  simp only [hj, hq, hi, action]

open OpeningInactiveStore (ReleasedRead)
open PhysicalStationaryLink (FeedInputs source)

variable {a : QG.Canonical.BH.Inputs B} {cal : IncidentCalibration.OnInputs a}
  {A : PhysicalStationaryOpening.Family B}
  [∀ key : Live B, IsSeparable (a.released.placement (r key.val.1)).labelMeasure]
  [∀ key : Live B, SFinite (a.released.placement (r key.val.1)).labelMeasure]
  (reads : ∀ j (hj : B.clock.s.floor ≤ j), ReleasedRead a hj)
  (inputs : ∀ key : Live B, FeedInputs (p := p) cal A key)

/-- Apply the complementary-section identity to the literal mounted
source, whose whole field is compared by the frozen optical packet. -/
theorem source_oldRead_of_whole (key : Live B) (U V : Unitary x.H x.H)
    (pull : Four → Four)
    (hPull : Measure.QuasiMeasurePreserving pull (volume : Measure Four) volume)
    (v v' : x.H.E) (j : Fin (A.table.atKey key).orient)
    (α : Fin (A.table.atKey key).orient → ℂ)
    (hW : let G := source reads inputs key
      ∀ᵐ q ∂volume, G.whole v q = V (G.whole v' (pull q)))
    (hSection : let G := source reads inputs key
      ∀ z, V.symm (G.divide.pair (G.sections.pre (ket j)) z) =
        ∑ i, α i • G.divide.pair (G.sections.pre (ket i)) (U.symm z)) :
    let G := source reads inputs key
    ∀ᵐ q ∂volume, G.old j v q = ∑ i, conj (α i) • U (G.old i v' (pull q)) :=
  oldRead_of_whole (source reads inputs key).sections (source reads inputs key).divide
    (source reads inputs key).whole U V pull hPull v v' j α hW hSection

end ComplementaryRead

end QG.Scalar.Microscopic.PhysicalMountedLegActions
