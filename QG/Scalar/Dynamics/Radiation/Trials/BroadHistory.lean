import QG.Scalar.Dynamics.Radiation.Shifts.PlacedHistory
import QG.Scalar.Dynamics.Einstein.Fluctuations.KickKernel
import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadVacuumImpulse
import QG.Scalar.Dynamics.Radiation.ThinShells.LargeBroadExit
import QG.Scalar.Dynamics.Radiation.Counting.LargeClassicalEndpoint

/-! The growing ball and the corrected vacuum along one fitted history.
Only the regular factors and the individual clock steps need a comparison.
Both placements and the impulse between them are evaluated here. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Einstein

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {f : Factors x} {S : Sectors x.H}
    {L b : ℕ → ℝ} {a g : ℕ → Amp} {d : History}

/-- The two precisions share the entry and exit displacements. -/
def BroadMotion (x : Realized c) (S : Sectors x.H) (L : ℕ → ℝ)
    (a g : ℕ → Amp) (U : ℕ → Unitary x.H x.H) : Prop :=
  BroadTransfer x S L a g U ∧ BroadVacuumTransfer x S L a g U

theorem BroadMotion.trans {u : ℕ → Amp} {U V : ℕ → Unitary x.H x.H}
    (hL : Tendsto L atTop atTop) (h : BroadMotion x S L a u U)
    (h' : BroadMotion x S L u g V) :
    BroadMotion x S L a g (fun n => (U n).trans (V n)) :=
  ⟨BroadTransfer.trans hL h.1 h'.1,BroadVacuumTransfer.trans hL h.2 h'.2⟩

theorem BroadMotion.congr {U V : ℕ → Unitary x.H x.H} (h : BroadMotion x S L a g U)
    {g' : ℕ → Amp} (hg : g =ᶠ[atTop] g') (hU : ∀ᶠ n in atTop, ∀ v, U n v = V n v) :
    BroadMotion x S L a g' V :=
  ⟨h.1.congr EventuallyEq.rfl hg hU,h.2.congr EventuallyEq.rfl hg hU⟩

/-- The representatives of the two displacements enter only through
their laboratory unitaries. -/
theorem BroadMotion.frames {U : ℕ → Unitary x.H x.H} (h : BroadMotion x S L a g U)
    {a' g' : ℕ → Amp}
    (ha : ∀ᶠ n in atTop, pulseLabFrame x S (L n) (a n) = pulseLabFrame x S (L n) (a' n))
    (hg : ∀ᶠ n in atTop, pulseLabFrame x S (L n) (g n) = pulseLabFrame x S (L n) (g' n)) :
    BroadMotion x S L a' g' U := by
  obtain ⟨⟨V,hV⟩,hVac⟩ := h
  refine ⟨⟨V,hV.congr ?_ (Eventually.of_forall fun _ _ => rfl)⟩,BroadVacuum.congr hVac ?_⟩ <;>
    filter_upwards [ha,hg] with n ha hg v <;> rw [ha,hg]

theorem BroadCentre.valid (h : BroadCentre c L a) : ∀ᶠ n in atTop, Amplitude (a n) := by
  obtain ⟨_,_,h⟩ := h
  filter_upwards [h 1 one_pos] with n ⟨_,_,_,hf,_,e⟩
  rw [e]
  exact line_valid hf _

/-- Keep the canonical energy representative at each cut. The value
of an affine drift at frequency zero is immaterial to all three maps. -/
theorem BroadMotion.kick (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) (hBounds : Canonical.FactorBounds f)
    {r : ℝ} (hr : 0 < r) (hFix : ∀ v, QG.Scalar.Integration.SquareCap x r v → pulsePrefix f v = v)
    (z : Label) (hz : Annular (amplitude c.hbar z)) (hs : SmallSignal L b)
    {u p : ℕ → Amp} (hu : BroadCentre c L u) (hp : BroadCentre c L p)
    (he : ∀ᶠ n in atTop, p n =ᵐ[volume] idealImpulseExit A (L n) (u n)
      (dilate (L n) ((L n*b n) • amplitude c.hbar z)))
    (hIn : BroadMotion x S L a u (fun _ => f.regular.symm))
    (hOut : BroadMotion x S L p g (fun _ => f.regular)) :
    BroadMotion x S L a g (fun n =>
      pulsePlaced f (A.W S B (dilate (L n) ((L n*b n) • amplitude c.hbar z)))) := by
  let e := fun n => dilate (L n) ((L n*b n) • amplitude c.hbar z)
  let q := fun n => idealImpulseExit A (L n) (u n) (e n)
  let W := fun n => A.W S B (e n)
  have hq : ∀ᶠ n in atTop, q n = idealImpulseExit A (L n) (u n)
      (dilate (L n) ((L n*b n) • amplitude c.hbar z)) := Eventually.of_forall fun _ => rfl
  have hExact : BroadMotion x S L u q W := by
    obtain ⟨hForward,hBackward⟩ := broadImpulse_joint A S B hF z hz hs hu.valid hq
    have hT := broadImpulse_tangent A S B hF hz hs hu.valid hq (annular_kick_kernel A hz)
    exact ⟨⟨_,(broadImpulse_transfer A S B hF hz hs hu.valid hq).2⟩,
      BroadVacuum.exact_of_tangent hs.1 hT hForward hBackward⟩
  have hStep : BroadMotion x S L u p W := by
    apply hExact.frames (.of_forall fun _ => rfl)
    filter_upwards [he,hp.valid,hu.valid,hs.1.eventually_gt_atTop 0] with n hn hv hw hl
    have hValid : Amplitude (q n) :=
      idealImpulseExit_valid A hl hw (dilate_valid hl (line_valid hz.1 _))
    exact congrArg (fun D : Unitary x.H x.H => D.trans (x.F.scaling (L n)))
      (S.displacement_congr hValid hv hn.symm)
  have hFixInv (v : x.H.E) (hv : QG.Scalar.Integration.SquareCap x r v) : (pulsePrefix f).symm v = v :=
    (pulsePrefix f).symm_apply_eq.mpr (hFix v hv).symm
  obtain ⟨hPrefix,hPrefixInv⟩ := pulsePrefix_graph hBounds
  have hBefore : BroadMotion x S L u u (fun _ => (pulsePrefix f).symm) :=
    ⟨BroadTransfer.square S hF hPrefixInv hr hFixInv hs.1 hu,
      BroadVacuumTransfer.square S hF hPrefixInv hr hFixInv hs.1 hu⟩
  have hAfter : BroadMotion x S L p p (fun _ => pulsePrefix f) :=
    ⟨BroadTransfer.square S hF hPrefix hr hFix hs.1 hp,
      BroadVacuumTransfer.square S hF hPrefix hr hFix hs.1 hp⟩
  have h := ((hIn.trans hs.1 hBefore).trans hs.1 hStep).trans hs.1 (hAfter.trans hs.1 hOut)
  refine h.congr EventuallyEq.rfl (.of_forall fun n v => ?_)
  simp only [pulsePlaced,W,e,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_trans]

/-- The signed motions at the four consecutive labels of a kick and
at the following wait, with the exact shear relation at the middle pair. -/
def BroadHistory (f : Factors x) (S : Sectors x.H) (A : Shear c) (L b : ℕ → ℝ) :
    History → (ℕ → Amp) → (ℕ → Amp) → Prop
  | [], a, g => a =ᶠ[atTop] g
  | (z,T)::d, a, g =>
    ∃ u p q v : ℕ → Amp, BroadCentre c L u ∧ BroadCentre c L p ∧
      (∀ᶠ n in atTop, p n =ᵐ[volume] idealImpulseExit A (L n) (u n)
        (dilate (L n) ((L n*b n) • amplitude c.hbar z))) ∧
      BroadMotion x S L a u (fun _ => f.regular.symm) ∧
      BroadMotion x S L p q (fun _ => f.regular) ∧
      BroadMotion x S L q v (fun n => pulseRadialWait f (L n*T)) ∧
      BroadHistory f S A L b d v g

theorem broadHistory_transfer (w : Field x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (ha : Assigned x f) (hBounds : Canonical.FactorBounds f)
    {R : ℝ} (hR : 0 < R) (hFix : ∀ v, QG.Scalar.Integration.SquareCap x R v → pulsePrefix f v = v)
    (hs : SmallSignal L b) (hd : ∀ j ∈ d, Annular (amplitude c.hbar j.1))
    (h : BroadHistory f S A L b d a g) :
    BroadMotion x S L a g (fun n => placedExit w f d (L n) (b n)) := by
  have hF : x.F = S.fock c.hbar := by change x.θ.boundary.fock = _; rw [hx]; rfl
  induction d generalizing a with
  | nil =>
    have hId : BroadMotion x S L a a (fun _ => LinearIsometryEquiv.refl ℂ x.H.E) :=
      ⟨BroadTransfer.refl S hs.1 a,BroadVacuumTransfer.refl S hs.1 a⟩
    exact hId.congr h (Eventually.of_forall fun n v => (placedExit_nil w f _ _ v).symm)
  | cons j d ih =>
    obtain ⟨z,T⟩ := j
    obtain ⟨u,p,q,v,hu,hp,he,hIn,hOut,hWait,hTail⟩ := h
    have hz : Annular (amplitude c.hbar z) := hd (z,T) (List.mem_cons_self ..)
    have hKick : BroadMotion x S L a q (fun n =>
        pulsePlaced f (A.W S B (dilate (L n) ((L n*b n) • amplitude c.hbar z)))) :=
      BroadMotion.kick A S B hF hBounds hR hFix z hz hs hu hp he hIn hOut
    have hAfter := ih (fun i hi => hd i (List.mem_cons_of_mem _ hi)) hTail
    apply ((hKick.trans hs.1 hWait).trans hs.1 hAfter).congr EventuallyEq.rfl
    exact (hs.1.eventually_gt_atTop 0).mono fun n hl y =>
      (placedExit_cons w A S B hx ha z T d hl (b n) y).symm

/-- The same endpoint and the same original classical coefficient are
used for the charge and for every moment order. -/
theorem broadHistory_fitted_prices (w : Field x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (ha : Assigned x f) (hBounds : Canonical.FactorBounds f)
    {R : ℝ} (hR : 0 < R) (hFix : ∀ v, QG.Scalar.Integration.SquareCap x R v → pulsePrefix f v = v)
    (hPart : ∀ v, boundedEnergy x 1 v → f.particle v = v)
    {e : Canonical.Background x} {r : Amp} (hd : closing c d) (hr : Canonical.ReturnWave e d r)
    (hs : SmallSignal L b) (ht : Tendsto (countScale L b) atTop atTop)
    (hb : subpower atTop L (fun n => |b n|⁻¹) 0)
    {y : ℕ → Amp} {grad : ℕ → ℝ → Amp} {F : ℝ → Amp → ℝ}
    (hEnd : FittedReturn e d b y)
    (hRay : ∀ᶠ n in atTop, F (L n) 0 = 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => F (L n) (u • y n)) (2 * (pairAmp (grad n t) (y n)).re) t)
    (hGrad : ∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      X m (grad n t - t • y n) ∧ xNorm m (grad n t - t • y n) ≤ C * |b n| ^ 4)
    (hPath : BroadHistory f S A L b d 0 (fun n => L n • toAmp c (y n)))
    (hBand : ∃ k : ℕ, ∀ᶠ n in atTop, BroadTimeBand f S (L n) (b n) (y n) (grad n 1)
      (F (L n) (y n)) k)
    (hGraph : ∀ m : ℕ, ∃ k : ℕ, ∀ᶠ n in atTop, BroadTimeGraph f S (L n) (b n) (y n)
      (grad n 1) (F (L n) (y n)) m k) :
    let z := fun n => grad n 1
    FittedEndpoint e d L b y z F ∧ FittedChargePrices w f S d L b y z F ∧
      FittedMomentPrices w f S d L b y z F := by
  have hF : x.F = S.fock c.hbar := by change x.θ.boundary.fock = _; rw [hx]; rfl
  have hFit := fittedEndpoint_of_segment_gradient (L := L) hEnd hr
    (hs.2.mono_right nhdsWithin_le_nhds) F grad hRay hGrad
  obtain ⟨⟨_,hBall⟩,V,hV,hFor,_,hExpansion⟩ :=
    broadHistory_transfer w A S B hx ha hBounds hR hFix hs hd.1 hPath
  exact ⟨hFit,fittedChargePrices_of_broad w f S hF ha hPart hs hb hBall hBand,
    fittedMomentPrices_of_expansion w f S hF hs hb hr ht hFit ha hPart V hV
      (hFor _ (JointColumn.vacuum S c.hbar hs.1)) hExpansion hGraph⟩

end QG.Scalar.Dynamics.Radiation
