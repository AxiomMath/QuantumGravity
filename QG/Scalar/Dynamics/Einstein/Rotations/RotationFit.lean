import QG.Scalar.Dynamics.Einstein.Rotations.RotationFirst

/-! `sp:II:dy:response-fit`. Evaluate the overlapping fits at the same slowly shrinking
radius. Taylor control of the third derivative then identifies the quadratic coefficient of
the short comparison. -/

noncomputable section
open Filter Set
open scoped Topology ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics.Radiation Canonical.BH.RegularFlow

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {S : Sectors x.H}
    {A : Shear c} {B : WhiteBasis} {U V : Unitary x.H x.H}
    {a : TestsAtMarks} {L r : ℕ → ℝ} {K : ℝ} {Y : ℕ → History → ℝ → Amp}
    {e : Canonical.Background x}

structure ResponseControlBall (a : TestsAtMarks) (L r : ℕ → ℝ)
    (Y : ℕ → History → ℝ → Amp) : Prop where
  positive : ∀ᶠ n in atTop, 0 < r n
  shrinks : Tendsto r atTop (𝓝 0)
  slow : subpower atTop L (fun n => (r n)⁻¹) 0
  third : ∀ mark ∈ a, let Z := fun n u => coordinates 0 (Y n mark.1 u)
    (∀ᶠ n in atTop, ∀ u ∈ Icc (-r n) (r n), ContDiffAt ℝ 3 (Z n) u) ∧
      ∃ C : ℕ → ℝ, (∀ᶠ n in atTop, ∀ u ∈ Icc (-r n) (r n), ‖iteratedDeriv 3 (Z n) u‖ ≤ C n) ∧
        Tendsto (fun n => C n * r n) atTop (𝓝 0)

theorem ResponseControlBall.jets (h : ResponseControlBall a L r Y)
    (hL : Tendsto L atTop atTop) (hOuter : ResponseOuter w e a L Y)
    (hRot : ResponseRotations x A S U a L r K Y) : ResponseJetBall e a L r Y := by
  have hr : SmallSignal L r := ⟨hL,tendsto_nhdsWithin_iff.mpr
    ⟨h.shrinks,h.positive.mono fun _ hn => hn.ne'⟩⟩
  refine ⟨h.positive,h.shrinks,h.slow,?_⟩
  intro mark hm Z E
  obtain ⟨hSmooth,C,hThird,hCost⟩ := h.third mark hm
  have hFirst := hRot.first e h.positive mark hm
  refine ⟨hSmooth,hFirst,?_,C,hThird,hCost⟩
  obtain ⟨hX,hClose,_⟩ := hOuter r hr h.slow mark hm
  have hValue := response_history_quadratic e mark.1 hr.2 hX hClose
  have hSeg : ∀ᶠ n in atTop, uIcc 0 (r n) ⊆ Icc (-r n) (r n) := by
    filter_upwards [h.positive] with n hn
    have h₀ := neg_nonpos.mpr hn.le
    exact uIcc_subset_Icc ⟨h₀,hn.le⟩ ⟨h₀.trans hn.le,le_rfl⟩
  have hError := response_jet_quadratic_error (Y := Z) (C := C) (v := deriv E 0)
    (h.positive.mono fun _ hn => hn.ne')
    ((hSmooth.and hSeg).mono fun _ hn u hu => hn.1 u (hn.2 hu))
    (hFirst.mono fun _ hn => hn.1.trans (response_history_zero e mark.1))
    (hFirst.mono fun _ hn => hn.2)
    ((hThird.and hSeg).mono fun _ hn u hu => hn.1 u (hn.2 hu))
    (hCost.congr' (h.positive.mono fun _ hn => by simp only [abs_of_pos hn]))
  have hHalf : Tendsto (fun n => (1/2:ℝ) • iteratedDeriv 2 (Z n) 0) atTop
      (𝓝 ((1/2:ℝ) • iteratedDeriv 2 E 0)) := by
    simpa only [sub_sub_cancel, sub_zero, Z, E] using hValue.sub hError
  simpa only [smul_smul,show (2:ℝ) * (1/2) = 1 by norm_num,one_smul] using
    hHalf.const_smul (2:ℝ)

/-- The remaining low-response data at the selected inner colour
rotation. Each signed outer comparison uses these same endpoints. -/
def ResponseRotationFit (w : Field x) (e : Canonical.Background x)
    (A : Shear c) (S : Sectors x.H) (U : Unitary x.H x.H) (a : TestsAtMarks) : Prop :=
  ∀ L, Tendsto L atTop atTop → ∃ r Y, ResponseControlBall a L r Y ∧
    ResponseOuter w e a L Y ∧ ∃ K ≥ (0:ℝ), ResponseRotations x A S U a L r K Y

theorem ResponseRotationFit.strength (h : ResponseRotationFit w e A S U a)
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)
    (hA : Assigned x f) (hB : Canonical.FactorBounds f)
    {J₀ : ℝ} (hJ : 0 < J₀) (hLow : NewtonLowSquare f S J₀) (hReg : f.regular = U.trans V)
    (hV : GraphControl x.F.energy V) (hV' : GraphControl x.F.energy V.symm)
    {win : Canonical.RadialDelay.Windows} (hFix : PowerPlacementFix x win V) :
    ResponseStrengthFit w e f S a := by
  intro L hL
  obtain ⟨r,Y,hBall,hOuter,K,hK,hRot⟩ := h L hL
  have hJets := hBall.jets hL hOuter hRot
  obtain ⟨q,hq,hChanges⟩ :=
    hRot.changes (w := w) hx hF hA hB hJ hLow hReg hV hV' hFix hJets hL hK
  exact ⟨q,Y,hq,hOuter,K,hK,hChanges⟩

end QG.Scalar.Fields
