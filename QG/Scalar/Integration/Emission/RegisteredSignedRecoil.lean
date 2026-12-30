import QG.Scalar.Integration.Placement.RegisteredPhysicalClock
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.RecoilTransform

/-! The signed product-measure kernel on the selected polygon incidence. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw ScalarModel.Null Witness Boson QG.Approximation
open QG.Canonical
open QG.Canonical.BH.IdleLaw
open private registeredLateInput_eq from QG.Scalar.Integration.Placement.RegisteredClockRecoil

set_option autoImplicit false
set_option maxHeartbeats 1200000

section Kernel

variable {H : Hilbert}

/-- The literal signed recoil integral with time and space both measured by Lebesgue measure. -/
def signedRecoilIntegral (u : Four → H.E) (η : ℝ) (k : Space3) : H.E :=
  ∫ t : ℝ, ∫ X : Space3, (cis (-(η*t + ⟪k,X⟫_ℝ)) / (2*Real.pi)^2) • u (t,X)

theorem recoilFourier_eq_signedRecoilIntegral {u : Four → H.E} (hu : Integrable u)
    (η : ℝ) (k : Space3) : recoilFourier (H := H) u η k = signedRecoilIntegral (H := H) u η k := by
  let phase : Four → ℂ := fun q => recoilPhase q.1 η q.2 k
  have hContinuous : Continuous phase := by
    unfold phase recoilPhase cis
    fun_prop
  have hNorm (q : Four) : ‖phase q‖ ≤ ‖((2 : ℂ) * (Real.pi : ℂ)) ^ 2‖⁻¹ := by
    simp only [phase, recoilPhase, norm_div, cis, Complex.norm_exp_I_mul_ofReal, one_div, le_rfl]
  have hInt : Integrable (fun q => phase q • u q) :=
    hu.bdd_smul _ hContinuous.aestronglyMeasurable (ae_of_all _ hNorm)
  change (∫ q : Four, phase q • u q) = _
  rw [Measure.volume_eq_prod ℝ Space3] at hInt ⊢
  exact integral_prod _ hInt

/-- A representative in `L¹ ∩ L²` has the signed kernel at almost every output frequency. -/
theorem signedRecoilIntegral_ae {u : Four → H.E} (h₂ : MemLp u 2 volume) (h₁ : Integrable u) :
    ∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure Space3)),
      (QG.Scalar.Microscopic.RecoilTransform.canonical H).fourier (h₂.toLp u) p = signedRecoilIntegral (H := H) u p.1 p.2 := by
  rw [← Measure.volume_eq_prod]
  filter_upwards [QG.Scalar.Microscopic.RecoilTransform.kernel_of_memLp H h₂ h₁] with p hp
  exact hp.trans (recoilFourier_eq_signedRecoilIntegral h₁ p.1 p.2)

end Kernel

section Polygon

variable {c : Constants} {x : Realized c} {w : Field x} {J : ℝ} {barrier : Barrier}
  {f : Factors x} {B : QG.Canonical.BH.System w f J barrier}
  {radius : Radius} {cal : Body.Calibration radius} {key : ScalarModel.BH.IdleLaw.Setting}
  {P : QG.Canonical.BH.IdleLaw.Opening B key}

/-- The original momentum gate applied to the literal Bochner integral. -/
def signedRecoilWave (w : x.H.E) (u : Four → x.H.E) (k : Space3) : Wave :=
  fun η => if ‖k‖ ≤ r key.1^(3/4:ℝ) then ⟪w,signedRecoilIntegral (H := x.H) u η k⟫_ℂ else 0

private theorem clockRadial_congr_ae (P : QG.Canonical.BH.IdleLaw.Opening B key)
    (z : ScalarModel.BH.IdleLaw.Slot) (e : PartnerFrame.Signs) {a b : Wave} (h : a =ᵐ[volume] b)
    (ζ : ℝ) (y : Shape41) :
    Canonical.BH.IdleLaw.clockRadial P z e a ζ y = Canonical.BH.IdleLaw.clockRadial P z e b ζ y := by
  have hGram (j : Fin P.packed.n) : waveGram (P.packed.key j) a = waveGram (P.packed.key j) b := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae h] with t ht
    rw [ht]
  simp only [Canonical.BH.IdleLaw.clockRadial, hGram]

private theorem waveCoefficient_ae (G : Feed cal P)
    (hTransform : G.recoil = QG.Scalar.Microscopic.RecoilTransform.canonical x.H)
    (w : x.H.E) {u : RecoilSpace x.H} {rep : Four → x.H.E}
    (hRep : ⇑u =ᵐ[volume] rep) (hInt : Integrable rep) :
    ∀ᵐ k ∂(volume : Measure Space3),
      waveCoefficient G w u k =ᵐ[volume] signedRecoilWave (key := key) w rep k := by
  have hKernel : ∀ᵐ p ∂(volume : Measure Four),
      G.recoil.fourier u p = signedRecoilIntegral (H := x.H) rep p.1 p.2 := by
    rw [hTransform]
    filter_upwards [(QG.Scalar.Microscopic.RecoilTransform.canonical x.H).kernel u (hInt.congr hRep.symm)] with p hp
    rw [hp, ← recoilFourier_eq_signedRecoilIntegral hInt]
    apply integral_congr_ae
    filter_upwards [hRep] with q hq
    rw [hq]
  change ∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure Space3)),
    G.recoil.fourier u p = signedRecoilIntegral (H := x.H) rep p.1 p.2 at hKernel
  have hSwap := (Measure.measurePreserving_swap (μ := (volume : Measure Space3))
    (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae hKernel
  filter_upwards [Measure.ae_ae_of_ae_prod hSwap] with k hk
  filter_upwards [hk] with η hη
  change G.recoil.fourier u (η,k) = signedRecoilIntegral (H := x.H) rep η k at hη
  simp only [Canonical.BH.IdleLaw.waveCoefficient, signedRecoilWave, hη]

/-- The physical polygon chart and its signed read on the actual continued field. -/
def SignedPolygonPlaces (G : Feed cal P) (read : PolygonRead P) (incident out : x.H.E) : Prop :=
  read.focus out = out ∧ ∀ z : ScalarModel.BH.IdleLaw.Slot, ∀ᵐ g ∂P.frame.μ,
    ∀ w : x.H.E, ∀ᵐ k ∂volume, ∀ᵐ ζ ∂volume, ∀ᵐ y ∂volume,
      ⟪w,read.view z out (g,k,ζ,y)⟫_ℂ =
        ∑ e : PartnerFrame.Signs, ∑ b : Bool, PartnerEntry.scalarFourier e b *
          Canonical.BH.IdleLaw.clockRadial P z e
            (signedRecoilWave (key := key) w (fieldContinued G incident g (e.1,b) z) k) ζ y

/-- The `L¹` test on the original `L²` incidence representatives. -/
def IntegrableRecoilIncidence (G : Feed cal P) (incident : x.H.E) : Prop :=
  ∀ z : ScalarModel.BH.IdleLaw.Slot, ∀ᵐ g ∂P.frame.μ,
    ∀ a : PartnerFrame.Signs, Integrable (fieldContinued G incident g a z)
      ((volume : Measure ℝ).prod (volume : Measure Space3))

/-- The original `places` supplies the packed input and the physical chart incidence.
The only analytic upgrade is integrability of those same continued representatives. -/
theorem signedPolygonPlaces_of_places (G : Feed cal P) (read : PolygonRead P)
    (hTransform : G.recoil = QG.Scalar.Microscopic.RecoilTransform.canonical x.H)
    {incident out : x.H.E} (hPlace : places G read incident out)
    (hInt : IntegrableRecoilIncidence G incident) : SignedPolygonPlaces G read incident out := by
  refine ⟨hPlace.1, fun z => ?_⟩
  filter_upwards [hPlace.2 z, show ∀ᵐ g ∂P.frame.μ, _ from hInt z] with g hg hgInt
  obtain ⟨u, hRep, hRead⟩ := hg
  intro w
  have hWave : ∀ᵐ k ∂(volume : Measure Space3), ∀ a : PartnerFrame.Signs,
      waveCoefficient G w (u a) k =ᵐ[volume]
        signedRecoilWave (key := key) w (fieldContinued G incident g a z) k := by
    apply eventually_all.mpr
    intro a
    exact waveCoefficient_ae G hTransform w (hRep a) (by simpa only [Measure.volume_eq_prod] using hgInt a)
  filter_upwards [hRead w, hWave] with k hk hv
  filter_upwards [hk] with ζ hζ
  filter_upwards [hζ] with y hy
  rw [hy]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun b _ =>
    congrArg (fun a => PartnerEntry.scalarFourier e b * a) (clockRadial_congr_ae P z e (hv (e.1,b)) ζ y)

end Polygon

section Registered

variable {c : Constants} {P : WeightedAxes} {m k : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws P m) (q : CutPlan F.stopLaws P k)
    (o s : OperatingData completedHilbert)
    {C : RegisteredCollapseChoices F p o} {radius : Radius} {cal : Body.Calibration radius}
    {M : Body.Assignment (registeredFactors F p o) cal}
    {T : Canonical.BH.IdleLaw.Table C.collapse}
    (D : Canonical.BH.IdleLaw.Placement M T) (L : Chart D)

/-- The sine column formed from the original occupied late block, with the positive projection
of the installed chart. -/
def registeredOpenedClockInput (i : Bool) {R : ℝ} (hR : C.A.first ≤ R) (j : ℕ) (t : ℝ)
    (v : Letters.E) : completedHilbert.E :=
  let u := actualAt C.A i hR t v
  let a := (stoppedCut F q s).J.symm u
  let f := registeredFactors F p o
  L.positive j (D.sine j (D.Q j (f.occupied a)))

/-- The selected stopped input occupies the very same late block used in the clock chart. -/
theorem registeredOpenedClockInput_eq (i : Bool) {R : ℝ} (hR : C.A.first ≤ R)
    (j : ℕ) (t : ℝ) (v : Letters.E) :
    registeredOpenedClockInput F p q o s D L i hR j t v =
      L.positive j (D.sine j (late D C.A i hR j t v)) := by
  have h := registeredLateInput_eq F p q o s (actualAt C.A i hR t v)
  exact congrArg (fun z : completedHilbert.E => L.positive j (D.sine j (D.Q j z))) h.symm

/-- The original packed insertion uses the selected spectral incidence on the occupied sine
column. Each of its packed outputs then has the literal signed polygon read. -/
theorem registeredSignedRecoil_onPlacement (N : Link D L)
    (hTransform : ∀ key, (N.source key).recoil = QG.Scalar.Microscopic.RecoilTransform.canonical completedHilbert)
    (i : Bool) {R : ℝ} (hR : C.A.first ≤ R) (j : ℕ) (t : ℝ) (v : Letters.E)
    (hInt : ∀ key, IntegrableRecoilIncidence (N.source key)
      ((D.sigma j).P ({key.val} ×ˢ Set.univ) (registeredOpenedClockInput F p q o s D L i hR j t v))) :
    let input := registeredOpenedClockInput F p q o s D L i hR j t v
    ∃ y : Canonical.BH.IdleLaw.Live C.collapse → completedHilbert.E,
      HasSum y (D.A j input) ∧ ∀ key,
        SignedPolygonPlaces (N.source key) (N.image key)
          ((D.sigma j).P ({key.val} ×ˢ Set.univ) input) (y key) := by
  intro input
  have hFix : L.positive j input = input := by
    rw [show input = L.positive j (D.sine j (late D C.A i hR j t v)) from
      registeredOpenedClockInput_eq F p q o s D L i hR j t v]
    exact DFunLike.congr_fun (L.halves j).1.2 _
  obtain ⟨y, hSum, hPlace⟩ := N.action j input hFix
  exact ⟨y, hSum, fun key =>
    signedPolygonPlaces_of_places (N.source key) (N.image key) (hTransform key) (hPlace key) (hInt key)⟩

end Registered

end QG.Scalar.Integration
