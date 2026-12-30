import QG.Scalar.Dynamics.Radiation.Profiles.BroadProfilePass
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadEntryFlight
import QG.Scalar.Dynamics.Radiation.Profiles.BroadFitted

/-! The fitted history at free radial dates. The signed passes,
translated impulses and observations all use the same sequence of centres. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Canonical.RadialDelay (Windows legEnergy)

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {W : Windows} {L b : ℕ → ℝ} {x y : ℕ → Amp}

variable {N j₀ visible : ℕ} {η Ec δ a : ℝ} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {Z : Choice c C 25 η j₀ W}
    {F : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c}
    {d : ℕ → ℝ} {j : ℕ → ℕ} {sign : Bool}

open Recognition QG.Spectral
variable {A : Shear c} {u : History}
    {X : Realized c} {f : Factors X} {S : Sectors X.H}

/-- The unscaled amplitudes at the successive cuts, including both
colours at both occurrences of the regular map. -/
def BroadFreePath (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (δ a : ℝ) (j : ℕ → ℕ) (A : Shear c) (L b : ℕ → ℝ) :
    History → (ℕ → Amp) → (ℕ → Amp) → Prop
  | [], x, y => y = x
  | (z,T)::u, x, y => ∃ p q, BroadProfilePass C w δ a j false L x p ∧
      BroadProfilePass C w δ a j true L (broadKick A L b z p) q ∧
      BroadFreePath C w δ a j A L b u (fun n => freeFlight T (q n)) y

theorem broad_free_path (C : WickVertexCubeFamily N) (hw : QG.Scalar.Integration.RegisteredSplitting.Scheduled W j₀ w)
    (hδ : 0 < δ) (ha : 0 < a) (A : Shear c) (hL : Tendsto L atTop atTop)
    (hb : Tendsto b atTop (𝓝 0)) {B : ℝ} (hB : 0 < B) (hu : ∀ᶠ n in atTop, d n ≤ B*L n)
    (hm : ∀ᶠ n in atTop, d n/8 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 8*d n)
    (u : History) (hx : BroadEntry c L b x) :
    ∃ y, BroadFreePath C w δ a j A L b u x y ∧ BroadEntry c L b y := by
  induction u generalizing x with
  | nil => exact ⟨x,rfl,hx⟩
  | cons z u ih =>
    obtain ⟨z,T⟩ := z
    obtain ⟨p,hp⟩ := broad_profile_pass C hw hδ ha false hL hb hB hu hm hx
    have hK := (hp.entry hw hL hx).kick A z hL hb
    obtain ⟨q,hq⟩ := broad_profile_pass C hw hδ ha true hL hb hB hu hm hK
    obtain ⟨y,hy,hExit⟩ := ih ((hq.entry hw hL hK).flight T)
    exact ⟨y,⟨p,q,hp,hq,hy⟩,hExit⟩

theorem BroadFreePath.history (h : BroadFreePath C w δ a j A L b u x y)
    (hw : QG.Scalar.Integration.RegisteredSplitting.Scheduled W j₀ w) (hs : SmallSignal L b)
    (hx : BroadEntry c L b x)
    (hReg : ∀ {p q : ℕ → Amp} {s : Bool}, BroadEntry c L b p →
      BroadProfilePass C w δ a j s L p q →
      BroadMotion X S L (broadFrameLabel c L p) (broadFrameLabel c L q)
        (fun _ => if s then f.regular else f.regular.symm))
    (hWait : ∀ {p : ℕ → Amp}, BroadEntry c L b p → ∀ T : ℝ,
      BroadMotion X S L (broadFrameLabel c L p)
        (broadFrameLabel c L (fun n => freeFlight T (p n))) (fun n => pulseRadialWait f (L n*T))) :
    BroadHistory f S A L b u (broadFrameLabel c L x) (broadFrameLabel c L y) := by
  have hb := hs.2.mono_right nhdsWithin_le_nhds
  induction u generalizing x with
  | nil =>
    change y = x at h
    cases h
    exact EventuallyEq.rfl
  | cons z u ih =>
    obtain ⟨z,T⟩ := z
    obtain ⟨p,q,hp,hq,hTail⟩ := h
    have hIn := hp.entry hw hs.1 hx
    have hOut := hIn.kick A z hs.1 hb
    have hEnd := hq.entry hw hs.1 hOut
    exact ⟨broadFrameLabel c L p,broadFrameLabel c L (broadKick A L b z p),
      broadFrameLabel c L q,broadFrameLabel c L (fun n => freeFlight T (q n)),
      (hIn.labels hs.1 hb W).1.centre,(hOut.labels hs.1 hb W).1.centre,hIn.kick_eq A z hs.1,
      hReg hx hp,hReg hOut hq,hWait hEnd T,ih hTail (hEnd.flight T)⟩

open private xWeight_zero from QG.Scalar.Geometry.Dirichlet.FluxLaw
open private free_energy_ray_derivative from QG.Scalar.Dynamics.Radiation.Counting.LargeClassicalEndpoint

theorem broad_frame_zero (c : Constants) (L : ℕ → ℝ) : broadFrameLabel c L 0 = 0 := by
  funext n k
  simp [broadFrameLabel,toEnergy,toAmp,weightedAmp]

/-- On the free branch the scalar and its full ray gradient are explicit. -/
theorem broad_fitted_free {e : Canonical.Background X} {y : ℕ → Amp}
    (hEnd : FittedReturn e u b y)
    (hPath : BroadHistory f S A L b u 0 (fun n => L n • toAmp c (y n)))
    (hTime : BroadTimeSteps f S L b y y (fun n => normAmp (y n)^2)) :
    BroadFittedPath e f S A u L b := by
  refine ⟨y,fun n t => t • y n,fun _ z => normAmp z^2,hEnd,?_,?_,hPath,?_⟩
  · refine .of_forall fun n => ⟨by simp [normAmp_zero],?_⟩
    intro t _
    exact free_energy_ray_derivative (by simpa only [ScalarModel.X, xWeight_zero] using hEnd.1 n 0) t
  · intro m
    refine ⟨0,le_rfl,.of_forall fun n t _ => ?_⟩
    rw [sub_self,zero_mul]
    have h₀ : xWeight m 0 = 0 := by funext k; simp [xWeight,weightedAmp]
    simp only [ScalarModel.X,xNorm,h₀,normAmp_zero,le_refl,and_true]
    exact zero_amplitude
  · simpa only [one_smul] using hTime

end QG.Scalar.Dynamics.Radiation
