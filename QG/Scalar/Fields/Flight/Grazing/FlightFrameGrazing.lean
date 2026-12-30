import QG.Scalar.Fields.Flight.Screen.FlightFrameAxis
import QG.Scalar.Fields.Flight.Screen.FlightFramePhysical
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchPath

/-! The inverse geometric normalization on the four grazing sites of the
registered pilot. The resolution threshold precedes the predicted member,
the compact tensor and every admissible list of corrections. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped InnerProductSpace ContDiff Matrix SchwartzMap Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson QG.Scalar.Geometry QG.Scalar.Laboratory Canonical QG.Scalar.Measurements.Stations
open QG.Scalar.Geometry.Dirichlet (StationaryEnergy)
open QG.Scalar.Laboratory.NativePilotAdmission
open private launchPath_coefficients from QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchPath
open private faceFlatComplexFourier_eq_grazing from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingFourier

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}

/-- Take q empty for the leading frame. At any finite order the same
initial inverse on both real launches has the correct ordinary packet
and the core costs required by both powered bank tests. -/
theorem flight_frame_grazing (B : SeedBox e hχ b τ center) (hτ : 0 < τ)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    (L : ℕ) {V : ℝ} (hV : 1 ≤ V) (R₀ : ℝ) (D : PilotSettings.Design)
    (κ : Fin 6 → ℝ) (hκ : ∀ i, 1 ≤ κ i) :
    ∃ R ≥ R₀, 1 ≤ R ∧ ∃ D₀ ≥ (0:ℝ),
    (∀ θ ∈ closedBall center B.r, ∃ Y : FrameOp, FlightFrameSlice B θ D₀ Y ∧
      ∀ q : List (Factor), q.length ≤ L → (∀ d ∈ q, FlightFrameShift b V d) →
        ∃ T : Tangent, FlightFrameAt b R Y q T) ∧
    ∃ χ : ContDiffBump (0 : Space3), ∃ a : Space3 → ℂ,
    ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧ (∀ x ∈ tsupport a, χ.rOut < ‖x‖) ∧
    (∀ x, ‖x‖ ∈ Icc (3*b/4) (5*b/4) → a x = 1) ∧
    ∃ A > (0:ℝ), ∃ K ≥ (1:ℝ), ∃ n : ℕ → ℕ, ∃ P : ℕ → ℕ → ℝ, (∀ r j, 1 ≤ P r j) ∧
    ∃ M ≥ (1:ℝ), ∃ H ≥ (1:ℝ), ∀ ε > (0:ℝ),
    ∀ᶠ N : ℕ in atTop, ∀ i : Fin 6, 2 ≤ i.val → ∀ y p : Space3,
    b-‖y‖ = D.depth/N → ‖p‖ = 1 → 1-(⟪y,p⟫_ℝ / ‖y‖)^2 = D.grazingSine^2/N →
    let l := Real.sqrt (κ i * ScalarModel.Stations.frequency N i)
    let w := (N:ℝ)⁻¹
    1 ≤ l ∧ (N:ℝ)^(1/8:ℝ) ≤ l*w ∧
    let v := pilotGrazingLaunchTensor χ a (A:ℂ) l y p
    let m := Real.sqrt (∑ i, ∑ j, ∫ x, ‖v i j x‖^2)
    w/K ≤ m ∧ m ≤ K*w ∧
    ∃ (U W : TT) (g : Axis × Axis → 𝓢(Space3, ℂ)) (z : Amp),
      (∀ i j x, g (i,j) x = ((m⁻¹:ℝ):ℂ) * v i j x ∧
        (U.val i j x : ℂ) + Complex.I * (W.val i j x : ℂ) = g (i,j) x) ∧
      (∀ i j x, x ∉ tsupport a → U.val i j x = 0 ∧ W.val i j x = 0) ∧
      z = fourierSlice (U,0) + Complex.I • fourierSlice (W,0) ∧
      (∀ k, z k sc = 0 ∧ ∀ i j, z k (tt i j) = faceFlatComplexFourier (g (i,j)) k) ∧
      SmoothEnergy z ∧ Amplitude z ∧ normAmp z = 1 ∧
      (∀ {θ : Param} {Y : FrameOp}, FlightFrameSlice B θ D₀ Y →
        ∀ {q : List (Factor)}, q.length ≤ L → (∀ d ∈ q, FlightFrameShift b V d) →
        ∀ {T : Tangent}, FlightFrameAt b R Y q T →
        let lam := (B.A θ).ψ (0,‖y‖)^4
        FlightFrameAxis c T N l R M H ε lam z ∧
        FlightFrameAxis c T N l R M H ε lam (Complex.I • z) ∧
        let f := flightFrameSeed c T l z
        let h := flightFrameSeed c T l (Complex.I • z)
        |(pairAmp (toAmp c f) (toAmp c h)).im - 1| ≤ ε) ∧
      ∀ r : ℕ,
      (∀ d, (∫ k in {k : Space3 | 1/2*l^2 ≤ ‖k-l^2 • p‖}, ‖z k d‖^2) ≤ (P r 0*(l⁻¹)^r)^2) ∧
      ‖pairAmp z (realMate z)‖ ≤ P r 0*(l⁻¹)^r ∧
      ∃ u : ℕ → Component → MvPolynomial (Fin 3) ℂ, (∀ e, u e sc = 0) ∧
      (∀ e ≤ 2*r, ∀ d, (u e d).totalDegree ≤ n r+e*(2*r+2) ∧
        ∀ h, ‖AddMonoidAlgebra.coeff (u e d) h‖ ≤ P r 0) ∧
      ∃ f : Component → 𝓢(Space3, ℂ),
        (∀ d x, f d x = pilotGrazingSeries l y p (Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ))
          u (2*r) d x) ∧
        ∀ j : ℕ, ∀ d, let weight := fun k : Space3 => (1+‖k‖/l^2)^j
        (∫ k, (weight k * ‖z k d - faceFlatComplexFourier (f d) k‖)^2) ≤
          (P r j*(l⁻¹)^r)^2 := by
  obtain ⟨R,hR,hR₁,D₀,hD₀,hFrame⟩ := flight_frame_physical B hτ E hLift hRadius L V R₀
  obtain ⟨χ,a,ha,hc,hs,hOne,A,hA,K,hK,n,P,hP,C,hC,M,hM,E',hE,J,hJ,hSite⟩ :=
    flight_frame_site c D B.spans.1 hR₁ κ hκ
  obtain ⟨H,hH,hRate⟩ := flight_frame_axis B hD₀ L hV hC hJ hM hE κ hκ
  refine ⟨R,hR,hR₁,D₀,hD₀,?_,χ,a,ha,hc,hs,hOne,A,hA,K,hK,n,P,hP,M,hM,H,hH,?_⟩
  · intro θ hθ
    obtain ⟨Y,hY,hList⟩ := hFrame θ hθ
    exact ⟨Y,hY,fun q hq hShift => hList q hq (fun d hd => (hShift d hd).1)⟩
  have hInv : Tendsto (fun N : ℕ => (N:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hNear : ∀ᶠ N : ℕ in atTop, D.depth/N < b := by
    simpa only [div_eq_mul_inv] using
      (hInv.const_mul D.depth).eventually_lt_const (by simpa only [mul_zero] using B.spans.1 : D.depth*0 < b)
  intro ε hε
  filter_upwards [hSite,hRate ε hε,hNear] with N hN hN' hNearN
  intro i hi y p hy hp hAngle l w
  have hy' : y ≠ 0 := norm_pos_iff.mp (by linarith only [hy,hNearN])
  obtain ⟨hl,hScale,hLo,hHi,U,W,g,z,hg,hSupp,hzEq,hz,hSmooth,hAmp,hUnit,hLoc,hBoth,hAll⟩ :=
    hN i hi y p hy hp hAngle
  refine ⟨hl,hScale,hLo,hHi,U,W,g,z,hg,hSupp,hzEq,hz,hSmooth,hAmp,hUnit,?_,?_⟩
  · intro θ Y hY q hq hShift T hT lam
    obtain ⟨hf,hg,hf',hg',hPair⟩ := hBoth T hT.1 hT.2.1
    obtain ⟨hCut,hAxis⟩ := hN' i hi
    exact ⟨hAxis hY hq hShift hT hy' hAmp hLoc hf hf',
      hAxis hY hq hShift hT hy' (amplitude_smul Complex.I hAmp) (hLoc.phase Complex.norm_I) hg hg',
      hPair.trans hCut⟩
  intro r
  obtain ⟨hTail,hMate,u,hu,hApprox⟩ := hAll r
  choose h hh _ hGraph using hApprox
  let u₀ := launchPath_coefficients u
  let f : Component → 𝓢(Space3, ℂ) := Sum.elim h (fun _ => 0)
  refine ⟨hTail,hMate,u₀,fun _ => rfl,?_,f,?_,?_⟩
  · intro e he d
    rcases d with d|⟨⟩
    · exact hu e he d
    change (0 : MvPolynomial (Fin 3) ℂ).totalDegree ≤ _ ∧
      ∀ h, ‖AddMonoidAlgebra.coeff (0 : MvPolynomial (Fin 3) ℂ) h‖ ≤ P r 0
    simp [zero_le_one.trans (hP r 0)]
  · rintro (d|⟨⟩) x
    · exact hh d x
    have hZero (e : ℕ) : u₀ e (Sum.inr ()) = 0 := rfl
    change 0 = pilotGrazingSeries l y p _ u₀ (2*r) (Sum.inr ()) x
    rw [pilotGrazingSeries]
    symm
    apply Finset.sum_eq_zero
    intro e _
    simp [hZero,pilotGrazingWave,pilotGrazingEval]
  · intro j d weight
    rcases d with ⟨i,i'⟩|⟨⟩
    · have hSub (k : Space3) : faceFlatComplexFourier (g (i,i') - h (i,i')) k =
          faceFlatComplexFourier (g (i,i')) k - faceFlatComplexFourier (h (i,i')) k := by
        simp only [faceFlatComplexFourier_eq_grazing,map_sub,sub_apply]
      change (∫ k, (weight k * ‖z k (tt i i') - faceFlatComplexFourier (h (i,i')) k‖)^2) ≤ _
      simp_rw [fun k => (hz k).2 i i',← hSub]
      exact (hGraph (i,i') j).2
    have hf₀ : f (Sum.inr ()) = 0 := rfl
    have hz₀ (k) : z k (Sum.inr ()) = 0 := (hz k).1
    simp only [hf₀,hz₀,faceFlatComplexFourier_eq_grazing,map_zero,zero_apply,sub_zero,
      norm_zero,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),integral_zero]
    exact sq_nonneg _

end QG.Scalar.Fields
