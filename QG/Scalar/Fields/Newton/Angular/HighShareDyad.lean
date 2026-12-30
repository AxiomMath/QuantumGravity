import QG.Scalar.Fields.Newton.Angular.HighShareRow
import QG.Scalar.Fields.Newton.Angular.HighShareLog
import QG.Scalar.Fields.Newton.Angular.HighShareScales
import QG.Scalar.Fields.Newton.Evolution.HighNearScale
import QG.Scalar.Laboratory.Newton.Flow.NewtonDyadGradientLimit

/-! Remove the compact clock and logarithmic subsequences on one
moving dyad. Above the soft clock the row is locally constant and
the complementary colour is exactly zero. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Scattering QG.Scalar.Laboratory Geometry.Dirichlet Canonical.CellRegion Canonical.RadialDelay
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open Boson Recognition
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open private trialOrderedHeight from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3800000

private abbrev E := ↥freeSpace
open QG.Scalar.Dynamics.Radiation
open private highStrongFree_smul from QG.Scalar.Fields.Newton.Angular.HighShareDensity
open private strongFree_hasFDerivAt from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain

/-- Weak error relative to the differentiated partition at the
current free energy, with the cubic limit at the incident profile. -/
def highShareRowError (c : Constants) (W : Windows) (δ a L ρ : ℝ)
    (i : ℕ) (V : E → ℝ) (v x : E) : ℝ :=
  weakNorm ((ρ ^ 2)⁻¹ • newtonGradient V (ρ • v) -
    (1 - broadShare W δ a L ρ) • newtonDyadGradient c a (L/scale i * ρ^2)
      (strongFree v) (highCubic c x) x (highQuadratic c x))

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    (ha : S.blocks.a ≤ highFlightCap c) (hWide : ∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j)
    (hAngular : HighTrialAngular S.design trial.stages)
    {L ρ : ℕ → ℝ} {i : ℕ → ℕ} (hL : ∀ m, 0 < L m) (hTop : Tendsto L atTop atTop)
    (hit : Tendsto i atTop atTop) (hi : ∀ m, S.blocks.trialPower ≤ i m)
    (hs : ∀ m, 1 ≤ L m / scale (i m))
    (hNear : ∀ᶠ m in atTop, HighNearScale S.design.windows (L m) (i m))
    {v : ℕ → E} {x : E} (hv : Tendsto v atTop (𝓝 x))
    (hρ : ∀ᶠ m in atTop, ρ m ≠ 0) (ht : Tendsto ρ atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ)

include ha hWide hAngular hTop hit hi hs hNear hv hρ ht hδ

private theorem share_dyad_clock {σ : ℝ} (hσ₀ : 0 < σ)
    (hσ : Tendsto (fun m => L m / scale (i m) * ρ m^2) atTop (𝓝 σ))
    (hMin : c.mass*S.blocks.a/2 ≤ σ * strongFree x)
    (hShell : ∀ᶠ m in atTop, L m / scale (i m) * strongFree (ρ m • v m) ≤ 2*(c.mass*S.blocks.a))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m, highShareRowError c S.design.windows δ S.blocks.a (L m) (ρ m) (i m)
      (highTrialRow S.design trial.stages (hL m) (i m)) (v m) x ≤ ε := by
  let s m := L m / scale (i m)
  let n m := broadShareStage S.design.windows (L m)
  let j m := S.design.windows.stage (scale (i m))
  let K := 4*c.length^2/c.mass/(S.blocks.a/8)
  have hk := planck_pos c
  have hl : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  have hA := S.blocks.a_pos
  have hK : 0 < K := by dsimp only [K]; positivity
  have hn : Tendsto n atTop atTop := (broad_share_stage_top S.design.windows).comp hTop
  have hjt : Tendsto j atTop atTop := S.design.windows.unbounded.comp
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp hit)
  have hStage : ∀ᶠ m in atTop, n m ≤ (j m:ℝ) ∧ (j m:ℝ) ≤ 2 * n m := by
    filter_upwards [hNear,hn.eventually_ge_atTop 1] with m hNearM hnM
    exact ⟨hNearM.stageLower,hNearM.stageUpper.trans (by change n m + 1 ≤ _; linarith only [hnM])⟩
  by_cases hCap : ∃ᶠ m in atTop, s m ≤ K * (j m:ℝ)^2
  · have hWidth := (high_cone_dilation c K).and hWide
    obtain ⟨φ,hφ,hφCap⟩ := extraction_of_frequently_atTop
      (hCap.and_eventually (hjt.eventually hWidth))
    have hφt := hφ.tendsto_atTop
    obtain ⟨u,ψ,hψ,hu⟩ := high_share_log_subseq (n := n ∘ φ) (j := j ∘ φ)
      (ρ := ρ ∘ φ) (s := s ∘ φ) hK hσ₀ (hn.comp hφt) (hφt.eventually hStage)
      (ht.comp hφt) (hσ.comp hφt) (.of_forall fun m => (hφCap m).1)
    let k := φ ∘ ψ
    have hkt : Tendsto k atTop atTop := (hφ.comp hψ).tendsto_atTop
    have hRow := high_share_row S trial ha hWide (L := L ∘ k) (ρ := ρ ∘ k) (i := i ∘ k)
      (fun m => hL (k m)) (hit.comp hkt) (fun m => hi (k m)) (fun m => hs (k m))
      (fun m => (hφCap (ψ m)).1) (fun m =>
        (hφCap (ψ m)).1.trans ((hφCap (ψ m)).2.1.trans (hφCap (ψ m)).2.2))
      (hv.comp hkt) (hkt.eventually hρ) (ht.comp hkt) hσ₀ (hσ.comp hkt) (hkt.eventually hShell)
      hAngular (n := n ∘ k) (hn.comp hkt) (hkt.eventually hStage) hMin hu
    have hC := high_share_colour_limit hA hδ (n := n ∘ k) (ρ := ρ ∘ k)
      (hn.comp hkt) (hkt.eventually hρ) hu
    have hE := (strongFree_hasFDerivAt x).continuousAt.tendsto.comp (hv.comp hkt)
    have hD := newton_dyad_gradient_limit c S.blocks.a (hσ.comp hkt) hE
      (tendsto_const_nhds (x := highCubic c x)) (tendsto_const_nhds (x := x))
      (tendsto_const_nhds (x := highQuadratic c x))
    have hZero := hRow.sub ((weakHilbert.continuous.tendsto _).comp (hC.smul hD))
    rw [sub_self] at hZero
    obtain ⟨m,hm⟩ := (hZero.norm.eventually_le_const
      (by simpa only [norm_zero] using hε)).exists
    refine ⟨k m,?_⟩
    rw [highShareRowError,weakNorm,map_sub]
    exact hm
  · have hOff : ∀ᶠ m in atTop, K * (j m:ℝ)^2 < s m :=
      (not_frequently.mp hCap).mono fun _ h => lt_of_not_ge h
    have hOne := high_share_colour_off hA hδ hK hn hStage hσ hOff
    have hSmall := (ht.smul hv).norm.eventually_lt_const
      (by simpa only [zero_smul,norm_zero] using (high_phase_plateau c hA).choose_spec.1 :
        ‖(0:ℝ) • x‖ < (high_phase_plateau c hA).choose)
    obtain ⟨m,hOffM,hOneM,hSmallM⟩ := (hOff.and (hOne.and hSmall)).exists
    let P := trial.stages
    let hj := (P.onset (i m) (hi m)).choose
    let W := P.words ⟨j m,hj⟩
    have hGerm : highTrialRow S.design P (hL m) (i m) =ᶠ[𝓝 (ρ m • v m)] fun _ => 0 := by
      rw [high_trial_row_eq S.design P (hL m) (hi m) hj]
      exact (high_physical_split S.design S.fit.region.profiles hA (i m) (hL m)
        (P.start.trans hj) (P.lower _ hj) (P.upper _ hj) (P.widths _ hj)
        W.saturation W.slack (S.fit.region.profiles.epsilon_pos _) (hAngular ⟨j m,hj⟩)
        (ρ m • v m) hSmallM).2 (.inr hOffM)
    have he : broadShare S.design.windows δ S.blocks.a (L m) (ρ m) = 1 := hOneM
    refine ⟨m,?_⟩
    rw [highShareRowError,he,sub_self,zero_smul,sub_zero,newtonGradient,
      hGerm.fderiv_eq (𝕜 := ℝ),fderiv_const_apply,map_zero,smul_zero,weakNorm,map_zero,norm_zero]
    exact hε.le

/-- No fixed floor on the unscaled centre is required. Compactness
of the moving mass, followed by division by the nonzero limiting
energy, produces the positive limiting clock. -/
theorem high_share_dyad (hx : 0 < weakNorm x)
    (hShell : ∀ᶠ m in atTop, L m / scale (i m) * strongFree (ρ m • v m) ∈
      Icc (c.mass*S.blocks.a/2) (2*(c.mass*S.blocks.a)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m, highShareRowError c S.design.windows δ S.blocks.a (L m) (ρ m) (i m)
      (highTrialRow S.design trial.stages (hL m) (i m)) (v m) x ≤ ε := by
  obtain ⟨e,he,φ,hφ,hEnergy⟩ := isCompact_Icc.tendsto_subseq' hShell.frequently
  have hφt := hφ.tendsto_atTop
  have hx₀ : 0 < strongFree x := by rw [strongFree_weakNorm]; exact pow_pos hx 2
  have hE := (strongFree_hasFDerivAt x).continuousAt.tendsto.comp (hv.comp hφt)
  have he₀ : 0 < e := (half_pos trial.bounds.scale_pos).trans_le he.1
  have hσ : Tendsto (fun m => L (φ m) / scale (i (φ m)) * ρ (φ m)^2)
      atTop (𝓝 (e / strongFree x)) := by
    apply (hEnergy.div hE hx₀.ne').congr'
    filter_upwards [hE.eventually_ne hx₀.ne'] with m hm
    change strongFree (v (φ m)) ≠ 0 at hm
    change L (φ m) / scale (i (φ m)) * strongFree (ρ (φ m) • v (φ m)) /
      strongFree (v (φ m)) = _
    rw [highStrongFree_smul,← mul_assoc,mul_div_cancel_right₀ _ hm]
  have hLower : c.mass*S.blocks.a/2 ≤ e / strongFree x * strongFree x := by
    rw [div_mul_cancel₀ _ hx₀.ne']
    exact he.1
  obtain ⟨m,hm⟩ := share_dyad_clock S trial ha hWide hAngular
    (L := L ∘ φ) (i := i ∘ φ) (ρ := ρ ∘ φ) (fun m => hL (φ m)) (hTop.comp hφt)
    (hit.comp hφt) (fun m => hi (φ m)) (fun m => hs (φ m)) (hφt.eventually hNear)
    (hv.comp hφt) (hφt.eventually hρ) (ht.comp hφt) hδ (div_pos he₀ hx₀) hσ hLower
    ((hφt.eventually hShell).mono fun _ h => h.2) hε
  exact ⟨φ m,hm⟩

end QG.Scalar.Fields
