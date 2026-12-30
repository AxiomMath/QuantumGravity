import QG.Scalar.Fields.Newton.Readings.HighPhaseMasks
import QG.Scalar.Fields.Newton.Readings.HighPhaseDilation
import QG.Scalar.Fields.Newton.Angular.HighPriceDilation
import QG.Scalar.Fields.Newton.Angular.HighPriceEdge
import QG.Scalar.Fields.Newton.Angular.NewtonEdgeLimit
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhaseBall
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalRow

/-! The two signed copies at the same strong phase point. Only the
unrestricted mass profile needs the free energy outside the finite band. -/

noncomputable section

open Filter
open scoped ContDiff Polynomial Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Scalar.Laboratory Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale Profiles)
open Geometry.Dirichlet (freeSpace)
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakNorm_physical from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private edge_parameters from QG.Scalar.Fields.Newton.Angular.NewtonEdgeLimit
open private trialOrderedHeight from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private abbrev E := ↥freeSpace

variable {c : Constants} {M : UpperMesh} {a C₀ : ℝ} {x : Realized c}
    {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)

private theorem phase_guard (F : Profiles) (ha : 0 < a) {i : ℕ}
    {Z : Set E} (hZ : Z ⊆ {z : E | ‖z‖ ≤ 1})
    (hj : 3 ≤ d.windows.stage (scale i)) {L : ℝ} (hL : 0 < L) :
    let j := d.windows.stage (scale i)
    let u := fun z => newtonGuardSymbol a (F.epsilon j) (fun p => highPhaseActivation d F i hL p z)
    HighPhaseBand Z u ∧ ∀ {f : Amp} (hy : X 2 (toEnergy c f)), u (trialStrongPoint hy) =
      newtonActivationValue d F a i (trialOrderedExteriorTaper d.windows i) f L := by
  intro j u
  have h := high_phase_activation d F i hj hL
  refine ⟨HighPhaseBand.comp (newtonGuardSymbol_smooth ha _) (fun p =>
    ⟨(h p).1.mono hZ,(h p).2.1,(h p).2.2.1⟩),?_⟩
  intro f hy
  let ζ := trialOrderedExteriorTaper d.windows i
  let w := newtonActivationLeg c F j (scale i) ζ
  have hv : (fun p => highPhaseActivation d F i hL p (trialStrongPoint hy)) =
      fun p => newtonReading f L (scale i) (w p) :=
    funext fun p => (h p).2.2.2 hy
  dsimp only [u]
  rw [hv]
  exact newtonGuardSymbol_eq_activation ha _ (newton_reading_nonneg f L
    (by unfold scale; positivity) (newtonActivationLeg_two_nonneg c F j (scale i) ζ))

/-- The physical reading identity also holds when only the energy
representative is known. The two regulated edges already appear
on the right, before inserting the laboratory Wick symbols. -/
theorem high_phase_gram {L : ℝ} (hL : 0 < L) {i : ℕ}
    (hj : P.first ≤ d.windows.stage (scale i)) {f : Amp} (hy : X 2 (toEnergy c f)) :
    let j := d.windows.stage (scale i)
    let W := P.words ⟨j,hj⟩
    let y := trialStrongPoint hy
    let D := newtonPhaseDilation (div_pos hL (by unfold scale; positivity : 0 < scale i))
    let w := newtonPhysicalEdge c a (P.start.trans hj) (P.lower j hj)
      (P.upper j hj) (P.widths j hj) (D y)
    highPhysicalRow d A.profiles a i hL (P.start.trans hj) (P.lower j hj) (P.upper j hj)
        (P.widths j hj) W.saturation W.slack y =
      newtonGramTerm d A f L i (newtonGramSoftValue W f L (scale i) w) := by
  intro j W y D w
  let height := trialOrderedHeight (b j)
  have hh : 1 ≤ height := (by norm_num : (1:ℝ) ≤ 4).trans (le_max_left _ _)
  have hr : 0 < scale i := by unfold scale; positivity
  let point (q : ℝ) := newtonOrderedPoint (fun p => highPhaseOrdered c A.profiles j q hr hL hh p y)
  let t (q : ℝ) := newtonOrderedCenter c A.profiles j q (scale i) height f L
  let copy (q : ℝ) := newtonOrderedCopyValue c a j (b j) W.saturation W.slack (point q) (w q)
  let guard := newtonGuardSymbol a (A.profiles.epsilon j)
    (fun p => highPhaseActivation d A.profiles i hL p y)
  have hPoint (q : ℝ) : point q = t q :=
    congrArg newtonOrderedPoint (funext fun p =>
      (high_phase_ordered c A.profiles (P.start.trans hj) q hr hL hh p).2.2.2 hy)
  have hGuard : guard = newtonActivationValue d A.profiles a i
      (trialOrderedExteriorTaper d.windows i) f L :=
    (phase_guard d A.profiles A.a_pos (Set.Subset.refl _) (P.start.trans hj) hL).2 hy
  have he : strongFree y = normAmp (toEnergy c f)^2 := by
    rw [strongFree_weakNorm,weakNorm_physical hy]
  change movingOrderedWaitTaylorMassProfile c a (L / scale i * strongFree y)^2 *
    (scale i / L * guard ^ 2 * (copy 1 + 1/7 * trialOrderedSineSymbol a (point 1)^2 *
      (copy 1 - copy 2))) = _
  rw [he,hGuard,hPoint]
  simp only [copy,hPoint,newtonGramTerm,newtonGramValue,newtonGramSoftValue,mul_pow]
  unfold t
  ring

/-- Retain the angular cutoff, sine, reserve label and both saturation
polynomials at the two physical lower edges. The scalar equality holds
on the whole energy space of order two, including arbitrary variations. -/
theorem high_phase_row (hWidth : Tendsto ℓ atTop atTop)
    (hRadius : 3 * Real.sqrt (c.mass*a) ≤ (high_price_edge c).choose)
    {ρ : ℝ} (hρ : ρ ≤ newtonPhaseRadius c a) (hUnit : ρ ≤ 1) :
    ∀ᶠ i : ℕ in atTop, ∀ {L : ℝ} (hL : 0 < L), 1 ≤ L / scale i →
      ∃ u : E → ℝ,
        HighPhaseBand {z : E | ‖z‖ ≤ ρ ∧ L / scale i * strongFree z ≤ 2*(c.mass*a)} u ∧
        (∀ {f : Amp}, Amplitude f → ∀ hy : X 2 (toEnergy c f),
          movingOrderedWaitTaylorMassProfile c a (L / scale i * strongFree (trialStrongPoint hy)) ^ 2 *
            u (trialStrongPoint hy) = newtonSignedValue d P f L i) ∧
        ∃ (hj : P.first ≤ d.windows.stage (scale i)) (hℓ : 1 ≤ ℓ (d.windows.stage (scale i))),
          let j := d.windows.stage (scale i)
          let W := P.words ⟨j,hj⟩
          let V := highPhysicalRow d A.profiles a i hL (P.start.trans hj) (P.lower j hj)
            (P.upper j hj) (zero_lt_one.trans_le hℓ) W.saturation W.slack
          let V₀ := highOrdinaryRow d A.profiles a i hL (P.start.trans hj) (P.lower j hj)
            (P.upper j hj) (zero_lt_one.trans_le hℓ) W.saturation W.slack
          let g := highAngularRow d A.profiles a i hL (P.start.trans hj) (P.lower j hj)
            (P.upper j hj) (zero_lt_one.trans_le hℓ) W.saturation
          (∀ z, movingOrderedWaitTaylorMassProfile c a (L / scale i * strongFree z)^2 * u z = V z) ∧
          HighPhasePrice {z : E | ‖z‖ ≤ ρ} V₀ ∧ (∀ v z, V₀ (newtonTranslate v z) = V₀ z) ∧
          HighPhaseBand {z : E | ‖z‖ ≤ ρ ∧ L / scale i * strongFree z ≤ 2*(c.mass*a)} g ∧
          let hr : 0 < scale i := by unfold scale; positivity
          let hh : 1 ≤ trialOrderedHeight (b j) := (by norm_num : (1:ℝ) ≤ 4).trans (le_max_left _ _)
          let z (q : ℝ) (y : E) :=
            newtonOrderedPoint (fun k => highPhaseOrdered c A.profiles j q hr hL hh k y)
          let w (q : ℝ) (y : E) := newtonPhysicalEdge c a (P.start.trans hj)
            (P.lower j hj) (P.upper j hj) (P.widths j hj) (newtonPhaseDilation (div_pos hL hr) y) q
          (∀ q, 1 ≤ q → NewtonKernelPair (fun y =>
            newtonOrderedCopyValue c a j (b j) W.saturation W.slack (z q y) (w q y))) ∧
          NewtonKernelPair (fun y => trialOrderedSineSymbol a (z 1 y)^2) := by
  have hTop : Tendsto (fun i => d.windows.stage (scale i)) atTop atTop :=
    d.windows.unbounded.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  let r := (high_price_edge c).choose
  obtain ⟨hr₀,hEdge⟩ := (high_price_edge c).choose_spec
  filter_upwards [eventually_ge_atTop m,(edge_parameters a hTop).2.eventually_le_const hr₀,
    (hWidth.comp hTop).eventually_ge_atTop 1] with i hi hβ hℓ
  intro L hL hRatio
  let Z := {z : E | ‖z‖ ≤ ρ ∧ L / scale i * strongFree z ≤ 2*(c.mass*a)}
  have hZ : Z ⊆ {z : E | ‖z‖ ≤ 1} := fun _ hz => hz.1.trans hUnit
  have hBall : Z ⊆ (newtonPhaseDilation (zero_lt_one.trans_le hRatio)) ⁻¹' {z : E | ‖z‖ ≤ r} :=
    fun _ hz => (newton_phase_ball c A.a_pos hRatio (hz.1.trans hρ) hz.2).trans hRadius
  let j := d.windows.stage (scale i)
  have hj : P.first ≤ j := (P.onset i hi).choose
  have h₃ := P.start.trans hj
  have hb := P.lower j hj
  have hbj := P.upper j hj
  have hℓ₀ : 0 < ℓ j := zero_lt_one.trans_le hℓ
  let W := P.words ⟨j,hj⟩
  let height := trialOrderedHeight (b j)
  have hh : 1 ≤ height := (by norm_num : (1:ℝ) ≤ 4).trans (le_max_left _ _)
  have hr : 0 < scale i := by unfold scale; positivity
  let w (z : E) := newtonPhysicalEdge c a h₃ hb hbj hℓ₀
    (newtonPhaseDilation (div_pos hL hr) z)
  let z (q : ℝ) := highPhaseOrdered c A.profiles j q hr hL hh
  let point (q : ℝ) (y : E) := newtonOrderedPoint (fun p => z q p y)
  let copy (q : ℝ) (y : E) := newtonOrderedCopyValue c a j (b j) W.saturation W.slack
    (point q y) (w y q)
  let guard (y : E) := newtonGuardSymbol a (A.profiles.epsilon j)
    (fun p => highPhaseActivation d A.profiles i hL p y)
  have legs := high_phase_ordered c A.profiles h₃
  have hz (q : ℝ) (p : Fin 5) : HighPhaseBand Z (z q p) := by
    have h := legs q hr hL hh p
    exact ⟨h.1.mono hZ,h.2.1,h.2.2.1⟩
  obtain ⟨hTr,hCut⟩ := high_phase_dilation_edge c a h₃ hb hbj hℓ₀ (div_pos hL hr)
  have hw (q : ℝ) (hq : 1 ≤ q) :
      HighPhaseBand Z (fun y => (w y q).1) ∧ HighPhaseBand Z (fun y => (w y q).2.1) ∧
        HighPhaseBand Z (fun y => (w y q).2.2) := by
    obtain ⟨h₁,h₂,h₃'⟩ := hEdge h₃ hb hbj hℓ hβ hq
    exact ⟨⟨(h₁.dilation hRatio).mono hBall,fun v y => congrArg (fun t => (t q).1) (hTr v y),
      hCut.mono fun _ hn y => congrArg (fun t => (t q).1) (hn y)⟩,
      ⟨(h₂.dilation hRatio).mono hBall,fun v y => congrArg (fun t => (t q).2.1) (hTr v y),
      hCut.mono fun _ hn y => congrArg (fun t => (t q).2.1) (hn y)⟩,
      ⟨(h₃'.dilation hRatio).mono hBall,fun v y => congrArg (fun t => (t q).2.2) (hTr v y),
      hCut.mono fun _ hn y => congrArg (fun t => (t q).2.2) (hn y)⟩⟩
  have hc (q : ℝ) (hq : 1 ≤ q) : HighPhaseBand Z (copy q) :=
    high_phase_copy c A.a_pos hb j W.saturation W.slack
      (w := fun y => w y q) (hz q) (hw q hq)
  have hG := phase_guard d A.profiles A.a_pos hZ h₃ hL
  have hSq : HighPhaseBand Z (fun y => guard y ^ 2) :=
    HighPhaseBand.comp (g := fun p : Fin 1 → ℝ => p 0 ^ 2) (by fun_prop) (fun _ => hG.1)
  have hA (k : Fin 7) : HighPhaseBand Z (highPhaseActivation d A.profiles i hL k) := by
    have h := high_phase_activation d A.profiles i h₃ hL k
    exact ⟨h.1.mono hZ,h.2.1,h.2.2.1⟩
  obtain ⟨hMask,hAngle⟩ := high_phase_masks A.a_pos (A.profiles.epsilon j)
    W.saturation hA (hw 1 le_rfl).1
  obtain ⟨hOrd,hOrdInv⟩ := high_phase_masked c A.a_pos hUnit (L / scale i)
    (high_phase_soft a (scale i/L) hMask (hc 1 le_rfl) (hc 2 (by norm_num)) (hz 1))
  refine ⟨_,high_phase_soft a (scale i/L) hSq (hc 1 le_rfl) (hc 2 (by norm_num)) (hz 1),?_,
    hj,hℓ,fun _ => rfl,hOrd,hOrdInv,hAngle,?_⟩
  · intro f hf hy
    have hWick : newtonDyadWick d a (fun k => b k) ℓ f L i = w (trialStrongPoint hy) :=
      newton_physical_shell c a h₃ (fun k => b k) ℓ hb hbj hℓ hL hr hf hy
    rw [newtonSignedValue,newtonDyadValue,dite_eq_left hi,hWick]
    exact high_phase_gram d P hL hj hy
  · have hSine := (HighPhaseBand.comp (newton_ordered_sine_smooth a) (hz 1)).1.1
    refine ⟨fun q hq => (hc q hq).1.1,?_⟩
    change NewtonKernelPair (fun y => trialOrderedSineSymbol a (point 1 y)^2)
    simpa only [pow_two, Function.comp_apply] using hSine.mul hSine

end QG.Scalar.Fields
