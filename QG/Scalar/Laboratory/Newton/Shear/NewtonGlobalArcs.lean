import QG.Scalar.Fields.Newton.Profiles.NewtonEnergyRange
import QG.Scalar.Fields.Newton.Profiles.NewtonGlobalCorrection
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourMotion
import QG.Scalar.Laboratory.Newton.Shear.NewtonRadialControl
import QG.Scalar.Laboratory.Newton.Shear.NewtonTurnLoad

/-! The physical position tests and all radial prices on a single
Newton colour. The column test touches just one masked row before
the position projections. -/

noncomputable section

open Filter Set
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral
open Canonical.RadialDelay (Bump Windows)
open QG.Scalar.Integration.RegisteredNearby QG.Scalar.Integration.RegisteredSplitting
open Scattering.RadialRegistration (base)
open Geometry.Dirichlet (amplitude_norm_of_X x_sub)
open QG.Scalar.Geometry (xNorm_add_le)

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

theorem newton_arc_triangle {x y z : Amp} (hx : X 2 x) (hy : X 2 y) (hz : X 2 z) :
    xNorm 2 (x-z) ≤ xNorm 2 (x-y) + xNorm 2 (y-z) := by
  simpa only [sub_add_sub_cancel] using xNorm_add_le (x_sub hx hy) (x_sub hy hz)

/-- The unpropagated expansion is tested at the common ceiling
L^(1/4). The same velocity enters the displacement and the equation. -/
def NewtonProfileColumn (c : Constants) (H : ℕ → ℕ → Op completedHilbert)
    (L p M d : ℝ) (x g : Amp) : Prop :=
  ∃ j : ℕ, (d/8 ≤ c.mass * r j ∧ c.mass * r j ≤ 8*d) ∧
    let E := completedSectors.jointEnergy c.hbar 1
    let U := (completedSectors.displacement (L • x)).trans (completedSectors.scaling L)
    let F := H ⌈L^4⌉₊ j
    let P := (base c).F.energy.P (newtonColourBand d 10)
    ∀ v y, E.P (Iic (L^(1/8:ℝ))) v = v → Graph (E.power p) v y → ‖y‖ ≤ L^(1/4:ℝ) →
      ∀ G : Spectrum completedHilbert, Stone G (fun r => completedSectors.displacement (r • g)) →
      ∀ z, Graph G.operator v z → ∃ (α : ℝ) (q : completedHilbert.E),
        |α| ≤ L^3 ∧ E.graphBound 16 q L ∧
        (∀ w, Graph (E.power (p+p)) v w → |(⟪w,q⟫_ℂ).im| ≤ c.hbar * M * ‖y‖^2) ∧
        ‖P (F (newtonColourInput c L x v) - U (α • v + (q - c.hbar • z)))‖ ≤ L^(-31/32:ℝ)/8

/-- The initial label bound and the distance of the initial energy
to the reference suffice for the full arc, in either direction. -/
def NewtonProfileArcs (c : Constants) (s : Schedule) (visible : ℕ) (stage : ℕ → ℕ)
    (K H : Bool → ℕ → ℕ → Op completedHilbert) (near : ℕ → Op completedHilbert) : Prop :=
  ∀ {P : Set Amp}, (∀ x ∈ P, X 2 x ∧ 0 < normAmp x) → IsCompact (ampLp '' P) →
  ∀ {R : ℝ}, 0 < R → ∃ ρ > (0:ℝ), ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ L : ℝ in atTop,
  ∀ {i : Bool} {f : ℝ → Amp} {t p M B : ℝ}, |t| ≤ 1 → 46 ≤ p → B ≤ L^(1/4:ℝ) →
    normAmp (weightAmp (labelWeight 70) (f 0)) ≤ R →
    (∃ x ∈ P, xNorm 2 (toEnergy c (f 0) - x) ≤ ρ) →
    let d := L * normAmp (toEnergy c (f 0))^2
    NewtonRadialArc c L t δ f (fun u => NewtonProfileColumn c (H i) L p M d (f u)) →
    NewtonColourMotion c s visible stage (K i) (H i) near 0 L t p M B f ∧
    X 2 (toEnergy c (f 0)) ∧ X 2 (toEnergy c (f t)) ∧
    xNorm 2 (toEnergy c (f t) - toEnergy c (f 0)) ≤ ε ∧
    normAmp (weightAmp (labelWeight 70) (f t)) ≤ 2 * normAmp (weightAmp (labelWeight 70) (f 0)) ∧
    normAmp (weightAmp (labelWeight 0) (f t)) ≤ 2 * normAmp (weightAmp (labelWeight 0) (f 0))

/-- Both global position tests and the restored row are paid on the
actual plateau. The distance floor precedes the set of target curves,
their energy bounds, the tolerances and the physical trajectories. -/
theorem newton_global_arcs {n : ℕ} (c : Constants) (cube : WickVertexCubeFamily n) :
    ∀ᶠ visible : ℕ in atTop, ∀ᶠ j₀ : ℕ in atTop,
      ∀ {W : Windows} {η Ec δ a : ℝ} {Z : Choice c cube 25 η j₀ W}
        (Y : NewtonRows Z visible Ec δ a), 0 < δ → 0 < a →
      ∀ (g : Bump) (s : Schedule), ∃ space₀ : ℕ → ℝ, ∀ space ≥ space₀,
        NewtonProfileArcs c s visible (fun k => W.stage (r k))
          Y.K (Y.A true) (nearTest c g space) := by
  filter_upwards [newton_global_correction c cube] with visible hVisible
  filter_upwards [hVisible] with j₀ start W η Ec δ a Z Y hδ ha g s
  obtain ⟨space₀,installed⟩ := start Y hδ ha g s
  refine ⟨space₀,?_⟩
  intro space hSpace P hP compact R hR
  have targets (x : Amp) (hx : x ∈ P) : Amplitude x ∧ 0 < normAmp x :=
    ⟨(amplitude_norm_of_X (hP x hx).1).1,(hP x hx).2⟩
  obtain ⟨b,hb,A,hA,r₀,hr₀,energy⟩ := newton_energy_range targets compact
  obtain ⟨C,hC,load⟩ := newton_turn_load c (R := 2*R) (by positivity)
  obtain ⟨τ,hτ,correct⟩ := installed space hSpace targets compact hb
    (hA.trans_le (le_max_left A C))
  let ρ := min τ r₀ / 2
  have hρ : 0 < ρ := half_pos (lt_min hτ hr₀)
  refine ⟨ρ,hρ,?_⟩
  intro ε hε
  obtain ⟨κ,hκ,control⟩ := newton_radial_controls c hR (lt_min hε hρ)
  refine ⟨κ,hκ,?_⟩
  filter_upwards [correct,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : 0 < (1/4:ℝ))).eventually_ge_atTop (2*R)]
    with L restore hL large
  intro i f t p M B ht hp hB hStart close d arc
  obtain ⟨x,hx,hClose⟩ := close
  have path := control hL ht hStart arc
  have h0 := (path 0 left_mem_uIcc).2.1
  obtain ⟨_,hend,h70,hIR,hDist,_⟩ := path t right_mem_uIcc
  refine ⟨?_,h0,hend,hDist.trans (min_le_left _ _),h70,hIR⟩
  have hL₀ := zero_lt_one.trans_le hL
  have hw := (hP x hx).1
  have hEntry := energy x hx (amplitude_norm_of_X h0).1
    (((amplitude_norm_of_X (x_sub h0 hw)).2.trans hClose).trans
      ((half_le_self (lt_min hτ hr₀).le).trans (min_le_right _ _)))
  have hlo : b*L ≤ d :=
    (mul_le_mul_of_nonneg_right hEntry.1 hL₀.le).trans_eq (mul_comm _ _)
  have hhi : d ≤ max A C * L := (mul_comm _ _).trans_le
    (mul_le_mul_of_nonneg_right (hEntry.2.trans (le_max_left _ _)) hL₀.le)
  refine ⟨arc.1,arc.2.1,?_⟩
  intro d' u hu
  obtain ⟨hW,hX,hN,_,hStep,drift,v,hv,hv₁,hv₁₇,hvN,hd,hd₁,j,hj,column⟩ := path u hu
  have he := (amplitude_norm_of_X hX).1
  have hNear : normAmp (toEnergy c (f u) - x) ≤ min τ r₀ := by
    refine (amplitude_norm_of_X (x_sub hX hw)).2.trans
      ((newton_arc_triangle hX h0 hw).trans ?_)
    exact (add_le_add (hStep.trans (min_le_right _ _)) hClose).trans_eq (add_halves _)
  have bounds := energy x hx he (hNear.trans (min_le_right _ _))
  have hWeight := hN.trans (mul_le_mul_of_nonneg_left hStart (by norm_num))
  have h₆₅ := (newton_lower_label (by decide : 65 ≤ 70) (arc.1 u) (hW 70)).2.trans
    (hWeight.trans large)
  have h₁₇ := (newton_lower_label (by decide : 17 ≤ 65) (arc.1 u) (hW 65)).2.trans h₆₅
  have h₁ := (newton_lower_label (by decide : 1 ≤ 70) (arc.1 u) (hW 70)).2.trans hWeight
  have mean := (load (arc.1 u) hW h₁).1
  refine ⟨hW,he,sq_nonneg _,h₁₇,drift,v,hv,hv₁,hv₁₇,hvN,hd,hd₁,?_⟩
  intro E U P' ξ w y hCut hy hyN G hG z hz input
  have hPrice := hyN.trans hB
  obtain ⟨α,q,hα,hq,form,expansion⟩ := column w y hCut hy hPrice G hG z hz
  exact ⟨α,q,Y.A true i ⌈L^4⌉₊ j,hα,hq,form,
    restore x hx he (hNear.trans (min_le_left _ _)) ⟨bounds.1,bounds.2.trans (le_max_left _ _)⟩
      (arc.1 u) hW h₆₅ (mean.trans (le_max_right _ _)) hlo hhi drift i j hj p hp w y hCut hy hPrice,
    expansion⟩

end QG.Scalar.Laboratory
