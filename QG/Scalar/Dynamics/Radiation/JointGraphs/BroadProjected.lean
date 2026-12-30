import QG.Scalar.Dynamics.Radiation.Profiles.BroadTaylorGraph
import QG.Scalar.Dynamics.Radiation.Profiles.BroadPure
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadNorm
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadFinalRate
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadReference
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadProjection
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadInterior

/-! The ordered Taylor estimate after projection onto the intermediate physical cap. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

open Scattering

variable {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {i : ℕ} {L : ℝ} {hL : 1 ≤ L} {f : Amp} {hf : Amplitude f}

set_option quotPrecheck false in
local notation "EnergyCore" => movingEnergyCore (completedSectors.fock c.hbar).energy

open Scattering.RadialRegistration (base)

private theorem broad_power_price {H : Hilbert} {E : Spectrum H} (hE : E.nonnegative)
    {m n : ℕ} (hmn : m ≤ n) (v : movingEnergyCore E) :
    ‖movingCorePower E m v‖ ≤ ‖movingCorePower E n v‖ := by
  obtain ⟨u,hu,hN⟩ := powerMono hE (show (m : ℝ) ≤ n by exact_mod_cast hmn)
    (movingCorePower_graph E n v)
  rwa [← graphUnique (movingCorePower_graph E m v) hu] at hN

/-- The reference shell acts on a smooth graph input. Project its output before
translation, so the physical energy ceiling does not constrain the comoving graph. -/
theorem broad_projected (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a) (M : ℕ → ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (hL : 1 ≤ L) {R : ℝ} (hR : 1 ≤ R), R ≤ L^(41/100:ℝ) →
      ∀ i, L^(98/100:ℝ) ≤ idealColourCutRadius w i →
        idealColourCutRadius w i ≤ L^(102/100:ℝ) →
      ∀ (B : ℝ) {y : Amp}, SmoothEnergy y → (∀ m ≤ 141, xNorm m y ≤ M m) →
      ∀ hf : Amplitude (toAmp c y), normAmp (toAmp c y) ≤ L^(1/20000:ℝ) →
      ∀ {Y}, BroadTaylorRow C w i δ a B hL hf Y →
      ∀ {D : ℝ} (hD : 0 ≤ D), 2*L^(201/200:ℝ) ≤ D → D ≤ L^(11/10:ℝ) →
        let s := idealColourCutRadius w i
        let e := broadCoreScale c (hR.trans (le_max_left R (L/s)))
        let S := completedSectors
        let E := (S.fock c.hbar).energy
        let f := toAmp c y
        let U := (S.displacement (L • f)).trans (S.scaling L)
        let H := newtonGlobalSmooth c δ a B s (w.J i)
        let X := E.P (Iic ((3/2)*L^(201/200:ℝ)))
        let T := broadReference C w hD i
        ∀ v : movingEnergyCore E,
          ‖X ((H*T*H) (U v.1)) - X (U (Y v).1)‖ ≤
            L^(-932/1000:ℝ)*R^(3/2:ℝ)*‖movingCorePower E 93 (e v)‖ := by
  filter_upwards [broad_taylor_graph C w hδ ha 46 M, broad_cubic_pure C w,
    broad_reference_clip C w, broad_reference_band C w, broad_sandwich_rate,
    broad_final_rate] with L taylor pure clip band rate final
  intro hL R hR hRange i hs hs' B y hy hM hf hSize Y hY D hD hLo hHi s e S E f U H X T v
  obtain ⟨hX,G,Q,P,hC,hSpec,hPrice⟩ := taylor hL hR hRange i hs hs' B hy hM hf hSize hY
  obtain ⟨_,_,_,_,_,_,_,_,_,hPure⟩ := rate.2 hR hRange hs
  obtain ⟨hFP,_,hFinal,_⟩ := final hR hRange
  let F := broadContracted L (newtonCubicScalar C w i L f/L^2) (newtonCubicLine c L G) Q
  let u := (S.scaling L).symm (newtonCubicShell C w i (newtonCubicScaled c hL (P v)))
  let K := ‖movingCorePower E 93 (e v)‖
  let J := R^(3/2:ℝ)
  have hL₀ := zero_lt_one.trans_le hL
  have hR₀ := zero_lt_one.trans_le hR
  have hE : E.nonnegative := (S.energyScale c.quantum).nonnegative
  have hH : NewtonColourMask c H := newton_global_smooth_mask c δ a B s (w.J i)
  have hXn (z : completedHilbert.E) : ‖X z‖ ≤ ‖z‖ :=
    Events.contract ⟨E.P,E.unit,E.symm,E.inter⟩ measurableSet_Iic z
  have hMain : X (T (U (P v).1)) = X (U u + U (F (P v)).1) := by
    obtain ⟨h,hEq⟩ := hC.translate (broad_cubic_soft c hL hy hf) (P v)
    refine (broad_reference_output C w hD i ⟨U (P v).1,h⟩ (band hD hLo i).1).trans ?_
    rw [hEq,map_add]
    rfl
  have h₁ : ‖H (U v.1) - U (P v).1‖ ≤ L^(-9:ℝ)*K :=
    (hSpec v).trans (mul_le_mul_of_nonneg_left
      (broad_power_price hE (by decide : 46 ≤ 93) (e v)) (by positivity))
  have h₂ : ‖U u‖ ≤ L^(-939/1000:ℝ)*J*K := by
    unfold u
    rw [U.norm_map,LinearIsometryEquiv.norm_map]
    have hp := broad_graph_apply (T := P) hX (hPrice 3 (by decide)).1 v
    have hP : ‖movingCorePower E 3 (e (P v))‖ ≤ L^(1/1000:ℝ)*K :=
      hp.trans (mul_le_mul_of_nonneg_left
        (broad_power_price hE (by decide : 3+44 ≤ 93) (e v)) (by positivity))
    refine (pure hL hX i hs' (P v)).trans ?_
    apply (mul_le_mul_of_nonneg_left hP (by positivity [zero_lt_one.trans_le hX])).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hPure (norm_nonneg _)
  have h₃ : ‖H (U (F (P v)).1) - U (Y v).1‖ ≤
      (L^(-9:ℝ)*L^3 + L^(-933/1000:ℝ)*J)*K := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (U (P (F (P v))).1) _).trans
    rw [add_mul, mul_assoc (L^(-9:ℝ))]
    apply add_le_add
    · have h := broad_graph_apply (T := F*P) hX
        (movingCoreBound_mono hFP (hPrice 46 le_rfl).2.1) v
      exact (hSpec (F (P v))).trans (mul_le_mul_of_nonneg_left h (by positivity))
    · rw [← map_sub,U.norm_map]
      have h := broad_graph_norm (T := P*F*P-Y) hX (hPrice 0 (by decide)).2.2.1 v
      exact h.trans (mul_le_mul_of_nonneg_left
        (broad_power_price hE (by decide : 0+91 ≤ 93) (e v)) (by positivity))
  refine (broad_projected_norm X H T hXn hH.contract (hH.energy measurableSet_Iic).symm
    (clip hD hHi i hs') (U v.1) (U (P v).1) (U (F (P v)).1) (U u) (U (Y v).1) hMain).trans ?_
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₂) h₃).trans ?_
  rw [← mul_assoc,← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right hFinal (norm_nonneg _)

end QG.Scalar.Dynamics.Radiation
