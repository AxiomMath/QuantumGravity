import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadLabels
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadProjected

/-! The Taylor output itself is a broad column. The right and left
projections may consequently be removed by the same estimates. -/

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
open Scattering.RadialRegistration (base)

variable {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {i : ℕ → ℕ} {L R D B : ℕ → ℝ} {y : ℕ → Amp}
    {δ a : ℝ}

set_option quotPrecheck false in
local notation "EnergyCore" => movingEnergyCore (completedSectors.fock c.hbar).energy

def BroadContacts (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (δ a : ℝ) (L : ℕ → ℝ) (y : ℕ → Amp) (B : ℕ → ℝ) (i : ℕ → ℕ)
    (Y : ℕ → Module.End ℂ EnergyCore) : Prop :=
  ∀ᶠ n in atTop, L n^(98/100:ℝ) ≤ idealColourCutRadius w (i n) ∧
    idealColourCutRadius w (i n) ≤ L n^(102/100:ℝ) ∧
    ∃ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))),
      BroadTaylorRow C w (i n) δ a (B n) hl hf (Y n)

private theorem broad_column_price {l d g : ℝ} (hl : 1 ≤ l)
    (h : g ≤ l^(1:ℝ)*d) : l^3*g ≤ l^4*d := by
  rw [Real.rpow_one] at h
  have h₀ := zero_le_one.trans hl
  calc
    _ ≤ l^3*(l*d) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

private theorem broad_column_graph (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (hδ : 0 < δ) (ha : 0 < a) (m : ℕ) (M : ℕ → ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ (hl : 1 ≤ l) {R : ℝ}, 1 ≤ R → R ≤ l^(41/100:ℝ) →
      ∀ j, l^(98/100:ℝ) ≤ idealColourCutRadius w j →
        idealColourCutRadius w j ≤ l^(102/100:ℝ) →
      ∀ (B : ℝ) {y : Amp}, SmoothEnergy y → (∀ k, xNorm k y ≤ M k) →
      ∀ hf : Amplitude (toAmp c y), normAmp (toAmp c y) ≤ l^(1/20000:ℝ) →
      ∀ {Y}, BroadTaylorRow C w j δ a B hl hf Y →
      ∀ (v : EnergyCore) (d : ℝ),
        let X := max R (l / idealColourCutRadius w j)
        let E := (completedSectors.fock c.hbar).energy
        (∀ hX : 1 ≤ X, ‖movingCorePower E (m+91) (broadCoreScale c hX v)‖ ≤ l^(1:ℝ)*d) →
        ∃ hX : 1 ≤ X, X ≤ l^(41/100:ℝ) ∧
          ‖movingCorePower E m (broadCoreScale c hX (Y v))‖ ≤ l^4*d := by
  filter_upwards [broad_final_rate,broad_sandwich_rate,broad_taylor_graph C w hδ ha m M]
    with l rate scales taylor
  intro hl R hR hR' j hs hs' B y hy hM hf hSize Y hRow v d X E price
  obtain ⟨hX,_,_,_,_,_,hGraph⟩ := taylor hl hR hR' j hs hs' B hy
    (fun k _ => hM k) hf hSize hRow
  refine ⟨hX,(scales.2 hR hR' hs).2.1,?_⟩
  have hAct := broad_graph_apply (T := Y) hX
    (movingCoreBound_mono (rate hR hR').2.1 (hGraph m le_rfl).2.2.2) v
  exact hAct.trans (broad_column_price hl (price hX))

private theorem broad_inputs_of_prices {X : ℕ → ℝ} {u : ℕ → EnergyCore}
    (hPrice : ∀ m : ℕ, ∀ᶠ n in atTop,
      ∃ hX : 1 ≤ X n, X n ≤ L n^(41/100:ℝ) ∧
        ‖movingCorePower (completedSectors.fock c.hbar).energy m
          (broadCoreScale c hX (u n))‖ ≤ D n) :
    BroadInputs (base c) L X D (fun n => (u n).1) := by
  constructor
  · filter_upwards [hPrice 0] with n hn
    obtain ⟨hX,hRange,hN⟩ := hn
    let E := (completedSectors.fock c.hbar).energy
    let z := broadCoreScale c hX (u n)
    have h₀ : z.1 = movingCorePower E 0 z :=
      (powerZero _ _ _).mp (by simpa only [Nat.cast_zero] using movingCorePower_graph E 0 z)
    rw [← h₀,broadCoreScale_apply,LinearIsometryEquiv.norm_map] at hN
    exact ⟨hX,hRange,hN⟩
  · intro m
    filter_upwards [hPrice m] with n hn
    obtain ⟨hX,_,hN⟩ := hn
    have hCost := hN.trans (le_mul_of_one_le_left ((norm_nonneg _).trans hN)
      (by norm_num : (1:ℝ) ≤ 2))
    exact broad_core_unscale c m hX (u n) hCost

theorem BroadInputs.taylor {Y : ℕ → Module.End ℂ EnergyCore} {v : ℕ → EnergyCore}
    (hL : Tendsto L atTop atTop) (hδ : 0 < δ) (ha : 0 < a)
    (hy : BroadLabels c L y) (hY : @BroadContacts c N C w δ a L y B i Y)
    (h : BroadInputs (base c) L R D (fun n => (v n).1)) :
    BroadInputs (base c) L (fun n => max (R n) (L n / idealColourCutRadius w (i n)))
      (fun n => (L n)^4*D n) (fun n => (Y n (v n)).1) := by
  obtain ⟨M,_,hM⟩ := hy.bounded
  unfold BroadContacts at hY
  refine broad_inputs_of_prices (c := c) (L := L)
    (X := fun n => max (R n) (L n / idealColourCutRadius w (i n)))
    (D := fun n => L n^4 * D n) (u := fun n => Y n (v n)) ?_
  intro m
  have scaled := BroadInputs.scaled (c := c) (L := L) (R := R) (D := D) (v := v) hL h (m+91) (η := 1) one_pos
  filter_upwards [h.1,hY,hy.smooth,hy.size,hM,hL.eventually (broad_column_graph C w hδ ha m M),
    scaled] with n hR hC hSmooth hSize hBound taylor price
  obtain ⟨hs,hs',hl,hf,hRow⟩ := hC
  have hFinal := taylor hl (R := R n) hR.1 hR.2.1 (i n) hs hs' (B n) (y := y n) hSmooth.1
    hBound hf hSize (Y := Y n) hRow (v n) (D n)
  exact hFinal fun hX => price hX (le_max_left ..)

end QG.Scalar.Dynamics.Radiation
