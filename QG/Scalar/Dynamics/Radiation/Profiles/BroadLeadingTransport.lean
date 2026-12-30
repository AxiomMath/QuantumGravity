import QG.Scalar.Dynamics.Radiation.Profiles.BroadLeading

/-! An o(log L) free-energy form gives arbitrary subpower loss,
simultaneously on the whole signed time segment. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N j₀ : ℕ} {η : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}
    {F : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "Ec" => (completedSectors.fock c.hbar).energy
set_option quotPrecheck false in
local notation "CoreJ" => movingEnergyCore Jc
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ CoreJ
set_option quotPrecheck false in
local notation "CoreE" => movingEnergyCore Ec
set_option quotPrecheck false in
local notation "EndE" => Module.End ℂ CoreE

local notation "Auto" => Unitary completedHilbert completedHilbert

variable {δ a t : ℝ} {b : Bool}

open private movingCut_width from QG.Scalar.Fields.Transfers.MovingEvolutionDerivative
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open ScalarModel.BH

private theorem broad_leading_rate (a K : ℝ) (hK : 0 ≤ K) {t ξ : ℝ} (hξ : 0 < ξ) :
    ∃ ε > (0 : ℝ), ∀ᶠ l in atTop, ∀ s ∈ uIcc 0 t,
      Real.exp (|a| * (K + ε * Real.log l) * |s|) + 2 ≤ l^ξ := by
  let D := |a| * |t|
  have hD : 0 ≤ D := by unfold D; positivity
  let ε := (ξ/2)/(1+D)
  have hε : 0 < ε := by unfold ε; positivity
  have hDε : D*ε ≤ ξ/2 := by
    calc
      D*ε ≤ (1+D)*ε := by gcongr; linarith
      _ = ξ/2 := mul_div_cancel₀ _ (by positivity : 1+D ≠ 0)
  refine ⟨ε,hε,?_⟩
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_rpow_atTop (half_pos hξ)).eventually_ge_atTop (Real.exp (D*K)+2)] with l hl h
  intro s hs
  have hs' : |s| ≤ |t| := by simpa only [sub_zero] using movingCut_width hs
  have hlog := Real.log_nonneg hl
  have hl' := zero_lt_one.trans_le hl
  have h₁ : 1 ≤ l^(ξ/2) := Real.one_le_rpow hl (half_pos hξ).le
  have hExp : Real.exp (|a| * (K+ε*Real.log l) * |s|) ≤ Real.exp (D*K)*l^(ξ/2) := by
    rw [Real.rpow_def_of_pos hl',← Real.exp_add,Real.exp_le_exp]
    calc
      _ ≤ |a| * (K+ε*Real.log l) * |t| := by gcongr
      _ = D*K + Real.log l * (D*ε) := by unfold D; ring
      _ ≤ _ := by gcongr
  calc
    _ ≤ Real.exp (D*K)*l^(ξ/2) + 2*l^(ξ/2) := add_le_add hExp (by linarith)
    _ = (Real.exp (D*K)+2)*l^(ξ/2) := (add_mul _ _ _).symm
    _ ≤ l^(ξ/2)*l^(ξ/2) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by rw [← Real.rpow_add hl',add_halves]

variable {L : ℕ → ℝ} {j : ℕ → ℕ} {y g : ℕ → ℝ → Amp} {α : ℕ → ℝ → ℝ}

/-- Construct the same leading motion before testing the graph order,
incident radius, and dates. The cost of the local rotation is uniform. -/
theorem broad_leading_transport (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F)
    (hL : Tendsto L atTop atTop) (A : ℕ → ℝ → EndJ)
    (hA : ∀ᶠ n in atTop, BroadHamiltonian Jc (uIcc 0 t) (A n) ∧
      ∀ s ∈ uIcc 0 t, BroadQuadraticLift cube Z.window δ a (j n) b (L n) (y n s) (g n s)
        (α n s) (A n s))
    (hForm : ∀ p : ℕ, 1 ≤ p → ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ uIcc 0 t,
      BroadImaginary Jc Ec p (A n s) (ε * Real.log (L n))) :
    ∃ V : ℕ → ℝ → Auto, BroadColourTransport c L t V ∧
      ∀ᶠ n in atTop, BroadLeadingColour cube Z.window δ a (j n) b (L n) t (F b)
        (y n) (g n) (α n) (V n) := by
  obtain ⟨K,hK,hSol⟩ := broad_leading_colour hF b
  let P (n : ℕ) := 0 < L n ∧ BroadHamiltonian Jc (uIcc 0 t) (A n) ∧
      ∀ s ∈ uIcc 0 t, BroadQuadraticLift cube Z.window δ a (j n) b (L n) (y n s) (g n s)
        (α n s) (A n s)
  have hP : ∀ᶠ n in atTop, P n := (hL.eventually_gt_atTop 0).and hA
  choose! V hV hGraph using fun n (h : P n) =>
    hSol (y := y n) (g := g n) (α := α n) h.1 h.2.1 h.2.2
  refine ⟨V,?_,hP.mono hV⟩
  intro φ hφ s hs m hm ξ hξ
  obtain ⟨ε,hε,hRate⟩ := broad_leading_rate (-1/c.hbar) (K m) (hK m) (t := t) hξ
  refine ⟨m,le_rfl,?_⟩
  filter_upwards [hφ.eventually hP,hφ.eventually (hForm m hm ε hε),
    (hL.comp hφ).eventually hRate] with n hn hM hRate
  intro R _ _ v D _ hv
  obtain ⟨z,hz,hz'⟩ := hv
  obtain ⟨u,hu,hu'⟩ := hGraph _ hn m _ hM (s n) (hs n) v z hz
  refine ⟨u,hu,hu'.trans ?_⟩
  rw [mul_assoc ((L ∘ φ) n ^ ξ)]
  exact mul_le_mul (hRate _ (hs n)) hz' (norm_nonneg _)
    (Real.rpow_nonneg hn.1.le _)

/-- The raw colour transfer follows from the centre path and the
quadratic coefficients, including the common phase on the whole ball. -/
theorem broad_colour_of_quadratic {visible : ℕ} {E₀ : ℝ}
    (Y : NewtonRows Z visible E₀ δ a) (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F)
    (hL : Tendsto L atTop atTop) {d : ℕ → ℝ} (hd : Tendsto d atTop atTop) {B : ℝ}
    (hB : 0 < B) (hu : ∀ᶠ n in atTop, d n ≤ B * L n)
    (hm : ∀ᶠ n in atTop, d n/8 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 8*d n)
    (hδ : 0 < δ) (ha : 0 < a) (hy : BroadColourLabels c W₀ L t y)
    (hc : ∀ᶠ n in atTop, BroadColourCentre cube Z.window δ a (j n) b (L n) t
      (y n) (g n) (α n))
    (A : ℕ → ℝ → EndJ)
    (hA : ∀ᶠ n in atTop, BroadHamiltonian Jc (uIcc 0 t) (A n) ∧
      ∀ s ∈ uIcc 0 t, BroadQuadraticLift cube Z.window δ a (j n) b (L n) (y n s) (g n s)
        (α n s) (A n s))
    (hForm : ∀ p : ℕ, 1 ≤ p → ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ uIcc 0 t,
      BroadImaginary Jc Ec p (A n s) (ε * Real.log (L n)))
    (G : ∀ n, BroadRawGroup Y true b (j n)) :
    BroadTransfer (base c) completedSectors L (fun n => broadLabel c (L n) (y n) 0)
      (fun n => broadLabel c (L n) (y n) t)
      (fun n => (G n).flow ((-1/c.hbar)*t)) := by
  obtain ⟨_,hV,hSol⟩ := broad_leading_transport hF hL A hA hForm
  exact broad_colour_transfer Y hF hL hd hB hu hm hδ ha hy hV (hc.and hSol) G

end QG.Scalar.Dynamics.Radiation
