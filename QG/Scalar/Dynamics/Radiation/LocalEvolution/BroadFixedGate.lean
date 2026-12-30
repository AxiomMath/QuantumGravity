import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadInsideRow
import QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadExteriorBracket
import QG.Scalar.Dynamics.Radiation.LocalEvolution.ClosingListBroadCrude
import QG.Scalar.Dynamics.Radiation.LocalEvolution.LargeBroadGateApprox

/-! One bounded gate on the full graph of each reference colour. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Witness Boson Fields Scattering Recognition QG.Spectral
open QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows Bump)
open QG.Scalar.Integration.RegisteredSplitting

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Scalar.Integration.RegisteredSubtraction (middle middle_energy)
open Canonical.RadialDelay (legEnergy)

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W}

/-- One finite approximation, with the same price on the input and
on both position tests. -/
def BroadPrepared (Y : NewtonRows Z visible Ec δ a) (s : Schedule)
    (near : ℕ → Op completedHilbert) (t b : Bool) (l d R D ρ : ℝ)
    (I : Finset (Set ℝ)) (x : completedHilbert.E) : Prop :=
  ∃ (n : ℕ) (z : completedHilbert.E),
    finiteCount (base c) n z ∧ ‖z-x‖ ≤ ρ ∧ ‖z‖ ≤ D ∧ BroadInside c W l d I z ∧
    BroadHighCap (base c) (l^(1/100:ℝ)/l) (l^(1/100:ℝ)*R/l) z ∧
    BroadPlaced Y s near t b l d ρ n z

def broadGateCost (l R D ρ : ℝ) := 7*(2*ρ+2*broadPrune l R*D) + l^41*ρ

/-- A single bounded map for the entire interval. On approximable
columns the crude graph constant multiplies just the residual. -/
def BroadGateBound (Y : NewtonRows Z visible Ec δ a) (s : Schedule)
    (near : ℕ → Op completedHilbert) (t b : Bool) (l d : ℝ) (I : Finset (Set ℝ))
    (A B : Spectrum completedHilbert) (G : Op completedHilbert) : Prop :=
  ‖G‖ ≤ 1 ∧ ∀ {x : completedHilbert.E} {R D ρ : ℝ}, 1 ≤ R →
    BroadPrepared Y s near t b l d R D ρ I x →
    ‖G x-x‖ ≤ 2*ρ ∧ ∀ v w, Graph B.operator v w →
      ∃ a, Graph A.operator (G v) a ∧ ‖G w-a‖ ≤ broadGateCost l R D ρ + l^41*‖v-x‖

theorem broad_fixed_gate (c : Constants) (C : WickVertexCubeFamily N) :
    ∀ᶠ j₀ in atTop, ∀ {W : Windows} {η : ℝ} (Z : Choice c C 25 η j₀ W)
      {visible : ℕ} {Ec δ a : ℝ} (Y : NewtonRows Z visible Ec δ a),
      0 < δ → 0 < a → TrialOnsets W →
    ∀ (s : Schedule) {first : ℕ} {near : ℕ → Op completedHilbert}, Position c first near →
    (∀ j, NewtonPositionTransfer c j (near j) 1) →
    let stage := fun i => W.stage (r i)
    ∀ᶠ l : ℝ in atTop, ∀ {d : ℝ}, l^(99/100:ℝ)/4 ≤ d → d ≤ 2*l →
      ∀ (t b : Bool) (k : ℕ), c.mass*r k ≤ 16*l →
        (t = true → d/8 ≤ c.mass*r k ∧ c.mass*r k ≤ 8*d) →
      ∀ {I}, BroadWindowTest c W Ec l d t I →
      ∀ {T : Bool → ℕ → Op completedHilbert} {B M : ℝ}
        {V : Unitary completedHilbert completedHilbert},
        FromRows c s visible first stage Y.K (Y.A t) near T B M V →
        ∀ {A : Set ℝ}, MeasurableSet A → newtonColourBand d 4 ⊆ A →
        ∀ (D : Interval c s visible first stage (Y.K b) near (T b) (2*B) A)
          (H : Spectrum completedHilbert),
          (∀ n v, finiteCount (base c) n v → Graph H.operator v (Y.A t b n k v)) →
          ∃ G, BroadGateBound Y s near t b l d I D.generator H G := by
  filter_upwards [broad_exterior_bracket c C,broad_inside_row c C,broad_installed_restore c C,
    broad_installed_crude c C] with j₀ bracket row rest crude
  intro W η Z visible Ec δ a Y hδ ha hW s first near pos transfer stage
  filter_upwards [bracket Z Y,row Z Y hδ ha,rest Z Y hδ ha hW s pos transfer,
    crude Z Y hδ ha hW s pos transfer,broad_grid_scale c 0,eventually_ge_atTop (2:ℝ)]
    with l price fixed sharp big grid hl
  intro d hd hd' t b k hk hkt I test T B M V install A hA hSub D H hH
  have hl₀ : 0 < l := (by norm_num : (0:ℝ) < 2).trans_le hl
  have hl₁ : 1 ≤ l := (by norm_num : (1:ℝ) ≤ 2).trans hl
  have hd₀ := (show 0 < l^(99/100:ℝ)/4 by positivity).trans_le hd
  let e := d+d/4000
  let q := (W.stage (l^5):ℝ)^(-(23/32):ℝ)
  have he : |e-d| ≤ d/4000 := by dsimp only [e]; rw [add_sub_cancel_left,abs_of_pos (by positivity)]
  have slack := (grid (e := e) hd hd' (by linarith only [hd₀,he])).2.1
  obtain ⟨P,mask,comm⟩ := price (q := q) (u := 21*broadGridLevel c l d/20) hd hd' I test.1
  let J := broadGate c d 1 2
  let G := P*J
  obtain ⟨hP,hPC,hPE,_,hPS⟩ := broad_wave_ops c mask
  obtain ⟨hJ,_,_,hJC,hJE,_⟩ := broad_gate c hd₀ (by norm_num : (0:ℝ) ≤ 1)
    (by norm_num : (1:ℝ) < 2) (by norm_num)
  have hG : ‖G‖ ≤ 1 := (norm_mul_le P J).trans
    ((mul_le_mul hP hJ (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have band (v : completedHilbert.E) :
      BroadSoftBand c W l d (G v) ∧ (t = true → BroadGrid c W Ec l d (G v)) := by
    have hBand : (base c).F.energy.P (newtonColourBand d 2) (P (J v)) = P (J v) :=
      (DFunLike.congr_fun ((hPE _ measurableSet_Icc).symm.eq) (J v)).trans
        (congrArg P (DFunLike.congr_fun hJE v))
    obtain ⟨hs,hg⟩ := broad_exterior_band c W Ec hl₀ hd₀ he I test.1 hBand (hPS (J v))
    exact ⟨hs,fun ht => hg slack (test.2.2 ht)⟩
  have hCrude (n : ℕ) (v : completedHilbert.E) (hv : finiteCount (base c) n v) :
      ∃ z, Graph D.generator.operator (G v) z ∧ ‖G (Y.A t b n k v)-z‖ ≤ l^41*‖v‖ := by
    have hg : finiteCount (base c) n (G v) := hPC n _ (hJC n _ hv)
    obtain ⟨graph,bound⟩ := big hd hd' t b k hk hkt hg (band v).1 (band v).2 install hA hSub D
    have hgv : ‖G v‖ ≤ ‖v‖ := (G.le_of_opNorm_le hG _).trans_eq (one_mul _)
    have hscale : l^12+l^40 ≤ l^41 := calc
      _ ≤ l^40+l^40 := add_le_add (pow_le_pow_right₀ hl₁ (by decide : 12 ≤ 40)) le_rfl
      _ = 2*l^40 := (two_mul _).symm
      _ ≤ l*l^40 := mul_le_mul_of_nonneg_right hl (by positivity)
      _ = _ := (pow_succ' _ _).symm
    refine ⟨_,graph,(norm_sub_le_norm_sub_add_norm_sub _ (Y.A t b n k (G v)) _).trans ?_⟩
    rw [norm_sub_rev (Y.A t b n k (G v))]
    refine (add_le_add (comm t b n k v hv)
      (bound.trans (mul_le_mul_of_nonneg_left hgv (by positivity)))).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hscale (norm_nonneg _)
  have step : ∀ n v, finiteCount (base c) n v →
      finiteCount (base c) (n+1) (Y.A t b n k v) ∧ ‖Y.A t b n k v‖ ≤ 1*((n:ℝ)+1)*‖v‖ := by
    classical
    cases t
    · exact (Y.unmasked b k).step
    · exact (Y.masked b k).step
  refine ⟨G,hG,?_⟩
  rintro x R E ρ hR ⟨n,z,hz,hClose,hNorm,hIn,hHigh,hPlaced⟩
  obtain ⟨hFix,hFixRow⟩ := fixed hd hd' t b k (fun h => (hkt h).1) test mask n z hz hIn
  have hb : BroadSoftBand c W l d z ∧ (t = true → BroadGrid c W Ec l d z) := by
    simpa only [G,mul_apply_eq_comp,J,hFix] using band z
  obtain ⟨graph,bound⟩ := sharp hd hd' hR t b k hk hkt ((norm_nonneg _).trans hClose)
    hz hb.1 hb.2 hHigh hPlaced install hA hSub D
  refine broad_gate_approx c D.generator H (fun n => Y.A t b n k) zero_le_one
    (fun n v hv => ⟨hH n v hv,step n v hv⟩) G hG (K := l^41) (by positivity)
    hCrude hz hClose hFix (M := 7*(2*ρ+2*broadPrune l R*E)) ⟨_,graph,?_⟩
  rw [show G (Y.A t b n k z) = Y.A t b n k z from hFixRow,norm_sub_rev]
  exact bound.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hNorm (mul_nonneg (by norm_num)
      (broad_prune_nonneg hl₀.le hR)))) (by norm_num))

end QG.Scalar.Dynamics.Radiation
