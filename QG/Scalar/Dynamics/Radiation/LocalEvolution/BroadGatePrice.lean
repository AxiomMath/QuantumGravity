import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadFixedGate
import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadSlabInstalled
import QG.Scalar.Dynamics.Radiation.LocalEvolution.LargeBroadGateRate
import QG.Scalar.Dynamics.Radiation.LocalEvolution.LargeBroadGatePath

/-! A common interval and a uniform price on the exact orbit. -/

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

local notation "Auto" => Unitary completedHilbert completedHilbert
set_option quotPrecheck false in
local notation "τ" => (-1/c.hbar:ℝ)

variable {Y : NewtonRows Z visible Ec δ a} {s : Schedule} {near : ℕ → Op completedHilbert}
  {t b : Bool} {l d p R D : ℝ} {I : Finset (Set ℝ)} {H : Spectrum completedHilbert}
  {V : Auto}

/-- Both path comparisons use the same interval and gate across all
their dates. The finite-count approximation is chosen separately at
each date on the stated graph ball. -/
def BroadGatePrice (Y : NewtonRows Z visible Ec δ a) (s : Schedule)
    (near : ℕ → Op completedHilbert) (t b : Bool) (l d p : ℝ) (I : Finset (Set ℝ))
    (H : Spectrum completedHilbert) (V : Auto) : Prop :=
  ∃ (A : Spectrum completedHilbert) (U : ℝ → Auto) (G : Op completedHilbert), Stone A U ∧
    BroadGateBound Y s near t b l d I A H G ∧
    ∀ {R D : ℝ} {x : completedHilbert.E}, 1 ≤ R →
      let ρ := l^(-(p+45))*D
      BroadPrepared Y s near t b l d R D ρ I x →
      ‖V x - U τ x‖ + (4*ρ + |τ| * broadGateCost l R D ρ) ≤
        (l^(-p)+(if R = 1 then 0 else l^(-95/100:ℝ)*R^(3/2:ℝ)))*D

theorem broad_gate_price (c : Constants) (C : WickVertexCubeFamily N) :
    ∀ᶠ j₀ in atTop, ∀ {W : Windows} {η : ℝ} (Z : Choice c C 25 η j₀ W)
      {visible : ℕ} {Ec δ a : ℝ} (Y : NewtonRows Z visible Ec δ a),
      0 < δ → 0 < a → TrialOnsets W →
    ∀ (s : Schedule) {first : ℕ} {near : ℕ → Op completedHilbert}, Position c first near →
    (∀ j, NewtonPositionTransfer c j (near j) 1) →
    let stage := fun i => W.stage (r i)
    (∀ t b, ∀ᶠ d : ℝ in atTop,
      NewtonColourRawForm c s visible first stage (Y.K b) (Y.A t b) near d) →
    ∀ {M : ℝ}, 0 < M → ∀ p > (0:ℝ), ∀ᶠ l : ℝ in atTop, ∀ {d : ℝ},
      l^(99/100:ℝ) ≤ d → d ≤ l →
      ∀ (t b : Bool) (k : ℕ), c.mass*r k ≤ 16*l →
        (t = true → d/8 ≤ c.mass*r k ∧ c.mass*r k ≤ 8*d) →
      ∀ {I}, BroadWindowTest c W Ec l d t I →
      ∀ {T : Bool → ℕ → Op completedHilbert} {B : ℝ} {X V : Auto},
        FromRows c s visible first stage Y.K (Y.A t) near T B M X →
        Installed c s visible first stage (Y.K b) near (T b) (2*B) M V →
        ∀ (H : Spectrum completedHilbert),
          (∀ n v, finiteCount (base c) n v → Graph H.operator v (Y.A t b n k v)) →
          BroadGatePrice Y s near t b l d p I H V := by
  filter_upwards [broad_fixed_gate c C,broad_slab_installed c C] with j₀ gate slab
  intro W η Z visible Ec δ a Y hδ ha hW s first near pos width stage forms M hM p hp
  obtain ⟨m,hRate⟩ := broad_gate_rate c p hp
  have raw := eventually_all.mpr fun t => eventually_all.mpr (forms t)
  have high := (slab Z Y hδ ha hW s pos width m).and (raw.and (eventually_ge_atTop (4*M)))
  filter_upwards [hRate,gate Z Y hδ ha hW s pos width,
    broad_meeting_late c (eventually_ge_atTop 0) high, eventually_gt_atTop (0:ℝ)]
    with l rate fixed late hl
  intro d hd hd' t b k hk hk' I test T B X V installed colour H hH
  have hd₀ := (Real.rpow_pos_of_pos hl (99/100:ℝ)).trans_le hd
  have hd₁ : l^(99/100:ℝ)/4 ≤ d := by linarith only [hd,hd₀]
  obtain ⟨compare,form,hSize⟩ := (late hd₁).1
  obtain ⟨A,F,hA,hBand,_,hSlab⟩ := compare t b installed hM hSize (form t b) colour
  obtain ⟨G,hG⟩ := fixed hd₁ (by linarith only [hd',hl]) t b k hk hk' test installed hA hBand F H hH
  refine ⟨F.generator,F.flow,G,F.stone,hG,?_⟩
  rintro R D x hR ρ ⟨n,z,_,hClose,hNorm,hIn,_⟩
  have hD := (norm_nonneg z).trans hNorm
  have hTest := (hSlab z (broad_band_widen hd₀ (by norm_num) hIn.energy)).1
  have hPrice := hTest.trans
    (mul_le_mul_of_nonneg_left hNorm (by positivity : 0 ≤ 4*(d^m)⁻¹))
  refine le_trans (add_le_add ?_ le_rfl) (rate hd hR hD)
  have hNear : ‖V x - V z‖ ≤ ρ := by
    rw [← map_sub,LinearIsometryEquiv.norm_map,norm_sub_rev]
    exact hClose
  have hOther : ‖F.flow (-1/c.hbar) z - F.flow (-1/c.hbar) x‖ ≤ ρ := by
    rwa [← map_sub,LinearIsometryEquiv.norm_map]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (V z) _).trans ?_
  have hMid := norm_sub_le_norm_sub_add_norm_sub (V z) (F.flow (-1/c.hbar) z) (F.flow (-1/c.hbar) x)
  exact (add_le_add hNear (hMid.trans (add_le_add hPrice hOther))).trans_eq (by ring)

open private response_stone_group from QG.Scalar.Fields.Probes.Moments.ResponseClockComparison
open private group_zero from QG.Boson.Propagation

/-- Duhamel on the true reference orbit. Only the approximating column
at a date is required to have finite occupation. -/
theorem BroadGatePrice.exact_path (h : BroadGatePrice Y s near t b l d p I H V)
    {U : ℝ → Auto} (stone : Stone H U) {x : completedHilbert.E}
    (hR : 1 ≤ R)
    (prep : ∀ r ∈ Icc (0:ℝ) 1, BroadPrepared Y s near t b l d R D (l^(-(p+45))*D) I
      (U (τ*r) x)) :
    ‖V x - U τ x‖ ≤ (l^(-p)+(if R = 1 then 0 else l^(-95/100:ℝ)*R^(3/2:ℝ)))*D := by
  obtain ⟨A,F,G,hF,bound,price⟩ := h
  let ρ := l^(-(p+45))*D
  have start := prep 0 (by norm_num)
  rw [mul_zero,group_zero (response_stone_group stone)] at start
  have finish := prep 1 (by norm_num)
  rw [mul_one] at finish
  have hGate := broad_gate_exact A H hF stone G x τ
    (C := l^41) (M := broadGateCost l R D ρ) (ε := 2*ρ)
    (fun r hr => (bound.2 hR (prep r hr)).2) (bound.2 hR start).1 (bound.2 hR finish).1
  refine (norm_sub_le_norm_sub_add_norm_sub _ (F τ x) _).trans ?_
  rw [norm_sub_rev (F τ x)]
  refine (add_le_add le_rfl ?_).trans (price hR start)
  simpa only [show 2*(2*ρ) = 4*ρ by ring] using hGate

end QG.Scalar.Dynamics.Radiation
