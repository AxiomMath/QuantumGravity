import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadGlobalCut
import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadLocalLimits
import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadFixedGate
import QG.Scalar.Dynamics.Radiation.LocalEvolution.ClosingListBroadLocalFinite
import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadDetection

/-! Positioned finite-count columns on both physical paths. -/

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

open QG.Scalar.Integration.RegisteredNearby (nearTest)

variable {Y : NewtonRows Z visible Ec δ a} {s : Schedule} {near : ℕ → Op completedHilbert}
    {t b : Bool} {l d R D ρ : ℝ} {I : Finset (Set ℝ)} {u v : completedHilbert.E}

theorem BroadPrepared.approx (h : BroadPrepared Y s near t b l d R D ρ I u)
    {ε : ℝ} (hv : ‖u-v‖ + ρ ≤ ε) :
    BroadPrepared Y s near t b l d R D ε I v := by
  obtain ⟨m,z,hz,hClose,hNorm,hIn,hCap,hPlace⟩ := h
  have hρε := (le_add_of_nonneg_left (norm_nonneg _)).trans hv
  refine ⟨m,z,hz,(norm_sub_le_norm_sub_add_norm_sub _ u _).trans ?_,hNorm,hIn,hCap,?_⟩
  · rw [add_comm]
    exact (add_le_add le_rfl hClose).trans hv
  intro j hlo hhi hM hO hGrid e
  obtain ⟨h₁,h₂⟩ := hPlace j hlo hhi hM hO hGrid e
  exact ⟨h₁.trans hρε,h₂.trans hρε⟩

/-- The approximation at any selected date is simultaneous in both
colours. Local paths start from the same entrance. The global test
allows a moving energy centre inside the drift margin. -/
def BroadPreparation (Y : NewtonRows Z visible Ec δ a) (F : Bool → NewtonLocalGroup c)
    (s : Schedule) (near : ℕ → Op completedHilbert) (P : (ℕ → ℝ) → (ℕ → Amp) → Prop) : Prop :=
  ∀ p > (0:ℝ), ∀ {L b : ℕ → ℝ} {x : ℕ → Amp},
    Tendsto L atTop atTop → Tendsto b atTop (𝓝 0) → BroadEntry c L b x →
    BroadFrequencyLarge W L x → P L x →
    ∀ {R D : ℕ → ℝ} {v : ℕ → completedHilbert.E}, BroadInputs (base c) L R D v →
    ∀ᶠ n in atTop,
      let l := L n
      let u : completedHilbert.E :=
        pulseLabFrame (base c) completedSectors l (broadFrameLabel c L x n) (v n)
      let e := l*xNorm 0 (toEnergy c (x n))^2
      let ρ := l^(-p)*D n
      (l^(99/100:ℝ) ≤ e → e ≤ l → ∀ (i : Bool) (τ : ℝ), |τ| ≤ c.hbar⁻¹ →
        BroadPrepared Y s near false i l e (R n) (D n) ρ ∅
          (broadPositionPath F false i τ u)) ∧
      ∀ d : ℝ, l^(99/100:ℝ) ≤ d → d ≤ l → |e-d| ≤ d/4000 →
        BroadWindowTest c W Ec l d true (broadGridWindows l) ∧
        ∀ i : Bool, BroadPrepared Y s near true i l d (R n) (D n) ρ (broadGridWindows l) u

theorem broad_preparation (c : Constants) (C : WickVertexCubeFamily N) :
    ∀ᶠ j₀ in atTop, ∀ {W : Windows} {η : ℝ} (Z : Choice c C 25 η j₀ W)
      {visible : ℕ} {Ec δ a : ℝ} (Y : NewtonRows Z visible Ec δ a),
      0 < δ → 0 < a → TrialOnsets W →
      ∀ {F : Bool → NewtonLocalGroup c}, NewtonLocalRotation Z F →
      ∀ (g : Bump) (s : Schedule) (P : (ℕ → ℝ) → (ℕ → Amp) → Prop), BroadDetection c W P →
      ∃ floor : ℕ → ℝ, ∀ space : ℕ → ℝ, floor ≤ space →
        let near := nearTest c g space
        (∀ j, NewtonPositionTransfer c j (near j) 1) ∧ BroadPreparation Y F s near P := by
  filter_upwards [broad_detector_space c C] with j₀ spatial
  intro W η Z visible Ec δ a Y hδ ha hW F rot g s P det
  obtain ⟨G,hG,menu⟩ := det
  obtain ⟨floor,hFloor⟩ := spatial Z Y hδ ha hW rot g s G hG
  obtain ⟨floor',hFloor'⟩ := broad_near_floor c g
  refine ⟨fun j => max (floor j) (floor' j),?_⟩
  intro space hs near
  refine ⟨hFloor' space (fun j => (le_max_right _ _).trans (hs j)),?_⟩
  intro p hp L b x hL hb hx hLarge hMenu R D v hv
  obtain ⟨q,hq,test⟩ := hFloor space (fun j => (le_max_left _ _).trans (hs j)) p hp
  let a' := max p q
  have ha' : 0 < a' := hp.trans_le (le_max_left _ _)
  filter_upwards [test hL hb hx hLarge hv,hL.eventually_ge_atTop 2,hv.1,
    menu hL hb hx hLarge hMenu hv q hq,
    hv.local_cut hL hb hx hLarge (add_pos ha' (by norm_num : (0:ℝ) < 2)),
    hL.eventually ((broad_local_limits rot).finite_pair Y rot a'),
    hv.global_cut hL hb hx hW hLarge Ec (add_pos ha' one_pos)]
    with n place hl hR menu localCut pair globalCut
  intro l u e ρ
  have hl₁ : 1 ≤ l := (by norm_num : (1:ℝ) ≤ 2).trans hl
  have hl₀ := zero_lt_one.trans_le hl₁
  have hD := (norm_nonneg _).trans hR.2.2
  have hOrder {b' : ℝ} (h : b' ≤ a') : l^(-a')*D n ≤ l^(-b')*D n :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hl₁ (neg_le_neg h)) hD
  have hMem {d : ℝ} (hd : l^(99/100:ℝ) ≤ d) (hd' : d ≤ l) (j : ℕ)
      (hlo : d/8 ≤ c.mass*r j) (hhi : c.mass*r j ≤ 8*d) :
      ∃ Q ∈ G j, ‖u-Q u‖ ≤ l^(-q)*D n :=
    menu j (by linarith only [hd,hlo]) (by linarith only [hd',hhi])
  constructor
  · intro he he' i τ hτ
    obtain ⟨z,hz,hNorm,hCut⟩ := localCut he
    obtain ⟨m,w,hm,hc,hw,hCap,hWave⟩ := pair he hR.1 hR.2.1 hz hNorm hCut i hτ
    refine ⟨m,w,hm,hc.trans (hOrder (le_max_left _ _)),hw,?_,hCap,
      place e he he' (hMem he he') false i τ hτ hm (hc.trans (hOrder (le_max_right _ _)))⟩
    intro k
    filter_upwards [hWave k] with y hy hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hy hn
    exact ⟨h₁,h₂,h₃,h₄,by simp⟩
  intro d hd hd' he
  obtain ⟨z,hz,hNorm,cap,supp⟩ := globalCut
  obtain ⟨hTest,hIn⟩ := supp d hd hd' he
  obtain ⟨m,hc,hw⟩ := (broad_cut_converges c hNorm (Real.rpow_pos_of_pos hl₀ (-(a'+1)))).exists
  let w := newtonHitQ m z
  have hClose : ‖w-u‖ ≤ l^(-a')*D n := calc
    _ ≤ ‖w-z‖ + ‖z-u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ l^(-(a'+1))*D n + l^(-(a'+1))*D n := add_le_add hc ((norm_sub_rev z u).trans_le hz)
    _ = 2*(l^(-(a'+1))*D n) := (two_mul _).symm
    _ ≤ l*(l^(-(a'+1))*D n) := mul_le_mul_of_nonneg_right hl (by positivity)
    _ = _ := by rw [← mul_assoc,mul_comm l,← Real.rpow_add_one hl₀.ne',
      show -(a'+1)+1 = -a' by ring]
  have hsupp := broad_count_support m z
  have hCount := newtonHitQ_count c m z
  exact ⟨hTest,fun i => ⟨m,w,hCount,hClose.trans (hOrder (le_max_left _ _)),hw,
    hIn.restrict hsupp,broad_support_cap c hsupp cap,
    place d hd hd' (hMem hd hd') true i 0 (by rw [abs_zero]; exact inv_nonneg.mpr c.quantum.le)
      hCount (hClose.trans (hOrder (le_max_right _ _)))⟩⟩

end QG.Scalar.Dynamics.Radiation
