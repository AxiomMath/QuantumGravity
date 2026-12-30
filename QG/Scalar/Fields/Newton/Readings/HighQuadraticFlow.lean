import QG.Scalar.Fields.Newton.Readings.HighQuadratic
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadJointEvolution

/-! A common two-date flow on the joint and free energy scales. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering.RadialRegistration (base)
open private broad_leading_rate from QG.Scalar.Dynamics.Radiation.Profiles.BroadLeadingTransport

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

local notation "Joint[" c "]" => completedSectors.jointEnergy (Constants.hbar c) 1
set_option quotPrecheck false in
local notation "Energy[" c "]" => (completedSectors.fock (Constants.hbar c)).energy

/-- One two-date propagator gives joint column bounds and free transport
at arbitrary dates, including dates chosen after cofinal reindexing. -/
theorem HighQuadratic.flow {c : Constants} {t : ℝ} {L : ℕ → ℝ}
    {A : ℕ → ℝ → Module.End ℂ (movingEnergyCore Joint[c])}
    (h : HighQuadratic c (uIcc 0 t) L A) (hL : Tendsto L atTop atTop) :
    ∃ V, BroadJointFlow Joint[c] L t (-1/c.hbar) A V ∧
      ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
        ∀ r s : ℕ → ℝ, (∀ n, r n ∈ uIcc 0 t) → (∀ n, s n ∈ uIcc 0 t) →
          BroadTransport (base c) (L ∘ φ) (fun n => V (φ n) (r n) (s n)) := by
  let a := -1/c.hbar
  have hJ : Joint[c].nonnegative := completedSectors.joint_nonnegative c.quantum zero_le_one
  have hA := h.1
  have hForm (p : ℕ) (hp : 1 ≤ p) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ s ∈ uIcc 0 t, ∀ G : Spectrum completedHilbert,
        G = Joint[c] ∨ G = Energy[c] → BroadImaginary Joint[c] G p (A n s) (ε * Real.log (L n)) := by
    obtain ⟨C, hC, hPrice⟩ := h.2 p hp
    have hRoot := (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp hL)).eventually_ge_atTop (1/ε)
    filter_upwards [hPrice, hC (1/2) (by norm_num), hRoot, hL.eventually_ge_atTop 1] with n hn hc hr hl
    have hSmall : C n ≤ ε * Real.log (L n) := calc
      _ ≤ Real.sqrt (Real.log (L n)) := (le_abs_self _).trans (by
        simpa only [zero_add, Function.comp_apply, Real.sqrt_eq_rpow] using hc)
      _ = 1 * Real.sqrt (Real.log (L n)) := (one_mul _).symm
      _ ≤ (Real.sqrt (Real.log (L n)) * ε) * Real.sqrt (Real.log (L n)) :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hr) (Real.sqrt_nonneg _)
      _ = _ := by
        rw [mul_comm (Real.sqrt (Real.log (L n))) ε, mul_assoc, ← pow_two,
          Real.sq_sqrt (Real.log_nonneg hl)]
    exact fun s hs G hG => (hn s hs G hG).mono hSmall
  choose! T hT hEq using
    fun n (hn : BroadHamiltonian Joint[c] (uIcc 0 t) (A n)) => hn.velocity hJ a
  choose! V hId hCompose hProp hDeriv using
    fun n (hn : BroadHamiltonian Joint[c] (uIcc 0 t) (A n)) => broad_evolution hJ (hT n hn)
  have hMarginal (G : Spectrum completedHilbert) (hG : G = Joint[c] ∨ G = Energy[c]) :
      G.nonnegative ∧ BroadMarginal Joint[c] G := by
    rcases hG with rfl | rfl
    · exact ⟨hJ, broad_marginal_self _⟩
    · exact ⟨(completedSectors.energyScale c.quantum).nonnegative,
        broad_joint_support (c := c) completedSectors⟩
  have hGraph (m : ℕ) (hm : 1 ≤ m) (ξ : ℝ) (hξ : 0 < ξ) :
      ∀ᶠ n in atTop, ∀ r s : ℝ, r ∈ uIcc 0 t → s ∈ uIcc 0 t →
        ∀ G : Spectrum completedHilbert, G = Joint[c] ∨ G = Energy[c] →
        ∀ (v z : completedHilbert.E), ScalarModel.Graph (G.power m) v z →
          G.graphBound m (V n r s v) ((L n)^ξ * ‖z‖) := by
    obtain ⟨ε, hε, hRate⟩ := broad_leading_rate a 0 le_rfl (t := t) hξ
    filter_upwards [hA, hForm m hm ε hε, hL.eventually hRate, hL.eventually_ge_atTop 1]
      with n hn hSmall hRateAt hl
    intro r s hr hs G hG v z hz
    have hInterval : uIcc r s ⊆ uIcc 0 t := uIcc_subset_uIcc hr hs
    have hWidth : |s - r| ≤ |t| := by
      simpa only [sub_zero] using abs_sub_le_of_uIcc_subset_uIcc hInterval
    have hSkewForm : ∀ q ∈ uIcc r s, BroadForm Joint[c] G m (T n q) (|a| * (ε * Real.log (L n))) := by
      intro q hq
      rw [hEq n hn q (hInterval hq)]
      exact (hSmall q (hInterval hq) G hG).form a
    obtain ⟨hG₀, hMarg⟩ := hMarginal G hG
    obtain ⟨u, hu, huNorm⟩ := hProp n hn G hG₀ hMarg m r s _ hSkewForm v z hz
    have hCost : 0 ≤ |a| * (ε * Real.log (L n)) :=
      mul_nonneg (abs_nonneg _) (mul_nonneg hε.le (Real.log_nonneg hl))
    have hFactor : Real.exp (|a| * (ε * Real.log (L n)) * |s-r|) + 2 ≤ (L n)^ξ := by
      have hExp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hWidth hCost)
      refine (add_le_add hExp (le_refl (2 : ℝ))).trans ?_
      simpa only [zero_add] using hRateAt t right_mem_uIcc
    exact ⟨u, hu, huNorm.trans (mul_le_mul_of_nonneg_right hFactor (norm_nonneg _))⟩
  refine ⟨V, ⟨?_, ?_⟩, ?_⟩
  · filter_upwards [hA] with n hn
    refine ⟨hId n hn, hCompose n hn, ?_⟩
    intro r s hs v
    obtain ⟨w, hw, hd⟩ := hDeriv n hn r s v
    rw [hEq n hn s hs, LinearMap.smul_apply, Submodule.coe_smul_of_tower] at hd
    exact ⟨w, hw, hd⟩
  · intro r s hr hs v hv m ξ hξ
    cases m with
    | zero =>
      obtain ⟨C, hC, hInput⟩ := hv 0 ξ hξ
      refine ⟨C, hC, ?_⟩
      filter_upwards [hInput] with n hn
      obtain ⟨z, hz, hzNorm⟩ := hn
      have hvEq : v n = z := (powerZero Joint[c] _ _).mp (by simpa only [Nat.cast_zero] using hz)
      refine ⟨V n (r n) (s n) (v n), ?_, ?_⟩
      · rw [Nat.cast_zero, powerZero]
      · rwa [(V n (r n) (s n)).norm_map, hvEq]
    | succ m =>
      obtain ⟨C, hC, hInput⟩ := hv (m+1) (ξ/2) (half_pos hξ)
      refine ⟨C, hC, ?_⟩
      filter_upwards [hInput, hGraph (m+1) (Nat.succ_pos m) (ξ/2) (half_pos hξ),
        hL.eventually_ge_atTop 1] with n hInput hAt hl
      obtain ⟨z, hz, hzNorm⟩ := hInput
      obtain ⟨w, hw, hwNorm⟩ := hAt (r n) (s n) (hr n) (hs n) Joint[c] (Or.inl rfl) (v n) z hz
      refine ⟨w, hw, hwNorm.trans ?_⟩
      calc
        _ ≤ (L n)^(ξ/2) * (C * (L n)^(ξ/2)) :=
          mul_le_mul_of_nonneg_left hzNorm (Real.rpow_nonneg (zero_le_one.trans hl) _)
        _ = C * (L n)^ξ := by
          rw [mul_left_comm _ C, ← Real.rpow_add (zero_lt_one.trans_le hl), add_halves]
  · intro φ hφ r s hr hs m hm ξ hξ
    refine ⟨m, le_rfl, ?_⟩
    filter_upwards [hφ.eventually (hGraph m hm ξ hξ), hφ.eventually (hL.eventually_ge_atTop 1)]
      with n hAt hl
    intro R _ _ v D _ hInput
    obtain ⟨z, hz, hzNorm⟩ := hInput
    obtain ⟨w, hw, hwNorm⟩ := hAt (r n) (s n) (hr n) (hs n) Energy[c] (Or.inr rfl) v z hz
    refine ⟨w, hw, hwNorm.trans ?_⟩
    rw [mul_assoc ((L ∘ φ) n ^ ξ)]
    exact mul_le_mul_of_nonneg_left hzNorm (Real.rpow_nonneg (zero_le_one.trans hl) _)

end QG.Scalar.Fields
