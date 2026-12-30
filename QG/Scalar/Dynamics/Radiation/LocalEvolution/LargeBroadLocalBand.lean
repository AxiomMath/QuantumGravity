import QG.Scalar.Dynamics.Radiation.LocalEvolution.LargeBroadLowerGap
import QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadCommonPower
import QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadLocalTail

/-! The signed local colour flow preserves a slightly enlarged energy band
up to an exponentially small norm error. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Recognition QG.Spectral
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Laboratory (NewtonLocalGroup NewtonLocalRotation newtonColourBand newtonLocalVacuum)
open Scattering.RadialRegistration (base)
open private impulseActiveObservable from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalGraph
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone
open private stone_add stone_zero from QG.Scalar.Scattering.UpperClock.Operators.UpperGroupIntertwine

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

/-- On the local vacuum sector, the literal signed flow preserves the
doubled colour band with a uniform exponentially small leakage. -/
theorem BroadLocalLimits.band {c : Constants} {N j₀ : ℕ} {η : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W}
    {F : Bool → NewtonLocalGroup c} (lim : BroadLocalLimits Z F)
    (rot : NewtonLocalRotation Z F) :
    ∀ᶠ K : ℕ in atTop, ∀ (b : Bool), K % 2 = b.toNat →
      ∀ {d u τ : ℝ}, 0 < d → u ∈ Icc (1/8 : ℝ) (1/4) → |τ| ≤ c.hbar⁻¹ →
        let E : Spectrum completedHilbert := (base c).F.energy
        ∀ {v : completedHilbert.E}, newtonLocalVacuum K v = v →
          E.P (newtonColourBand d u) v = v →
          ‖(F b).flow τ v - E.P (newtonColourBand d (2*u)) ((F b).flow τ v)‖ ≤
            4*Real.exp (-d/30000)*‖v‖ := by
  have hGrowth : Tendsto (fun k : ℕ => (2 : ℝ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hPrice : ∀ᶠ K : ℕ in atTop, 4*Z.window.C₁ ≤ (2 : ℝ)^(K*K) :=
    (hGrowth.eventually_ge_atTop _).mono fun K hK =>
      hK.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_self K))
  filter_upwards [lim.active, hPrice] with K hActive hK
  intro b hParity d u τ hd hu hτ E v hv hBand
  let U := (F b).flow τ
  let P := newtonLocalVacuum K
  let E₀ := impulseActiveEnergy completedSectors c.hbar (V := univ) MeasurableSet.univ
  have hProject {D : Set ℝ} (hD : MeasurableSet D) : E₀.P D = E.P D := by
    rw [← boundedInd E₀ hD, ← boundedInd E hD]
    exact impulseActiveEnergy_univ_bounded completedSectors c.hbar (indBB hD)
  have hStep : 2*(1 : ℝ)*(2*Z.window.C₁/(2 : ℝ)^(K*K)) ≤ 1 := by
    rw [show 2*(1 : ℝ)*(2*Z.window.C₁/(2 : ℝ)^(K*K)) =
      (4*Z.window.C₁)/(2 : ℝ)^(K*K) by ring]
    exact (div_le_one (by positivity)).mpr hK
  have hTail {s x t : ℝ} (hx : 0 ≤ x) (ht : |t| ≤ c.hbar⁻¹)
      {w : completedHilbert.E} (hw : P w = w) (hs : E.P (Iic s) w = w) :
      ‖E.P (Ioi x) ((F b).flow t w)‖ ≤ Real.exp (s-(99999/100000)*x)*‖w‖ := by
    have hUniv : {k : Space3 | ‖k‖ ∈ (univ : Set ℝ)} = univ := by ext k; simp
    have h := hActive b hParity (B := univ) MeasurableSet.univ
      (fun _ _ => Or.inl (by rw [hUniv]; exact subset_univ _))
      (θ := 1) (a := s) (d := x) (τ := t) zero_le_one hStep hx ht hw
    change E₀.P (Iic s) w = w →
      ‖E₀.P (Ioi x) ((F b).flow t w)‖ ≤ Real.exp (1*(s-(99999/100000)*x))*‖w‖ at h
    simpa only [hProject measurableSet_Iic, hProject measurableSet_Ioi, one_mul] using
      h (by rwa [hProject measurableSet_Iic])
  let Δ := u*(d/1000)
  let lo := d-2*Δ
  let mid := d-(3/2)*Δ
  let hi := d+2*Δ
  let ε := Real.exp (-d/30000)
  have hΔ₁ : d/8000 ≤ Δ := by
    dsimp only [Δ]
    nlinarith only [mul_le_mul_of_nonneg_right hu.1 (show 0 ≤ d/1000 by positivity)]
  have hΔ₂ : Δ ≤ d/4000 := by
    dsimp only [Δ]
    nlinarith only [mul_le_mul_of_nonneg_right hu.2 (show 0 ≤ d/1000 by positivity)]
  have hIn : newtonColourBand d u = Icc (d-Δ) (d+Δ) := rfl
  have hOut : newtonColourBand d (2*u) = Icc lo hi := by
    unfold newtonColourBand lo hi Δ
    congr 1 <;> ring
  rw [hIn] at hBand
  rw [hOut]
  have hCeiling : E.P (Iic (d+Δ)) v = v := by
    rw [← hBand]
    exact outer_projection_of_subset E measurableSet_Icc measurableSet_Iic
      (fun _ ht => ht.2) v
  have hFloor : E.P (Ioi mid) v = v := by
    rw [← hBand]
    refine outer_projection_of_subset E measurableSet_Icc measurableSet_Ioi (fun x hx => ?_) v
    exact lt_of_lt_of_le (show mid < d-Δ by dsimp only [mid]; linarith only [hΔ₁, hd]) hx.1
  have hComm : ∀ w, P (U w) = U (P w) :=
    rot.2.1 b K (by simpa only [show (if b then 1 else 0) = b.toNat by cases b <;> rfl]
      using hParity) τ
  obtain ⟨hP, hShell⟩ := broad_local_vacuum_ops c K
  have hLowComm : Commute P (E.P (Iic lo)) := by
    rw [← hProject measurableSet_Iic]
    exact hShell (impulseActiveObservable c.hbar (V := univ) MeasurableSet.univ) lo
  have inverse : U.symm = (F b).flow (-τ) := by
    ext w
    apply U.symm_apply_eq.mpr
    change w = (F b).flow τ ((F b).flow (-τ) w)
    rw [stone_add (F b).stone, add_neg_cancel, stone_zero (F b).stone]
  have hLower : ‖E.P (Iic lo) (U v)‖ ≤ ε*‖v‖ := by
    refine broad_lower_gap E P U hP hComm (Real.exp_pos _).le hLowComm ?_ hv hFloor
    intro w hw hLow
    rw [inverse]
    exact (hTail (x := mid) (by dsimp only [mid]; linarith only [hΔ₂, hd])
      (by rwa [abs_neg]) hw hLow).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
          dsimp only [lo, mid]
          linarith only [hΔ₁, hd])) (norm_nonneg _))
  have hUpper : ‖E.P (Ioi hi) (U v)‖ ≤ ε*‖v‖ :=
    (hTail (x := hi) (by dsimp only [hi]; linarith only [hΔ₁, hd])
      hτ hv hCeiling).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
          dsimp only [hi]
          linarith only [hΔ₁, hd])) (norm_nonneg _))
  have hHalf := broad_lower_band E (a := lo) (b := hi)
    (by dsimp only [lo, hi]; linarith only [hΔ₁, hd]) hLower hUpper
  have hSub : Ioc lo hi ⊆ Icc lo hi := fun _ hx => ⟨hx.1.le, hx.2⟩
  let w := U v
  have hRest {D : Set ℝ} (hD : MeasurableSet D) :
      E.P Dᶜ w = w-E.P D w :=
    eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using outer_projection_compl E hD w)
  have hEmbed : E.P (Icc lo hi)ᶜ (E.P (Ioc lo hi)ᶜ w) = E.P (Icc lo hi)ᶜ w := by
    change (E.P (Icc lo hi)ᶜ * E.P (Ioc lo hi)ᶜ) w = E.P (Icc lo hi)ᶜ w
    rw [← E.inter _ _ measurableSet_Icc.compl measurableSet_Ioc.compl,
      inter_eq_left.mpr (compl_subset_compl.mpr hSub)]
  change ‖w-E.P (Icc lo hi) w‖ ≤ _
  change ‖w-E.P (Ioc lo hi) w‖ ≤ _ at hHalf
  rw [← hRest measurableSet_Icc, ← hEmbed]
  calc
    _ ≤ ‖E.P (Ioc lo hi)ᶜ w‖ :=
      (fromSpectral E).toEvents.contract measurableSet_Icc.compl _
    _ ≤ 2*(ε*‖v‖) := by rwa [hRest measurableSet_Ioc]
    _ ≤ 4*Real.exp (-d/30000)*‖v‖ := by
      dsimp only [ε]
      nlinarith only [mul_nonneg (Real.exp_pos (-d/30000)).le (norm_nonneg v)]

end QG.Scalar.Dynamics.Radiation
