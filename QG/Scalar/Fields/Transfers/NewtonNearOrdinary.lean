import QG.Scalar.Fields.Newton.Profiles.NewtonNearShell
import QG.Scalar.Fields.Transfers.NewtonHardProjection
import QG.Scalar.Fields.Newton.Profiles.NewtonEnergyRange
import QG.Scalar.Fields.Transfers.MovingOrderedWaitRegisteredWait
import QG.Scalar.Fields.Transfers.MovingOrderedWaitInstalledShell

/-! Removing the literal measured hard collision in the moving frame. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical Canonical.RadialDelay QG.Spectral
open Canonical.CellRegion (scale)

set_option autoImplicit false

open private trialShellBounds_operator_congr from QG.Scalar.Fields.Transfers.MovingOrderedWaitRegisteredWait

variable {c : Constants} {x : Realized c} {M : UpperMesh} {d : Design c M}
    {a₀ : ℝ} {onset : ℕ} (A : CellRegion.Data x d.windows a₀ onset)
    {zeta : ℕ → ℝ → ℝ} (hzeta : ∀ i, Measurable (zeta i))
    (W : ℕ → MovingOrderedWaitShell x.H)

private theorem collision_restriction {i : ℕ} (Q : QG.Scalar.Integration.RegisteredPhysicalCollisionStage d i)
    (hQ : registeredPhysicalCollision_signedRowPrice Q a₀ ≤ scale i) (v : x.H.E) :
    ‖Q.collision A v‖ ≤ scale i *
      ‖movingOrderedWait_collisionProjection x d A.profiles a₀ A.carrierStart i v‖ := by
  let P := movingOrderedWait_collisionProjection x d A.profiles a₀ A.carrierStart i
  have hPP : P * P = P :=
    (movingOrderedWait_collisionProjection_projection x d A.profiles a₀ A.carrierStart i).1
  have hRight : Q.collision A * P = Q.collision A := by
    unfold QG.Scalar.Integration.RegisteredPhysicalCollisionStage.collision movingOrderedWait_physicalPairedCollision
      movingOrderedWait_collisionSandwich
    dsimp only
    unfold P at *
    simp only [mul_assoc, hPP]
  have hNorm : ‖Q.collision A‖ ≤ scale i :=
    (movingOrderedWait_physicalPairedCollision_norm x d A.profiles a₀ A.carrierStart i
      Q.measurableRegion Q.softBand Q.softScale_pos A.a_pos.le Finset.univ Q.row Q.taperMeasurable
      ((abs_nonneg _).trans (Q.taper_bound 0)) Q.taper_bound).trans hQ
  calc
    _ = ‖(Q.collision A * P) v‖ := by rw [hRight]
    _ ≤ ‖Q.collision A‖ * ‖P v‖ := (Q.collision A).le_opNorm (P v)
    _ ≤ _ := mul_le_mul_of_nonneg_right hNorm (norm_nonneg _)

private theorem near_dyad_tail {b B a : ℝ} (hb : 0 < b) (ha : 0 < a)
    {Q : ℕ → Prop} (hQ : ∀ᶠ i in atTop, Q i) :
    ∀ᶠ L : ℝ in atTop, ∀ e ∈ Icc b B, ∀ i : ℕ,
      L*e/4 ≤ a * scale i ∧ a * scale i ≤ 4*(L*e) →
        Q i ∧ scale i ≤ (4*B/a)*L := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 hQ
  filter_upwards [eventually_ge_atTop (4*a*scale n/b), eventually_gt_atTop (0:ℝ)] with L hL hPos
  intro e he i hi
  have h₁ : 4*a*scale n ≤ L*e := ((div_le_iff₀ hb).mp hL).trans
    (mul_le_mul_of_nonneg_left he.1 hPos.le)
  have h₂ : a * scale i ≤ 4*(L*B) :=
    hi.2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he.2 hPos.le) (by norm_num))
  constructor
  · apply hn
    by_contra! h
    have hStrict : a * scale i < a * scale n :=
      mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) h) ha
    linarith only [hi.1, hStrict, h₁]
  · rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    linarith only [h₂]

private theorem near_collision_price {L K N : ℝ} (hL : 1 ≤ L)
    (hLarge : 1 + 5*K ≤ L) (hN : 0 ≤ N) :
    (L^6)⁻¹ * N + 5 * (K*L * ((L^5)⁻¹ * N)) ≤ (L^3)⁻¹ * N := by
  have hL₀ := zero_lt_one.trans_le hL
  calc
    _ ≤ (L^4)⁻¹ * N + 5 * (K*L * ((L^5)⁻¹ * N)) :=
      add_le_add (mul_le_mul_of_nonneg_right
        (inv_anti₀ (by positivity) (pow_le_pow_right₀ hL (by decide))) hN) le_rfl
    _ = (1 + 5*K) * (L^4)⁻¹ * N := by field_simp
    _ ≤ L * (L^4)⁻¹ * N := by gcongr
    _ = _ := by field_simp

set_option maxHeartbeats 1800000 in
/-- Uniformly about the compact set of positive centres only the ordinary
operators of at most five dyads enter the first graph, with an error
smaller than the one needed in the linear and quadratic wait comparison. -/
theorem newton_near_ordinary (S : Sectors x.H) (hFree : x.F = S.fock c.hbar)
    {a ζ : ℝ} {C : ℕ → Op x.H} (D : TrialShellBounds x.F.energy C a ζ)
    (hInstall : ∀ᶠ i : ℕ in atTop, ∃ Q : QG.Scalar.Integration.RegisteredPhysicalCollisionStage d i,
      C i = (Q.installed A (hzeta i) (W i)).interaction (scale i) ∧
      registeredPhysicalCollision_signedRowPrice Q a₀ ≤ scale i)
    {P : Set Amp} (hP : ∀ p ∈ P, Amplitude p ∧ 0 < normAmp p)
    (hCompact : IsCompact (ampLp '' P)) :
    let O (i : ℕ) := (QG.Scalar.Integration.orderedGuardedShell A (zeta i) (hzeta i) (W i) i).guardedOrdinary (scale i)
    ∃ M ≥ (0 : ℝ), ∃ r > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ p ∈ P,
      ∀ {f : Amp}, Amplitude (toEnergy c f) → normAmp (toEnergy c f - p) ≤ r →
        Amplitude f → (∀ m, Amplitude (weightAmp (labelWeight m) f)) →
        normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4 : ℝ) →
        let e := normAmp (toEnergy c f)^2
          ∃ I : Finset ℕ, I.card ≤ 5 ∧
            (∀ i, i ∈ I ↔ L*e/4 ≤ a * scale i ∧ a * scale i ≤ 4*(L*e)) ∧
            ∀ {v z : x.H.E}, Graph ((S.fock c.hbar).energy.power 16) v z →
              let u := S.scaling L (S.displacement (L • f) v)
              ∃ y, Graph (S.fock c.hbar).energy.operator u y ∧
                ‖y - (L*e) • u‖ ≤ (1 + M * normAmp (weightAmp (labelWeight 2) f)) * ‖z‖ ∧
                ∃ w, Graph D.operator u w ∧ ‖w - (y + ∑ i ∈ I, O i u)‖ ≤ (L^3)⁻¹ * ‖z‖ := by
  intro O
  obtain ⟨b,hb,B,hB,r,hr,hRange⟩ := newton_energy_range hP hCompact
  have D' : TrialShellBounds (S.fock c.hbar).energy C a ζ := hFree ▸ D
  have hOp : D'.operator = D.operator := trialShellBounds_operator_congr
    (congrArg (fun F : Fock x.H c.hbar => F.energy.operator) hFree.symm) D D'
  obtain ⟨M,hM,hNear⟩ := newton_near_shell (c := c) S D' hb
  let K := 4*B/a
  have hK : 0 < K := div_pos (by positivity) D.scale_pos
  refine ⟨M,hM,r,hr,?_⟩
  filter_upwards [hNear, near_dyad_tail (B := B) hb D.scale_pos hInstall,
    newton_hard_projection x d A.profiles a₀ A.carrierStart S hFree hK,
    eventually_ge_atTop (1:ℝ), eventually_ge_atTop (1 + 5*K)]
    with L hNearL hDyad hHard hL hLarge
  intro p hp f hE hClose hf hfW h₁₇ e
  have hRangeL := hRange p hp hE hClose
  obtain ⟨I,hCard,hI,hFull⟩ := hNearL hf hfW hE h₁₇ hRangeL.1
  refine ⟨I,hCard,hI,?_⟩
  intro v z hz u
  obtain ⟨y,hy,hyN,w,hw,hwN⟩ := hFull hz
  rw [hOp] at hw
  refine ⟨y,hy,hyN,w,hw,?_⟩
  have hCost (i : ℕ) (hi : i ∈ I) :
      ‖C i u - O i u‖ ≤ K * L * ((L^5)⁻¹ * ‖z‖) := by
    obtain ⟨⟨Q,hCoeff,hPrice⟩,hScale⟩ := hDyad e hRangeL i ((hI i).mp hi)
    have hEq : C i = O i + Q.collision A :=
      hCoeff.trans (Q.installed_interaction A (hzeta i) (W i))
    rw [hEq, add_apply, add_sub_cancel_left]
    exact (collision_restriction A Q hPrice u).trans (mul_le_mul hScale
      (hHard i hScale hf hfW h₁₇ hz) (norm_nonneg _) (mul_nonneg hK.le (zero_le_one.trans hL)))
  calc
    _ ≤ ‖w - (y + ∑ i ∈ I, C i u)‖ +
        ‖(y + ∑ i ∈ I, C i u) - (y + ∑ i ∈ I, O i u)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (L^6)⁻¹ * ‖z‖ + 5 * (K*L * ((L^5)⁻¹ * ‖z‖)) := by
      refine add_le_add hwN ?_
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hCost).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (by positivity)
    _ ≤ _ := near_collision_price hL hLarge (norm_nonneg _)

end QG.Scalar.Fields
