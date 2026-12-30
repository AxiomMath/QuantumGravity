import QG.Scalar.Dynamics.Einstein.Opening.OpeningSpeedPrice
import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadShareGain

/-! The retained opening speed inherits inverse stage decay from the summed shell gain. -/

noncomputable section

open Filter
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Canonical.RadialDelay (Windows)
open private opening_active_near from QG.Scalar.Dynamics.Einstein.Opening.OpeningSpeedPrice
open private amplitude_sum from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private normAmp_finset_le from QG.Scalar.Fields.Newton.Cubic.NewtonArcSpeed
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private weighted_amp_add normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {c : Constants} {N j₀ : ℕ} {W : Windows} {w : SplittingWindows N c}
    {δ a A ε K : ℝ}

private theorem share_sum_small (hw : Scheduled W j₀ w) (p m : ℕ)
    (hδ : 0 < δ) (ha : 0 < a) (hA : 0 < A) (hε : 0 < ε) (hK : 0 ≤ K) :
    ∀ᶠ L : ℝ in atTop, ∀ {j : ℕ}, r j ≤ A*L →
      ∀ {f : Amp}, Amplitude f → Amplitude (weightAmp (labelWeight 2) f) →
        normAmp (weightAmp (labelWeight 2) f) ≤ 1 →
        ∀ {F : ℝ}, 0 ≤ F → ∀ (I : Finset ℕ) (v : ℕ → Amp),
          (∀ i ∈ I, v i = 0 ∨ (OpeningActive w δ a L (r j) f i ∧
            Amplitude (weightAmp (labelWeight m) (v i)) ∧
            normAmp (weightAmp (labelWeight m) (v i)) ≤ L*(K*openingGain w p L f i)*F)) →
          Amplitude (weightAmp (labelWeight m) (∑ i ∈ I, v i)) ∧
            normAmp (weightAmp (labelWeight m) (∑ i ∈ I, v i)) ≤
              L*ε*(W.stage (L^(98/100 : ℝ)) : ℝ)^(-1/24 : ℝ)*F := by
  let η := ε/(1+K)
  have hη : 0 < η := by unfold η; positivity
  have hSize : K*η ≤ ε := (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) hη.le).trans_eq (mul_div_cancel₀ _ (by positivity))
  filter_upwards [broad_share_gain hw p hδ ha hA hη, eventually_ge_atTop (0:ℝ)]
    with L hGain hL j hTop f hf hw₂ h₂ F hF I v hv
  let d : ℝ := (W.stage (L^(98/100 : ℝ)) : ℝ)^(-1/24 : ℝ)
  have hd : 0 ≤ d := Real.rpow_nonneg (Nat.cast_nonneg _) _
  let S := I.filter fun i => v i ≠ 0
  let u (i : ℕ) := weightAmp (labelWeight m) (v i)
  have hu (i : ℕ) (hi : i ∈ S) : OpeningActive w δ a L (r j) f i ∧ Amplitude (u i) ∧
      normAmp (u i) ≤ L*(K*openingGain w p L f i)*F := by
    obtain ⟨hi,hne⟩ := Finset.mem_filter.mp hi
    exact (hv i hi).resolve_left hne
  have hSum : weightAmp (labelWeight m) (∑ i ∈ I, v i) = ∑ i ∈ S, u i := by
    have he : ∑ i ∈ S, v i = ∑ i ∈ I, v i := Finset.sum_subset (Finset.filter_subset _ _)
      (fun i hi hn => Classical.byContradiction fun hne => hn (Finset.mem_filter.mpr ⟨hi,hne⟩))
    rw [← he]
    funext k
    simp only [u,weightAmp,Finset.sum_apply,Finset.smul_sum]
  rw [hSum]
  have hV (i : ℕ) (hi : i ∈ S) := (hu i hi).2.1
  refine ⟨amplitude_sum u S hV,?_⟩
  have hR : 0 < r j := pow_pos (by norm_num) _
  have h := hGain hR hTop hf hw₂ h₂ S (fun i hi => (hu i hi).1)
  calc
    _ ≤ ∑ i ∈ S, normAmp (u i) := normAmp_finset_le S u hV
    _ ≤ ∑ i ∈ S, L*(K*openingGain w p L f i)*F := Finset.sum_le_sum fun i hi => (hu i hi).2.2
    _ = L*(K*∑ i ∈ S, openingGain w p L f i)*F := by rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_mul]
    _ ≤ L*(K*(η*d))*F := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h hK) hL) hF
    _ = L*((K*η)*d)*F := by rw [mul_assoc K η d]
    _ ≤ L*ε*d*F := by
      rw [mul_assoc L ε d]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hSize hd) hL) hF

private theorem share_force_small (C : WickVertexCubeFamily N) (hw : Scheduled W j₀ w) (m : ℕ)
    (hδ : 0 < δ) (ha : 0 < a) (hA : 0 < A) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (hL : 1 ≤ L) {j : ℕ} {z : Bool} {M T : Finset ℕ},
      OpeningRetained w.d j z L M T → r j ≤ A*L →
      ∀ {f : Amp} (hf : Amplitude f), (∀ k, Amplitude (weightAmp (labelWeight k) f)) →
        normAmp (weightAmp (labelWeight 2) f) ≤ 1 →
        let u := openingForce C w δ a j M T hL hf
        Amplitude (weightAmp (labelWeight m) u) ∧
          normAmp (weightAmp (labelWeight m) u) ≤
            L*ε*(W.stage (L^(98/100 : ℝ)) : ℝ)^(-1/24 : ℝ)*normAmp (weightAmp (labelWeight m) f) := by
  obtain ⟨K,hK,price⟩ := opening_local_velocity C w m
  obtain ⟨_,_,valid⟩ := broad_velocity_weight C w
  filter_upwards [share_sum_small hw (123+m) m hδ ha hA (half_pos hε) hK]
    with L hSum hL j z M T hI hTop f hf hwf h₂ u
  let d : ℝ := (W.stage (L^(98/100 : ℝ)) : ℝ)^(-1/24 : ℝ)
  let F := normAmp (weightAmp (labelWeight m) f)
  let V (i : ℕ) := newtonCubicVelocity C w i hL hf
  let U := openingNearForce C w δ a j hL hf
  let P (i : ℕ) := L*(K*openingGain w (123+m) L f i)*F
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hVel (i : ℕ) : normAmp (weightAmp (labelWeight m) (V i)) ≤ P i := by
    let b := wickVertexDyadicStageLength (w.J i)
    have hb : 0 ≤ b := zero_le_one.trans (idealColourCut_stage w i).1
    have hJ : 1 ≤ (w.J i)^(1/64:ℝ) := Real.one_le_rpow
      ((by norm_num : (1:ℝ) ≤ 3).trans (w.stage i).1) (by norm_num)
    refine (price hL i hf (hwf m)).trans ?_
    apply mul_le_mul_of_nonneg_right _ hF
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hL)
    rw [openingGain,← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (mul_nonneg hK (pow_nonneg hb _)) hJ) (openingLoad_nonneg ..)
  have near := hSum hTop hf (hwf 2) h₂ hF M U ?_
  · have far := hSum hTop hf (hwf 2) h₂ hF T V ?_
    · change Amplitude (weightAmp (labelWeight m) ((∑ i ∈ M, U i) + ∑ i ∈ T, V i)) ∧ _
      change _ ∧ normAmp (weightAmp (labelWeight m) ((∑ i ∈ M, U i) + ∑ i ∈ T, V i)) ≤ L*ε*d*F
      rw [weighted_amp_add]
      exact ⟨amplitude_add near.1 far.1, (normAmp_add_bound near.1 far.1).trans
        ((add_le_add near.2 far.2).trans_eq (by ring))⟩
    · intro i hi
      have hR := (hI.far hi).1
      exact Or.inr ⟨⟨(Real.rpow_le_rpow_of_exponent_le hL (by norm_num :
        (98/100:ℝ) ≤ 102/100)).trans hR,Or.inl hR⟩,(valid hL i m hf).2.1,hVel i⟩
  · intro i hi
    by_cases hp : openingProfile w δ a j L f i = 0
    · exact Or.inl (opening_near_zero C w δ a j hL hf i hp).1
    refine Or.inr ⟨opening_active_near hI hi hp,(opening_near_valid C w δ a j hL hf hwf i).1.2 m,?_⟩
    dsimp only [U,openingNearForce]
    rw [weightAmp_real_smul,normAmp_real_smul _ (valid hL i m hf).2.1,abs_pow]
    exact (mul_le_of_le_one_left (Real.sqrt_nonneg _)
      (pow_le_one₀ (abs_nonneg _) (opening_profile_bound w δ a j L f i))).trans (hVel i)

theorem broad_share_speed (C : WickVertexCubeFamily N) (hw : Scheduled W j₀ w) (m : ℕ)
    (hδ : 0 < δ) (ha : 0 < a) (hA : 0 < A) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (hL : 1 ≤ L) {j : ℕ} {z : Bool} {M T : Finset ℕ},
      OpeningRetained w.d j z L M T → r j ≤ A*L →
      ∀ {f : Amp} (hf : Amplitude f), (∀ k, Amplitude (weightAmp (labelWeight k) f)) →
        normAmp (weightAmp (labelWeight 2) f) ≤ 1 →
        normAmp (weightAmp (labelWeight m) (openingSpeed C w δ a j M T hL hf)) ≤
          L*ε*(W.stage (L^(98/100 : ℝ)) : ℝ)^(-1/24 : ℝ)*normAmp (weightAmp (labelWeight (m+2)) f) := by
  obtain ⟨K,hK,price⟩ := opening_diagonal_price C w hδ ha m
  filter_upwards [share_force_small C hw m hδ ha hA (half_pos hε),
    share_sum_small hw 124 m hδ ha hA (half_pos hε) hK,opening_charge_window c hA]
    with L hForce hSum hCut hL j z M T hI hTop f hf hwf h₂
  let d : ℝ := (W.stage (L^(98/100 : ℝ)) : ℝ)^(-1/24 : ℝ)
  let F := normAmp (weightAmp (labelWeight (m+2)) f)
  let D (i : ℕ) := broadNearDirection C w δ a j hL hf i - openingNearForce C w δ a j hL hf i
  let u := openingForce C w δ a j M T hL hf
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hD : Amplitude (weightAmp (labelWeight m) (∑ i ∈ M, D i)) ∧
      normAmp (weightAmp (labelWeight m) (∑ i ∈ M, D i)) ≤ L*(ε/2)*d*F := by
    apply hSum hTop hf (hwf 2) h₂ hF
    intro i hi
    by_cases hp : openingProfile w δ a j L f i = 0
    · obtain ⟨h₁,h₂'⟩ := opening_near_zero C w δ a j hL hf i hp
      exact Or.inl (by unfold D; rw [h₂',h₁,sub_zero])
    have hR : 0 < r j := pow_pos (by norm_num) _
    refine Or.inr ⟨opening_active_near hI hi hp,?_,price hL j i
      (hCut hR hTop (hI.near hi).1) hf hwf (opening_unit_amplitude hf (hwf 2) h₂)⟩
    obtain ⟨hu,hg⟩ := opening_near_valid C w δ a j hL hf hwf i
    unfold D
    rw [weightAmp_sub]
    exact amplitude_sub (hg.2 m) (hu.2 m)
  have hU := hForce hL hI hTop hf hwf h₂
  have hU' : normAmp (weightAmp (labelWeight m) u) ≤ L*(ε/2)*d*F :=
    hU.2.trans (mul_le_mul_of_nonneg_left
      (QG.Scalar.Laboratory.newton_lower_label (Nat.le_add_right m 2) hf (hwf (m+2))).2
      (mul_nonneg (mul_nonneg (zero_le_one.trans hL) (half_pos hε).le)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
  have he : openingSpeed C w δ a j M T hL hf = (∑ i ∈ M, D i) + u := by
    dsimp only [openingSpeed,u,openingForce,D]
    rw [Finset.sum_sub_distrib,← add_assoc,sub_add_cancel]
  rw [he,weighted_amp_add]
  exact (normAmp_add_bound hD.1 hU.1).trans
    ((add_le_add hD.2 hU').trans_eq (by change _ = L*ε*d*F; ring))

end QG.Scalar.Dynamics.Radiation
