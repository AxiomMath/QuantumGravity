import QG.Scalar.Dynamics.Radiation.Shares.SharpBroadShareNearSum
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadShareFar
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadShareThreshold
import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadShareSpeed
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadJetPartition
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSpeedSupport

/-! The same share multiplies the retained cubic velocity at every signed date. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Canonical.RadialDelay (Windows)
open private amplitude_sum from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private weighted_amp_add normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private broad_soft_retained from QG.Scalar.Dynamics.Radiation.SoftModes.SharpBroadSoftArc

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {c : Constants} {N j₀ : ℕ} {W : Windows} {w : SplittingWindows N c}
    {δ a A ε K : ℝ}

private theorem broad_share_sum {l b k : ℝ} (hl : 1 ≤ l)
    (C : WickVertexCubeFamily N) (w : SplittingWindows N c) (δ a : ℝ) (j m : ℕ)
    (M T : Finset ℕ) (hd : Disjoint M T) {f : Amp}
    (hf : Amplitude f) (hw : ∀ p, Amplitude (weightAmp (labelWeight p) f))
    (hM : normAmp (weightAmp (labelWeight m)
      ((∑ i ∈ M, broadNearDirection C w δ a j hl hf i) - k • middleSpeed C w M hl hf)) ≤
        l*(ε/2)*b^2)
    (hT : normAmp (weightAmp (labelWeight m)
      (middleSpeed C w T hl hf - k • middleSpeed C w T hl hf)) ≤ l*(ε/2)*b^2) :
    normAmp (weightAmp (labelWeight m) (openingSpeed C w δ a j M T hl hf -
      k • middleSpeed C w (M ∪ T) hl hf)) ≤ l*ε*b^2 := by
  let v := broadNearDirection C w δ a j hl hf
  let u (I : Finset ℕ) := middleSpeed C w I hl hf
  have hv : Amplitude (weightAmp (labelWeight m) (∑ i ∈ M, v i)) := by
    have he : weightAmp (labelWeight m) (∑ i ∈ M, v i) =
        ∑ i ∈ M, weightAmp (labelWeight m) (v i) := by
      funext p
      simp only [weightAmp,Finset.sum_apply,Finset.smul_sum]
    rw [he]
    exact amplitude_sum _ M (fun i _ => (opening_near_valid C w δ a j hl hf hw i).2.2 m)
  have hu (I : Finset ℕ) : Amplitude (weightAmp (labelWeight m) (u I)) :=
    (middle_support C w I hl hf).2.1 m
  have hk (I : Finset ℕ) : Amplitude (weightAmp (labelWeight m) (k • u I)) := by
    rw [weightAmp_real_smul]
    exact line_valid (hu I) _
  have he : openingSpeed C w δ a j M T hl hf - k • middleSpeed C w (M ∪ T) hl hf =
      ((∑ i ∈ M, v i) - k • u M) + (u T - k • u T) := by
    unfold openingSpeed v u middleSpeed
    rw [Finset.sum_union hd,smul_add]
    abel
  rw [he,weighted_amp_add]
  have h₁ : Amplitude (weightAmp (labelWeight m) ((∑ i ∈ M, v i) - k • u M)) := by
    rw [weightAmp_sub]
    exact amplitude_sub hv (hk M)
  have h₂ : Amplitude (weightAmp (labelWeight m) (u T - k • u T)) := by
    rw [weightAmp_sub]
    exact amplitude_sub (hu T) (hk T)
  exact (normAmp_add_bound h₁ h₂).trans ((add_le_add hM hT).trans_eq (by ring))

/-- The error after commuting the common profile out of the velocity is
o(l b²), uniformly on every fixed weighted ball of radius K |b|. -/
theorem broad_share_approx (C : WickVertexCubeFamily N) (hw : Scheduled W j₀ w)
    (hW : TrialOnsets W) (hδ : 0 < δ) (ha : 0 < a) (hA : 0 < A) (m : ℕ)
    (hK : 1 ≤ K) (hε : 0 < ε) :
    ∀ᶠ l : ℝ in atTop, ∀ (hl : 1 ≤ l) {j : ℕ} {z : Bool} {M T : Finset ℕ},
      OpeningRetained w.d j z l M T → r j ≤ A*l → r j^(2/3:ℝ) ≤ l^(98/100:ℝ) →
      ∀ {f : Amp} (hf : Amplitude f), (∀ p, Amplitude (weightAmp (labelWeight p) f)) →
      ∀ {b : ℝ}, 0 < |b| → normAmp (weightAmp (labelWeight (m+2)) f) ≤ K*|b| → K*|b| ≤ 1 →
        normAmp (weightAmp (labelWeight m) (openingSpeed C w δ a j M T hl hf -
          broadShare W δ a l b • middleSpeed C w (broadJetIndices w.d z l) hl hf)) ≤
            l*ε*b^2 := by
  have hK₀ := zero_lt_one.trans_le hK
  have hη := div_pos hε hK₀
  filter_upwards [broad_share_near_sum C hw hδ ha m hK (half_pos hε),
    broad_share_far C hw m hK (half_pos hε), broad_share_speed C hw m hδ ha hA hη,
    broad_share_stages hW hw, broad_share_threshold (W := W) w hδ hK,
    opening_charge_window c hA, broad_share_zero (W := W) hδ ha]
    with l near far speed stages flat charge off hl j z M T ret hTop hm f hf hfW b hb hSize hSmall
  let n := broadShareStage W l
  have hn : 1 ≤ n := (by norm_num : (1:ℝ) ≤ 2).trans stages.1
  have hl₀ := zero_lt_one.trans_le hl
  have h₂ := (QG.Scalar.Laboratory.newton_lower_label (show 2 ≤ m+2 by omega) hf
    (hfW (m+2))).2.trans hSize
  by_cases hLow : |b| ≤ n^(-1/32:ℝ)
  · obtain ⟨hd,_,hI⟩ := broad_soft_retained hl hm ret
    have hIndices : broadJetIndices w.d z l = M ∪ T :=
      Finset.ext fun i => (broad_jet_indices w.d z hl i).trans (hI i).symm
    have hs (i : ℕ) (hi : i ∈ M) := stages.2 i (ret.near hi).1 (ret.near hi).2
    have hr : 0 < r j := pow_pos (by norm_num) _
    have hNear := near hl j M (fun _ hi => (ret.near hi).1)
      (fun _ hi => charge hr hTop (ret.near hi).1) hf hfW hb stages.1
      (fun i hi => ⟨(hs i hi).1.trans (by linarith only [(w.stage i).1]),(hs i hi).2⟩)
      hSize hSmall (fun i hi => flat j i (hs i hi).2 hf (hfW 2) hb hLow h₂)
    have hFar := far hl T (fun _ hi => (ret.far hi).1) hf hfW hb hSize _
      (broad_share_unit W δ a l b)
    simp only [sq_abs] at hNear hFar
    rw [hIndices]
    exact broad_share_sum hl C w δ a j m M T hd hf hfW hNear hFar
  · have hLarge := lt_of_not_ge hLow
    have hScale : n^(-1/24:ℝ) ≤ |b| :=
      (Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (-1/24:ℝ) ≤ -1/32)).trans hLarge.le
    rw [off hLarge,zero_smul,sub_zero]
    calc
      _ ≤ l*(ε/K)*n^(-1/24:ℝ)*normAmp (weightAmp (labelWeight (m+2)) f) :=
        speed hl ret hTop hf hfW (h₂.trans hSmall)
      _ ≤ l*(ε/K)*|b| * (K*|b|) := by
        have hNorm : 0 ≤ normAmp (weightAmp (labelWeight (m+2)) f) := Real.sqrt_nonneg _
        gcongr
      _ = l*ε*b^2 := by rw [← sq_abs b]; field_simp

end QG.Scalar.Dynamics.Radiation
