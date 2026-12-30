import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourFinite
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourPartition

/-! Restoration of the target generator between the two narrow windows in `sp:II:dy:hits`,
on the actual finite Newton column. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredConversionWindow (narrow wide narrow_borel wide_borel)
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

private theorem colour_partition_price {H : Hilbert} (P T F : Op H)
    (N W R : ℕ → Op H) (I : Finset ℕ) (hI : I.card ≤ 7) {v : H.E} (hv : P v = v)
    (hSum : ∀ x, (∑ j ∈ I, N j (P x)) = P x)
    (hPlateau : ∀ j, (∀ x, N j (P x) = 0) ∨ (∀ x, W j (P x) = P x))
    (hN : ∀ j x, P (N j x) = N j (P x)) (hW : ∀ j x, P (W j x) = W j (P x))
    (hNorm : ∀ j x, ‖N j (P x)‖ ≤ ‖P x‖) {δ : ℝ} (hδ : 0 ≤ δ)
    (step : ∀ j ∈ I, (∃ x, N j (P x) ≠ 0) →
      ∀ x, x = v ∨ x = N j v → ‖P (R j x - (F - T) x)‖ ≤ δ) :
    ‖P (T v + (∑ j ∈ I, (1/2 : ℂ) • (N j (R j (W j v)) + W j (R j (N j v)))) - F v)‖ ≤
      7 * δ := by
  let part (j : ℕ) (S : Op H) := (1/2 : ℂ) • (N j (P (S v)) + P (S (N j v)))
  let D := F - T
  have hPart (j : ℕ) :
      P ((1/2 : ℂ) • (N j (R j (W j v)) + W j (R j (N j v)))) = part j (R j) := by
    rw [map_smul, map_add, hN, hW]
    rcases hPlateau j with hz | hw
    · have hnv : N j v = 0 := (congrArg (N j) hv.symm).trans (hz v)
      simp only [part,hz,hnv,map_zero]
    · have hwv : W j v = v := (congrArg (W j) hv.symm).trans ((hw v).trans hv)
      rw [hwv,hw]
  have hD : (∑ j ∈ I, part j D) = P (F v) - P (T v) := by
    have hvSum : (∑ j ∈ I, N j v) = v := by simpa only [hv] using hSum v
    unfold part
    rw [← Finset.smul_sum,Finset.sum_add_distrib,hSum,← map_sum,← map_sum,hvSum,
      ← two_smul ℂ,smul_smul,show (1/2:ℂ)*2 = 1 by norm_num,one_smul]
    exact map_sub P _ _
  have hCost (j : ℕ) (hj : j ∈ I) : ‖part j (R j) - part j D‖ ≤ δ := by
    by_cases h : ∃ x, N j (P x) ≠ 0
    · have h₀ := step j hj h v (Or.inl rfl)
      have h₁ := step j hj h (N j v) (Or.inr rfl)
      have heq : part j (R j) - part j D = (1/2:ℂ) •
          (N j (P (R j v - D v)) + P (R j (N j v) - D (N j v))) := by
        simp only [part,← smul_sub,map_sub]
        congr 1
        abel
      rw [heq,norm_smul, norm_div, norm_one, Complex.norm_ofNat]
      exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
        (add_le_add ((hNorm j _).trans h₀) h₁)) (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by ring)
    · push Not at h
      have hnv : N j v = 0 := (congrArg (N j) hv.symm).trans (h v)
      simpa only [part,h,hnv,map_zero,sub_self,norm_zero] using hδ
  have hEq : P (T v + (∑ j ∈ I, (1/2:ℂ) • (N j (R j (W j v)) + W j (R j (N j v)))) - F v) =
      ∑ j ∈ I, (part j (R j) - part j D) := by
    rw [map_sub, map_add, map_sum, Finset.sum_sub_distrib, hD]
    simp_rw [hPart]
    abel
  rw [hEq]
  calc
    _ ≤ ∑ _j ∈ I, δ := (norm_sum_le _ _).trans (Finset.sum_le_sum hCost)
    _ = (I.card : ℝ) * δ := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hI) hδ

/-- The local comparison uses the same linear target at every radius.
The two inputs to a correction are the incident cut and its smooth
narrow square. Only corrections meeting the central band are tested. -/
def NewtonColourCorrection (c : Constants) (s : Schedule) (visible : ℕ) (stage : ℕ → ℕ)
    (K H : ℕ → ℕ → Op completedHilbert) (near : ℕ → Op completedHilbert)
    (d : ℝ) (n : ℕ) (v : completedHilbert.E) (F : Op completedHilbert) (δ : ℝ) : Prop :=
  let E : Spectrum completedHilbert := (base c).F.energy
  let P := E.P (newtonColourBand d 10)
  let T := newtonColourVisible c visible stage K d n
  let R := newtonColourDifference c visible stage K H near d n
  ∀ j, d/8 ≤ c.mass * r j ∧ c.mass * r j ≤ 8*d →
    let N := E.bounded (fun e => narrow c s j e * narrow c s j e)
    (∃ x, N (P x) ≠ 0) → ∀ x, x = v ∨ x = N v → ‖P (R j x - (F - T) x)‖ ≤ δ

/-- The polarized corrections restore the missing common term on both
sides. The at most seven local errors add in norm. -/
theorem newton_colour_restore (c : Constants) (s : Schedule) (first : ℕ) :
    ∀ᶠ d : ℝ in atTop, ∀ {visible : ℕ} {stage : ℕ → ℕ}
      {K H : ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
      {n : ℕ} {v : completedHilbert.E} {F : Op completedHilbert} {δ : ℝ}, 0 ≤ δ →
      let P : Op completedHilbert := (base c).F.energy.P (newtonColourBand d 10)
      P v = v → NewtonColourCorrection c s visible stage K H near d n v F δ →
      ‖P (newtonColourRaw c s visible first stage K H near n v - F v)‖ ≤ 7 * δ := by
  filter_upwards [newton_colour_partition c s first, eventually_gt_atTop (0:ℝ)] with d part hd
  intro visible stage K H near n v F δ hδ P hv h
  let E : Spectrum completedHilbert := (base c).F.energy
  let N (j : ℕ) := E.bounded (fun e => narrow c s j e * narrow c s j e)
  let W (j : ℕ) := E.bounded (wide c j)
  obtain ⟨I,hCard,hI,hFirst,hSum,hOff,hWide⟩ := part
  have hBound : boundedEnergy (base c) (2*d) v := (congrArg (E.P (Iic (2*d))) hv.symm).trans
    ((outer_projection_of_subset E measurableSet_Icc measurableSet_Iic
      (show newtonColourBand d 10 ⊆ Iic (2*d) from fun _ he =>
        he.2.trans (by linarith only [hd])) v).trans hv)
  have hTail (j : ℕ) (hj : j ∉ I) : N j v = 0 ∧ W j v = 0 := by
    have eq : N j (P v) = 0 ∧ W j (P v) = 0 := hOff j hj v
    rwa [hv] at eq
  have commute {g : ℝ → ℂ} (hg : IsBoundedBorel g) (u : completedHilbert.E) :
      P (E.bounded g u) = E.bounded g (P u) := by
    change E.P (newtonColourBand d 10) (E.bounded g u) =
      E.bounded g (E.P (newtonColourBand d 10) u)
    have hBand : MeasurableSet (newtonColourBand d 10) := measurableSet_Icc
    rw [← boundedInd E hBand, boundedMul E (indBB hBand) hg,
      boundedMul E hg (indBB hBand), mul_comm]
  rw [newton_colour_finite hd hBound I (fun j hj => ⟨hFirst j hj,((hI j).mp hj).2⟩) hTail]
  exact colour_partition_price P _ F N W _ I hCard hv hSum hWide
    (fun j => commute (bbMul (narrow_borel c s j) (narrow_borel c s j)))
    (fun j => commute (wide_borel c j)) (newton_colour_narrow_contract c s d) hδ
    (fun j hj => h j ((hI j).mp hj))

end QG.Scalar.Laboratory
