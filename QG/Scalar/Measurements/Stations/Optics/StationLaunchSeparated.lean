import QG.Scalar.Measurements.Stations.Optics.StationLaunchMoment
import QG.Scalar.Measurements.Stations.AngularModes.StationOddGram

/-! The finite separated launch source satisfies the angular and time moment bounds. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped Classical ContDiff InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4096

/-- Finitely many smooth angular columns and small time-derivative
energies of their radial paths suffice for the incident launch graph. -/
theorem stationLaunchSeparated (c : Constants) {a l b R A B δ : ℝ}
    (ha : a < l) (hb : 0 < b) (hR : 0 < R) (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : 0 < δ)
    {T : Tangent} {K : StationWaveColumns} (hT : StationWaveFrame b R T)
    (hO : StationWaveOffTime b (l-a) A δ K) (hS : StationWaveSigned B K)
    (P : Label → ModeIndex → ℝ → Lp ℝ 2 (volume : Measure ℝ))
    (hP : ∀ w m, Continuous (P w m))
    (hTest : ∀ (w : Label) (i : ModeIndex × ℤ) (x : Lp ℂ 2 (volume : Measure ℝ)),
      (⟪stationWaveTest c T w,K i x⟫_ℂ).im +
        (⟪stationWaveTest c T w,K (i.1,-i.2) (stationWaveConj x)⟫_ℂ).im =
      (⟪stationWaveCoeff ha (P w) i,x⟫_ℂ).re)
    {ι : Type} [Fintype ι] (Y : ι → Function3) (hY : ∀ i, ContDiff ℝ ∞ (Y i)) :
    ∀ ε > (0:ℝ), ∃ Q > (0:ℝ), ∀ {g f : Amp}, Amplitude g → Amplitude f →
      ∀ U : ι → ℝ → Lp ℝ 2 (volume : Measure ℝ),
        (∀ i, ContDiff ℝ 8 (U i)) → (∀ i, tsupport (U i) ⊆ Ioo a l) →
        (∀ i, ∀ j ≤ 8, (∫ t : ℝ, ‖iteratedDeriv j (U i) t‖^2) ≤ Q) →
        (∀ w : Label, HasSum (fun m => ∑ i, stationOddColumn Barriers.modes (Y i) m *
          (∫ s in a..l, ⟪P w m s,U i s⟫_ℝ))
          (2 * (pairAmp (amplitude c.hbar w) (g-f)).im)) → StationLaunchGraph c ε g f := by
  let v (i : ι) := stationOddColumn Barriers.modes (Y i)
  let W (m : ModeIndex) := ∑ i, (v i m)^2
  have hW (m : ModeIndex) : 0 ≤ W m := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hColumn (i : ι) : Summable (fun m => (v i m)^2) := by
    simpa only [v,Polynomial.eval_one,one_mul,pow_two] using
      (stationOddColumn_gram 1 (hY i).continuous (hY i)).summable
  have hWSum : Summable W :=
    (hasSum_sum (s := Finset.univ) (fun i _ => (hColumn i).hasSum)).summable
  let n : ℝ := Fintype.card ι
  have hn : 0 ≤ n := Nat.cast_nonneg _
  let M := 1 + n * (∑' m, W m)
  have hM : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hn (tsum_nonneg hW))
  intro ε hε
  obtain ⟨q,hq,hMoment⟩ := stationLaunchMoment c ha hb hR hA hB hδ hT hO hS P hP hTest ε hε
  let Q := q/M
  have hQ : 0 < Q := div_pos hq hM
  refine ⟨Q,hQ,?_⟩
  intro g f hg hf U hU hSupport hBound hRead
  let h (m : ModeIndex) (t : ℝ) := ∑ i, v i m • U i t
  have hh (m : ModeIndex) : ContDiff ℝ 8 (h m) :=
    ContDiff.sum fun i _ => (hU i).const_smul (v i m)
  have hSupp (m : ModeIndex) : tsupport (h m) ⊆ Ioo a l := by
    have hSub : Function.support (h m) ⊆ ⋃ i, tsupport (U i) := by
      intro t ht
      by_contra hOutside
      apply ht
      exact Finset.sum_eq_zero fun i _ => by
        rw [image_eq_zero_of_notMem_tsupport (fun hi => hOutside (mem_iUnion.mpr ⟨i,hi⟩)),smul_zero]
    exact (closure_minimal hSub (isClosed_iUnion_of_finite fun _ => isClosed_tsupport _)).trans
      (iUnion_subset hSupport)
  refine hMoment hg hf h hh hSupp ?_ ?_
  · intro j hj F
    have hOrder : (↑j : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hj
    let d (i : ι) := iteratedDeriv j (U i)
    have hJet (m : ModeIndex) (t : ℝ) : iteratedDeriv j (h m) t = ∑ i, v i m • d i t := by
      calc
        _ = ∑ i, iteratedDeriv j (fun s => v i m • U i s) t :=
          iteratedDeriv_fun_sum (fun i _ => (((hU i).of_le hOrder).const_smul _).contDiffAt)
        _ = _ := by simp only [d,iteratedDeriv_fun_const_smul_field]
    have hDJets (i : ι) (k : ℕ) : tsupport (iteratedDeriv k (U i)) ⊆ Ioo a l := by
      induction k with
      | zero => simpa only [iteratedDeriv_zero] using hSupport i
      | succ k ih =>
        rw [iteratedDeriv_succ]
        exact tsupport_deriv_subset.trans ih
    have hInt (i : ι) : Integrable (fun t => ‖d i t‖^2) := by
      have hSup : tsupport (fun t => ‖d i t‖^2) ⊆ Icc a l :=
        ((tsupport_comp_subset (g := fun x : Lp ℝ 2 (volume : Measure ℝ) => ‖x‖^2)
          (by simp) (d i)).trans (hDJets i j)).trans Ioo_subset_Icc_self
      exact (((hU i).continuous_iteratedDeriv j hOrder).norm.pow 2).integrable_of_hasCompactSupport
        (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hSup)
    have hPoint (m : ModeIndex) (t : ℝ) : ‖iteratedDeriv j (h m) t‖^2 ≤ W m * ∑ i, ‖d i t‖^2 := by
      rw [hJet]
      calc
        _ ≤ (∑ i, |v i m| * ‖d i t‖)^2 := by
          apply pow_le_pow_left₀ (norm_nonneg _)
          simpa only [norm_smul,Real.norm_eq_abs] using
            (norm_sum_le Finset.univ fun i => v i m • d i t)
        _ ≤ _ := by
          simpa only [W,sq_abs] using
            (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |v i m|) (fun i => ‖d i t‖))
    have hEnergy (m : ModeIndex) : (∫ t : ℝ, ‖iteratedDeriv j (h m) t‖^2) ≤ W m * (n*Q) := by
      calc
        _ ≤ ∫ t : ℝ, W m * ∑ i, ‖d i t‖^2 :=
          integral_mono_of_nonneg (ae_of_all _ fun t => sq_nonneg _)
            ((integrable_finsetSum _ fun i _ => hInt i).const_mul _) (ae_of_all _ (hPoint m))
        _ = W m * ∑ i, ∫ t : ℝ, ‖d i t‖^2 := by
          rw [integral_const_mul,integral_finsetSum _ (fun i _ => hInt i)]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hBound i j hj) |>.trans_eq
            (by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,n])) (hW m)
    have hF (m : ModeIndex) : 0 ≤ F m :=
      div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by positivity)
    have hDom (m : ModeIndex) : F m ≤ W m * (n*Q) :=
      (div_le_self (integral_nonneg fun _ => sq_nonneg _)
        (le_add_of_nonneg_right (Nat.cast_nonneg _))).trans (hEnergy m)
    have hMajor := hWSum.mul_right (n*Q)
    have hFSum := Summable.of_nonneg_of_le hF hDom hMajor
    refine ⟨hFSum,?_⟩
    calc
      _ ≤ ∑' m, W m * (n*Q) := hFSum.tsum_le_tsum hDom hMajor
      _ = (∑' m, W m) * (n*Q) := tsum_mul_right
      _ = (n * (∑' m, W m)) * Q := by ring
      _ ≤ M * Q := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hQ.le
      _ = q := mul_div_cancel₀ q hM.ne'
  · intro w
    refine (hRead w).congr_fun (fun m => ?_)
    change (∫ s in a..l, ⟪P w m s,h m s⟫_ℝ) =
      ∑ i, v i m * (∫ s in a..l, ⟪P w m s,U i s⟫_ℝ)
    simp only [h,inner_sum,real_inner_smul_right]
    rw [intervalIntegral.integral_finsetSum]
    · simp only [intervalIntegral.integral_const_mul]
    · intro i _
      exact (continuous_const.mul ((hP w m).inner (hU i).continuous)).intervalIntegrable _ _

end QG.Scalar.Measurements.Stations
