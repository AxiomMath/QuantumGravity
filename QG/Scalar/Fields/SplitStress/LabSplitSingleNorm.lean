import QG.Scalar.Fields.SplitStress.LabSplitSingleOperator
import QG.Boson.Scale

/-! Weighted operator-norm convergence of the ordinary one-leg kernels. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Removal

set_option autoImplicit false

variable {H : Hilbert}

/-- The stage and limit operators, with the same norm bound and their
coherent entries on the first inverse graph power. -/
def LabSplitSingleConvergence (S : Sectors H) (E : Spectrum H)
    (i : Component) (e : Bool) (F : ℕ → Space3 → ℂ) (G : Space3 → ℂ) (B : ℝ) : Prop :=
  ∃ (Tn : ℕ → Op H) (T : Op H), Tendsto Tn atTop (𝓝 T) ∧
    (∀ n, ‖Tn n‖ ≤ B) ∧ ‖T‖ ≤ B ∧
    (∀ n (f g : Amp), Amplitude f → Amplitude g → ∀ w,
      graphInverse E 1 w = S.expVec g →
      ⟪S.expVec f,Tn n w⟫_ℂ =
        (∫ k, F n k * (if e then conj (f k i) else g k i)) * Complex.exp (pairAmp f g)) ∧
    (∀ f g : Amp, Amplitude f → Amplitude g → ∀ w,
      graphInverse E 1 w = S.expVec g →
      ⟪S.expVec f,T w⟫_ℂ =
        (∫ k, G k * (if e then conj (f k i) else g k i)) * Complex.exp (pairAmp f g))

private theorem single_tendsto_of_scale (S : Sectors H) {h : ℝ} (hh : 0 < h)
    {E : Spectrum H} (hE : PowerScale S h E) :
    ∃ C > (0 : ℝ), ∀ (i : Component) (e : Bool) (B : ℝ)
      (F : ℕ → Space3 → ℂ) (G : Space3 → ℂ),
      (∀ n, MemLp (F n) 2 volume) → MemLp G 2 volume →
      ∀ (hFn : ∀ n, MemLp (fun k => (probeRemovalWeight 1 k : ℂ) * F n k) 2 volume)
        (hG : MemLp (fun k => (probeRemovalWeight 1 k : ℂ) * G k) 2 volume),
        Tendsto (fun n => (hFn n).toLp _) atTop (𝓝 (hG.toLp _)) →
        (∀ n, ‖(hFn n).toLp _‖ ≤ B) → ‖hG.toLp _‖ ≤ B →
        LabSplitSingleConvergence S E i e F G (C * B) := by
  obtain ⟨s, hs, hWaves⟩ := hE.inverse
  obtain ⟨C, hC, hLift⟩ :=
    labSplitSingle_operator S hh hs (graphInverse E) (graphInverse_self hE.nonnegative) hWaves
  refine ⟨C, hC, ?_⟩
  intro i e B F G hBareF hBareG hFn hG ht hBF hBG
  choose Tn hTn hEntry using fun n => hLift i e (hBareF n) (hFn n)
  obtain ⟨T, hT, hEntryG⟩ := hLift i e hBareG hG
  have hErr (n : ℕ) : ‖Tn n - T‖ ≤ C * ‖(hFn n).toLp _ - hG.toLp _‖ := by
    have hWeight : (fun k => (probeRemovalWeight 1 k : ℂ) * (F n - G) k) =
        (fun k => (probeRemovalWeight 1 k : ℂ) * F n k) -
          (fun k => (probeRemovalWeight 1 k : ℂ) * G k) := by
      funext k
      simp only [Pi.sub_apply, mul_sub]
    have hDiff : MemLp (fun k => (probeRemovalWeight 1 k : ℂ) * (F n - G) k) 2 volume := by
      rw [hWeight]
      exact (hFn n).sub hG
    obtain ⟨D, hD, hEntryD⟩ := hLift i e ((hBareF n).sub hBareG) hDiff
    have hOp : Tn n - T = D := by
      apply coherent_ext hh hE.nonnegative (hE.core zero_le_one)
      intro u v w hw
      let f := configuration u
      let g := configuration v
      have hf : Amplitude f := config_valid u
      have hg : Amplitude g := config_valid v
      let a (k : Space3) : ℂ := if e then conj (f k i) else g k i
      have ha : MemLp a 2 volume := by
        cases e
        · exact hg.1 i
        · exact (hf.1 i).star
      have hIntegral : (∫ k, (F n - G) k * a k) =
          (∫ k, F n k * a k) - (∫ k, G k * a k) := by
        simp only [Pi.sub_apply, sub_mul]
        exact integral_sub ((hBareF n).integrable_mul ha) (hBareG.integrable_mul ha)
      rw [sub_apply, inner_sub_right,
        hEntry n f g hf hg w hw, hEntryG f g hf hg w hw, hEntryD f g hf hg w hw]
      change (∫ k, F n k * a k) * Complex.exp (pairAmp f g) -
          (∫ k, G k * a k) * Complex.exp (pairAmp f g) =
        (∫ k, (F n - G) k * a k) * Complex.exp (pairAmp f g)
      rw [hIntegral, sub_mul]
    have hRepr : hDiff.toLp _ = (hFn n).toLp _ - hG.toLp _ :=
      (hDiff.toLp_congr ((hFn n).sub hG) (ae_of_all _ (congrFun hWeight))).trans
        (MemLp.toLp_sub (hFn n) hG)
    rw [hOp, ← hRepr]
    exact hD
  refine ⟨Tn, T, ?_, fun n => (hTn n).trans (mul_le_mul_of_nonneg_left (hBF n) hC.le),
    hT.trans (mul_le_mul_of_nonneg_left hBG hC.le), hEntry, hEntryG⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hd := (tendsto_iff_dist_tendsto_zero.mp ht).const_mul C
  have hBound : Tendsto (fun n => C * ‖(hFn n).toLp _ - hG.toLp _‖) atTop (𝓝 0) := by
    simpa only [dist_eq_norm, mul_zero] using hd
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_eq_norm _ _).trans_le (hErr n)) hBound

/-- A single constant works for the free and number-weighted joint energy
graphs. Weighted scalar L² convergence gives operator-norm convergence
while retaining the coherent entries for each stage and for the limit. -/
theorem labSplitSingle_tendsto (S : Sectors H) {h : ℝ} (hh : 0 < h) :
    ∃ C > (0 : ℝ), ∀ (E : Spectrum H), (E = (S.fock h).energy ∨ E = S.jointEnergy h 1) →
      ∀ (i : Component) (e : Bool) (B : ℝ), 0 ≤ B →
      ∀ (F : ℕ → Space3 → ℂ) (G : Space3 → ℂ),
        (∀ n, MemLp (F n) 2 volume) → MemLp G 2 volume →
        ∀ (hFn : ∀ n, MemLp (fun k => (probeRemovalWeight 1 k : ℂ) * F n k) 2 volume)
          (hG : MemLp (fun k => (probeRemovalWeight 1 k : ℂ) * G k) 2 volume),
          Tendsto (fun n => (hFn n).toLp _) atTop (𝓝 (hG.toLp _)) →
          (∀ n, ‖(hFn n).toLp _‖ ≤ B) → ‖hG.toLp _‖ ≤ B →
          LabSplitSingleConvergence S E i e F G (C * B) := by
  obtain ⟨Cf, hCf, hFree⟩ := single_tendsto_of_scale S hh (S.energyScale hh)
  obtain ⟨Cj, _, hJoint⟩ := single_tendsto_of_scale S hh (S.jointScale hh zero_le_one)
  refine ⟨max Cf Cj, hCf.trans_le (le_max_left _ _), ?_⟩
  intro E hE i e B hB F G hBareF hBareG hFn hG ht hBF hBG
  have hResult : ∃ D ≤ max Cf Cj, LabSplitSingleConvergence S E i e F G (D * B) := by
    rcases hE with rfl | rfl
    · exact ⟨Cf, le_max_left _ _, hFree i e B F G hBareF hBareG hFn hG ht hBF hBG⟩
    · exact ⟨Cj, le_max_right _ _, hJoint i e B F G hBareF hBareG hFn hG ht hBF hBG⟩
  obtain ⟨D, hD, Tn, T, hlim, hTn, hT, hEntry, hEntryG⟩ := hResult
  have hPrice := mul_le_mul_of_nonneg_right hD hB
  exact ⟨Tn, T, hlim, fun n => (hTn n).trans hPrice, hT.trans hPrice, hEntry, hEntryG⟩

end QG.Scalar.Fields
