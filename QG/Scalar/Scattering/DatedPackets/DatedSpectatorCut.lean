import QG.Scalar.Scattering.Clustering.FastShiftChannels
import QG.Scalar.Fields.Occupation.FockSector
import QG.Scalar.Fields.Returns.Laws.RareFilterGraph

/-! Annular localization of the tensor spectator in the count-three column. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields
open private spinTensorCount from QG.Scalar.Scattering.PairComparison.PairShiftProject
open private fastShift_unique_tensor from QG.Scalar.Scattering.Clustering.FastShiftChannels
open private fockSectorCoordinates from QG.Scalar.Scattering.Radial.FockRadialAssembly
open private wave_sub_ae from QG.Scalar.Fields.Returns.Laws.RareFilterGraph

variable {c : Constants}

private def datedSpectatorBand (r R : ℝ) (s : Spins 3) : Set (Shell 3) :=
  {k | ∀ j, s j ≠ sc → ‖k j‖ ∈ Set.Icc r R}

private theorem datedSpectatorBand_measurable (r R : ℝ) (s : Spins 3) :
    MeasurableSet (datedSpectatorBand r R s) := by
  have hSet : datedSpectatorBand r R s =
      ⋂ j : {i : Fin 3 // s i ≠ sc}, (fun k : Shell 3 => ‖k j.val‖) ⁻¹' Set.Icc r R := by
    ext k
    simp [datedSpectatorBand]
  rw [hSet]
  exact MeasurableSet.iInter fun j => measurableSet_Icc.preimage (measurable_pi_apply j.val).norm

private theorem datedSpectatorBand_update (r R : ℝ) (s : Spins 3) (j : Fin 3) (a d : Axis) :
    datedSpectatorBand r R (Function.update s j (tt a d)) =
      datedSpectatorBand r R (Function.update s j (tt 0 0)) := by
  have h (i : Fin 3) : Function.update s j (tt a d) i ≠ sc ↔
      Function.update s j (tt 0 0) i ≠ sc := by
    by_cases hi : i = j
    · subst i
      simp [tt, sc]
    · rw [Function.update_of_ne hi, Function.update_of_ne hi]
  ext k
  simp only [datedSpectatorBand, Set.mem_ofPred_eq, h]

private def datedSpectatorSector (r R : ℝ) (f : Sector 3) : Sector 3 :=
  fun k s => if k ∈ datedSpectatorBand r R s then f k s else 0

private theorem datedSpectatorSector_valid (r R : ℝ) {f : Sector 3} (hf : SymmetricSector f) :
    SymmetricSector (datedSpectatorSector r R f) := by
  refine ⟨fun s => ?_, fun σ => ?_, ?_⟩
  · exact (hf.1 s).indicator (datedSpectatorBand_measurable r R s).nullMeasurableSet
  · filter_upwards [hf.2.1 σ] with k hk s
    have hPerm : (k ∘ σ) ∈ datedSpectatorBand r R (s ∘ σ) ↔ k ∈ datedSpectatorBand r R s := by
      change (∀ j, s (σ j) ≠ sc → ‖k (σ j)‖ ∈ Set.Icc r R) ↔ _
      constructor
      · intro h j hj
        simpa only [Equiv.apply_symm_apply] using
          h (σ.symm j) (by simpa only [Equiv.apply_symm_apply] using hj)
      · exact fun h j => h (σ j)
    simp only [datedSpectatorSector, hPerm, hk s]
  · filter_upwards [hf.2.2] with k hk s j
    by_cases hb : k ∈ datedSpectatorBand r R (Function.update s j (tt 0 0))
    · simpa only [Screen, datedSpectatorSector, datedSpectatorBand_update, ite_eq_left hb] using hk s j
    · simp only [Screen, datedSpectatorSector, datedSpectatorBand_update, ite_eq_right hb,
        Finset.sum_const_zero, mul_zero, and_self, implies_true]

/-- Keep the count-three entries whose tensor momenta all lie in the annulus. -/
def datedSpectatorCut (x : Realized c) (r R : ℝ) (u : x.H.E) : x.H.E :=
  (single_sector (fockSectorCoordinates x.F) (datedSpectatorSector_valid r R (x.F.valid 3 u))).choose

private theorem datedSpectatorCut_spec (x : Realized c) (r R : ℝ) (u : x.H.E) :
    (x.F.wave 3 (datedSpectatorCut x r R u) =ᵐ[volume] datedSpectatorSector r R (x.F.wave 3 u)) ∧
      ∀ n, n ≠ 3 → x.F.wave n (datedSpectatorCut x r R u) =ᵐ[volume] 0 :=
  (single_sector (fockSectorCoordinates x.F) (datedSpectatorSector_valid r R (x.F.valid 3 u))).choose_spec

theorem datedSpectatorCut_wave (x : Realized c) (r R : ℝ) (u : x.H.E) :
    ∀ᵐ k ∂volume, ∀ s, x.F.wave 3 (datedSpectatorCut x r R u) k s =
      if (∀ j, s j ≠ sc → ‖k j‖ ∈ Set.Icc r R) then x.F.wave 3 u k s else 0 := by
  filter_upwards [(datedSpectatorCut_spec x r R u).1] with k hk s
  rw [hk]
  by_cases hb : ∀ j, s j ≠ sc → ‖k j‖ ∈ Set.Icc r R
  · have hBand : k ∈ datedSpectatorBand r R s := hb
    simp only [datedSpectatorSector, ite_eq_left hBand, ite_eq_left hb]
  · have hBand : k ∉ datedSpectatorBand r R s := hb
    simp only [datedSpectatorSector, ite_eq_right hBand, ite_eq_right hb]

theorem datedSpectatorCut_sharp (x : Realized c) (r R : ℝ) (u : x.H.E) :
    x.F.number.P {3} (datedSpectatorCut x r R u) = datedSpectatorCut x r R u := by
  apply wave_extensionality x.F
  intro n
  have hc := x.F.count {3} (measurableSet_singleton _) n (datedSpectatorCut x r R u)
  by_cases hn : n = 3
  · subst n
    filter_upwards [hc] with k hk
    simpa only [Nat.cast_ofNat, Set.mem_singleton_iff, ite_true] using hk
  · have hn' : (n : ℝ) ≠ 3 := by exact_mod_cast hn
    filter_upwards [hc, (datedSpectatorCut_spec x r R u).2 n hn] with k hk hzero
    simp only [hk, hzero, Set.mem_singleton_iff, ite_eq_right hn', Pi.zero_apply]

/-- The complementary count-three column stays on the original energy
sublevel. In the one-tensor channel its tensor momentum is outside the annulus. -/
theorem datedSpectatorCut_outside (x : Realized c) (r R : ℝ) {e : ℝ} {u : x.H.E}
    (hu : x.F.number.P {3} u = u) (he : boundedEnergy x e u)
    (hs : ∀ᵐ k ∂volume, ∀ s, x.F.wave 3 u k s ≠ 0 → spinTensorCount s = 1) :
    let v := u - datedSpectatorCut x r R u
    x.F.number.P {3} v = v ∧ boundedEnergy x e v ∧ ‖v‖ ≤ ‖u‖ ∧ fastTwoScalars x v = v ∧
      ∀ᵐ k ∂volume, ∀ s, x.F.wave 3 v k s ≠ 0 →
        ∀ j, s j ≠ sc → ‖k j‖ ∉ Set.Icc r R := by
  intro v
  have hCount : x.F.number.P {3} v = v := by
    dsimp only [v]
    rw [map_sub, hu, datedSpectatorCut_sharp]
  have hWave : ∀ᵐ k ∂volume, ∀ s, x.F.wave 3 v k s =
      if k ∈ datedSpectatorBand r R s then 0 else x.F.wave 3 u k s := by
    filter_upwards [wave_sub_ae (fockSectorCoordinates x.F) 3 u (datedSpectatorCut x r R u),
      datedSpectatorCut_wave x r R u] with k hd hc s
    have hDiff : x.F.wave 3 v k s = x.F.wave 3 u k s - x.F.wave 3 (datedSpectatorCut x r R u) k s :=
      congrFun hd s
    rw [hDiff, hc s]
    by_cases hb : k ∈ datedSpectatorBand r R s
    · simp only [ite_eq_left hb, ite_eq_left (show ∀ j, s j ≠ sc → ‖k j‖ ∈ Set.Icc r R from hb),
        sub_self]
    · simp only [ite_eq_right hb, ite_eq_right (show ¬ ∀ j, s j ≠ sc → ‖k j‖ ∈ Set.Icc r R from hb),
        sub_zero]
  have hSupport : ∀ᵐ k ∂volume, ∀ s, x.F.wave 3 v k s ≠ 0 →
      spinTensorCount s = 1 ∧ k ∉ datedSpectatorBand r R s := by
    filter_upwards [hWave, hs] with k hw hspin s hne
    have hb : k ∉ datedSpectatorBand r R s := fun hb => hne (by rw [hw s, ite_eq_left hb])
    exact ⟨hspin s (by simpa only [hw s, ite_eq_right hb] using hne), hb⟩
  refine ⟨hCount, ?_, ?_, ?_, ?_⟩
  · apply (boundedEnergy_iff e v).mpr
    intro n
    by_cases hn : n = 3
    · subst n
      filter_upwards [hWave, (boundedEnergy_iff e u).mp he 3] with k hw hk hHigh
      funext s
      rw [hw s, hk hHigh]
      split_ifs <;> rfl
    · exact (fastSharp_other hCount hn).mono fun _ h _ => h
  · have hNorm (w : x.H.E) (hw : x.F.number.P {3} w = w) :
        ‖w‖ ^ 2 = ∫ k, ∑ s, ‖x.F.wave 3 w k s‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), sector_only_pairing (fockSectorCoordinates x.F)
        (fun _ hn => fastSharp_other hw hn)]
      exact sectorInner_diag_re _
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hNorm v hCount, hNorm u hu]
    refine integral_mono_ae
      (integrable_finsetSum _ fun s _ => ((x.F.valid 3 v).1 s).integrable_norm_pow (by decide))
      (integrable_finsetSum _ fun s _ => ((x.F.valid 3 u).1 s).integrable_norm_pow (by decide)) ?_
    filter_upwards [hWave] with k hk
    refine Finset.sum_le_sum fun s _ => ?_
    rw [hk s]
    split_ifs <;> simp
  · apply wave_extensionality x.F
    intro n
    by_cases hn : n = 3
    · subst n
      filter_upwards [fastTwoScalars_wave x 3 v, hSupport] with k hk hS
      rw [hk]
      funext s
      by_cases hzero : x.F.wave 3 v k s = 0
      · simp [hzero]
      · have hsp : spinTensorCount s + 2 = 3 := by rw [(hS s hzero).1]
        rw [ite_eq_left hsp]
    · filter_upwards [fastTwoScalars_wave x n v, fastSharp_other hCount hn] with k hk hzero
      rw [hk, hzero]
      funext s
      simp
  · filter_upwards [hSupport] with k hk s hn j hj hIn
    obtain ⟨hspin, hb⟩ := hk s hn
    have hsp : spinTensorCount s + 2 = 3 := by rw [hspin]
    apply hb
    intro l hl
    rwa [← fastShift_unique_tensor hsp hj hl]

end QG.Scalar.Scattering
