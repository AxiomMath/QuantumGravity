import QG.Scalar.Measurements.NullFaces.Operators.FaceModeSpace
import QG.Scalar.Measurements.NullFaces.Operators.FaceModeExhaustion

/-! The incident finite-rank cutoff from the unused and free-energy tails. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Recognition QG.Witness QG.Scalar.Integration QG.Boson QG.Canonical.Null

variable {H : Hilbert} {hbar : ℝ} {R a : ℝ} {F : Fock H hbar}

/-- The remaining bandwise chart identifies the surviving waves after the
high and exhausted unused events are removed. The retained one-body
amplitudes have a strictly positive lower energy threshold. -/
structure FaceBandwiseModeChart (F : Fock H hbar) (R a : ℝ) where
  unused : FaceModeExhaustion H
  retainedSize : ℕ
  retained : Fin retainedSize → Amp
  valid : ∀ i, Amplitude (retained i)
  bandFloor : ∀ i, ∀ᵐ k ∂volume, hbar * ‖k‖ ≤ a → retained i k = 0
  survivingWaves : ∀ (v : H.E) (n : ℕ), ∃ c : (Fin n → Fin retainedSize) → ℂ,
    F.wave n ((1 - faceMomentumOccupation F R 1) ((1 - unused.wholeOccupation) v)) =ᵐ[volume]
      ∑ τ, c τ • productSector (retained ∘ τ)

private theorem faceMomentumOccupation_keep_wave (F : Fock H hbar) (a q : ℝ)
    (n : ℕ) (v : H.E) :
    ∀ᵐ k ∂volume, F.wave n ((1 - faceMomentumOccupation F a q) v) k =
      if q ≤ (faceMomentumCount hbar a).value n k then 0 else F.wave n v k := by
  let T := faceMomentumOccupation F a q
  have hAdd := (faceFockSectors F).wave_add n (T v) ((1 - T) v)
  have hSplit : T v + (1 - T) v = v := by
    rw [sub_apply, one_apply_eq_self]
    abel
  rw [hSplit] at hAdd
  filter_upwards [hAdd, faceMomentumOccupation_wave F a q n v] with k hs ht
  change F.wave n v k = F.wave n (T v) k + F.wave n ((1 - T) v) k at hs
  change F.wave n (T v) k = _ at ht
  rw [ht] at hs
  by_cases h : q ≤ (faceMomentumCount hbar a).value n k
  · rw [ite_eq_left h] at hs ⊢
    exact add_left_cancel (hs.symm.trans (add_zero _).symm)
  · rw [ite_eq_right h, zero_add] at hs
    rw [ite_eq_right h]
    exact hs.symm

private theorem faceChart_cap_wave (M : FaceBandwiseModeChart F R a) (N n : ℕ)
    (u : H.E) {c : (Fin n → Fin M.retainedSize) → ℂ}
    (hExpansion : F.wave n u =ᵐ[volume] ∑ τ, c τ • productSector (M.retained ∘ τ)) :
    F.wave n ((1 - faceMomentumOccupation F a (N + 1 : ℕ)) u) =ᵐ[volume]
      if n ≤ N then ∑ τ, c τ • productSector (M.retained ∘ τ) else 0 := by
  have hBand : ∀ᵐ k ∂(volume : Measure (Shell n)), ∀ j : Fin n, ∀ t : Fin M.retainedSize,
      hbar * ‖k j‖ ≤ a → M.retained t (k j) = 0 := by
    refine ae_all_iff.mpr fun j => ?_
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure Space3)) j).ae
      (ae_all_iff.mpr M.bandFloor)
  filter_upwards [hBand, hExpansion,
    faceMomentumOccupation_keep_wave F a (N + 1 : ℕ) n u] with k hb hx hk
  rw [hk, hx]
  by_cases h : ∀ j : Fin n, a < hbar * ‖k j‖
  · have hCount : (faceMomentumCount hbar a).value n k = (n : ℝ) := by
      simp [faceMomentumCount, h]
    rw [hCount]
    by_cases hn : n ≤ N
    · have hq : ¬ ((N + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (show ¬ N + 1 ≤ n by omega)
      rw [ite_eq_right hq, ite_eq_left hn]
    · have hq : ((N + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.lt_of_not_ge hn)
      rw [ite_eq_left hq, ite_eq_right hn]
      rfl
  · push Not at h
    obtain ⟨j, hj⟩ := h
    have hProd (τ : Fin n → Fin M.retainedSize) :
        productSector (M.retained ∘ τ) k = 0 := by
      funext i
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      change M.retained (τ j) (k j) (i j) = 0
      rw [hb j (τ j) hj]
      rfl
    have hSum : (∑ τ, c τ • productSector (M.retained ∘ τ)) k = 0 := by
      simp only [Finset.sum_apply, Pi.smul_apply, hProd, smul_zero, Finset.sum_const_zero]
    split_ifs <;> first | rfl | (rw [hSum] <;> rfl)

private theorem faceChart_cap_mem (M : FaceBandwiseModeChart F R a) (N : ℕ) (v : H.E) :
    (1 - faceMomentumOccupation F a (N + 1 : ℕ))
      ((1 - faceMomentumOccupation F R 1) ((1 - M.unused.wholeOccupation) v)) ∈
        faceFockModeSpace F M.retained N := by
  let u := (1 - faceMomentumOccupation F R 1) ((1 - M.unused.wholeOccupation) v)
  apply faceFockModeSpace_of_waves F M.retained M.valid N ((1 - faceMomentumOccupation F a
    (N + 1 : ℕ)) u)
  · intro n hn
    obtain ⟨c, hc⟩ := M.survivingWaves v n
    exact ⟨c, by simpa only [ite_eq_left hn] using faceChart_cap_wave M N n u hc⟩
  · intro n hn
    obtain ⟨c, hc⟩ := M.survivingWaves v n
    simpa only [ite_eq_right (not_le_of_gt hn)] using faceChart_cap_wave M N n u hc

private theorem faceMode_complement_norm (T : Op H) (hT : IsStarProjection T) (v : H.E) :
    ‖(1 - T) v‖ ≤ ‖v‖ := by
  simpa only [one_mul] using (1 - T).le_of_opNorm_le (hT.one_sub.norm_le _) v

private theorem faceMode_tail_sq (K : Submodule ℂ H.E) [K.HasOrthogonalProjection]
    (A B C : Op H) (hB : IsStarProjection B) (hC : IsStarProjection C) (v : H.E)
    (hw : (1 - C) ((1 - B) ((1 - A) v)) ∈ K) :
    ‖(1 - K.starProjection) v‖ ^ 2 ≤ 3 * (‖A v‖ ^ 2 + ‖B v‖ ^ 2 + ‖C v‖ ^ 2) := by
  let w := (1 - C) ((1 - B) ((1 - A) v))
  have hDist : ‖(1 - K.starProjection) v‖ ≤ ‖v - w‖ := by
    rw [sub_apply, one_apply_eq_self, Submodule.starProjection_minimal]
    exact ciInf_le ⟨0, Set.forall_mem_range.mpr (fun _ => norm_nonneg _)⟩ (⟨w, hw⟩ : K)
  have hSplit : v - w = C v + ((1 - C) (B v) + (1 - C) ((1 - B) (A v))) := by
    simp only [w, sub_apply, one_apply_eq_self, map_sub]
    abel
  have hNorm : ‖v - w‖ ≤ ‖C v‖ + (‖B v‖ + ‖A v‖) := by
    rw [hSplit]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans
      (add_le_add (faceMode_complement_norm C hC _)
        ((faceMode_complement_norm C hC _).trans (faceMode_complement_norm B hB _)))))
  refine (pow_le_pow_left₀ (norm_nonneg _) (hDist.trans hNorm) 2).trans ?_
  nlinarith [sq_nonneg (‖A v‖ - ‖B v‖), sq_nonneg (‖A v‖ - ‖C v‖),
    sq_nonneg (‖B v‖ - ‖C v‖)]

/-- The three occupation tails control the complement of a fixed actual
finite-dimensional Fock subspace. The norms are taken on the original
state's columns. -/
theorem faceBandwiseMode_tail (M : FaceBandwiseModeChart F R a) (hh : 0 ≤ hbar)
    (hR : 0 < R) (ha : 0 < a) (N : ℕ) (ρ : State H) {E ε : ℝ}
    (hE : MeanBound ρ F.energy E) (hUnused : ∀ n, (ρ.read (M.unused.finiteOccupation n)).re ≤ ε) :
    let _ : FiniteDimensional ℂ (faceFockModeSpace F M.retained N) :=
      faceFockModeSpace_finite F M.retained N
    promisedStockEnergy ρ (1 - (faceFockModeSpace F M.retained N).starProjection) ≤
      3 * (ε + E / R + E / (a * (N + 1 : ℕ))) := by
  let K := faceFockModeSpace F M.retained N
  let A := M.unused.wholeOccupation
  let B := faceMomentumOccupation F R 1
  let C := faceMomentumOccupation F a (N + 1 : ℕ)
  let : FiniteDimensional ℂ K := faceFockModeSpace_finite F M.retained N
  let v := faceDensityVector ρ
  have hSum (T : Op H) : Summable (fun j => ‖T (ρ.vec j)‖ ^ 2) :=
    (idleSquare (amplify ℕ T v)).summable
  have hB : IsStarProjection B := faceMomentumOccupation_projection F R 1
  have hC : IsStarProjection C := faceMomentumOccupation_projection F a _
  have hBound : promisedStockEnergy ρ (1 - K.starProjection) ≤
      3 * (promisedStockEnergy ρ A + promisedStockEnergy ρ B + promisedStockEnergy ρ C) := by
    change _ ≤ 3 * ((∑' j, ‖A (ρ.vec j)‖ ^ 2) + (∑' j, ‖B (ρ.vec j)‖ ^ 2) +
      ∑' j, ‖C (ρ.vec j)‖ ^ 2)
    rw [← (hSum A).tsum_add (hSum B), ← ((hSum A).add (hSum B)).tsum_add (hSum C), ← tsum_mul_left]
    exact (hSum _).tsum_le_tsum
      (fun j => faceMode_tail_sq K A B C hB hC (ρ.vec j) (faceChart_cap_mem M N (ρ.vec j)))
      ((((hSum A).add (hSum B)).add (hSum C)).mul_left 3)
  refine hBound.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (M.unused.read_le ρ hUnused) ?_) ?_) (by norm_num))
  · simpa only [B, mul_one] using faceMomentumOccupation_mass F hh ρ hR zero_lt_one hE
  · exact faceMomentumOccupation_mass F hh ρ ha (by positivity) hE

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b C : ℝ} {z : Label} {D : QG.Canonical.Null.Diamond e b z}
  {H₀ : QG.ScalarModel.Null.Harmonics} {positive : Bool}

/-- Choose the high threshold before the bandwise chart, then choose the
particle cap on the fixed retained space before taking the scaling limit.
The finite-family bound is the input from the unused-swap theorem. -/
theorem faceInputTightness_of_modeExhaustion (w : Field x) (J : Inverse H₀ D positive C)
    (W : ℝ)
    (hUnused : ∀ R > (0 : ℝ), ∀ η > (0 : ℝ), ∃ a > (0 : ℝ),
      ∃ M : FaceBandwiseModeChart x.F R a, ∀ᶠ L : ℝ in atTop,
        ∀ ρ ∈ Promise w J L W, ∀ n, (ρ.read (M.unused.finiteOccupation n)).re ≤ η) :
    FaceInputTightness w J W := by
  intro τ hτ
  let η : ℝ := τ / 9
  have hη : 0 < η := by dsimp [η]; positivity
  let E : ℝ := c.hbar * W / b
  let R : ℝ := max 1 (E / η)
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hHigh : E / R ≤ η := by
    have h := (div_le_iff₀ hη).mp (le_max_right (1 : ℝ) (E / η))
    exact (div_le_iff₀ hR).mpr (by simpa only [mul_comm] using h)
  obtain ⟨a, ha, M, hM⟩ := hUnused R hR η hη
  obtain ⟨N, hN⟩ := exists_nat_gt (E / (a * η))
  have hCap : E / (a * (N + 1 : ℕ)) ≤ η := by
    have hQ : 0 < a * ((N + 1 : ℕ) : ℝ) := by positivity
    apply (div_le_iff₀ hQ).mpr
    calc
      E ≤ (N : ℝ) * (a * η) := ((div_lt_iff₀ (mul_pos ha hη)).mp hN).le
      _ ≤ ((N + 1 : ℕ) : ℝ) * (a * η) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ N) (mul_nonneg ha.le hη.le)
      _ = η * (a * (N + 1 : ℕ)) := by ring
  let K := faceFockModeSpace x.F M.retained N
  let : FiniteDimensional ℂ K := faceFockModeSpace_finite x.F M.retained N
  let o : K := ⟨x.F.o, faceFockModeSpace_vacuum x.F M.retained M.valid N⟩
  let : Nontrivial K := nontrivial_of_ne o 0 (by
    intro h
    have ho : x.F.o = 0 := congrArg Subtype.val h
    have hNorm := vacuum_unit x.F
    rw [ho, inner_zero_left] at hNorm
    exact zero_ne_one hNorm)
  obtain ⟨hn, I, hI⟩ := faceRegister_of_finite_subspace K
  refine ⟨_, hn, I, ?_⟩
  filter_upwards [hM] with L hL ρ hρ
  rw [hI]
  exact (faceBandwiseMode_tail (F := x.F) M c.quantum.le hR ha N ρ hρ.1 (hL ρ hρ)).trans
    (by dsimp [η] at hHigh hCap ⊢; linarith)

end QG.Scalar.Laboratory
