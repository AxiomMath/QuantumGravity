import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialInactiveCut
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSoftSymmetry

/-! The soft rounded trial has the exact free decision on the excluded
four-particle occupation, before the fibrewise placement. -/

noncomputable section
open Set MeasureTheory Polynomial QG.ScalarModel QG.Recognition QG.Spectral QG.Canonical

namespace QG.Scalar.Scattering

open private boundedSub from QG.Spectral.Continuous
open private trialSoft_active_sandwich from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSoftShell
open private coarseSpatialCut_measurable from QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseTrial

variable {c : Constants} (x : Realized c)
variable {W : RadialDelay.Windows} {a : ℝ} {m : ℕ} (A : CellRegion.Data x W a m)

private theorem active_commutes_charge {D : Set Four} (hD : MeasurableSet D) :
    Commute A.active (x.F.charge.P D) := by
  apply ContinuousLinearMap.ext
  intro v
  change A.active (x.F.charge.P D v) = x.F.charge.P D (A.active v)
  apply wave_extensionality x.F
  intro n
  filter_upwards [A.wave n (x.F.charge.P D v), A.wave n v,
    x.F.particles D hD n v, x.F.particles D hD n (A.active v)] with k h₁ h₂ h₃ h₄
  rw [h₁,h₄,h₂,h₃]
  split <;> split <;> simp_all

private theorem active_kills_fourOccupation :
    A.active * x.F.number.P {(4 : ℝ)} = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  change A.active (x.F.number.P {(4 : ℝ)} v) = 0
  apply wave_extensionality x.F
  intro n
  let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  have hzero : x.F.wave n 0 =ᵐ[volume] 0 := by
    simpa only [zero_smul, S] using S.wave_smul n 0 (0 : x.H.E)
  filter_upwards [A.wave n (x.F.number.P {(4 : ℝ)} v),
    x.F.count {(4 : ℝ)} (measurableSet_singleton _) n v, hzero]
    with k h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  by_cases hn : n = 4
  · subst n
    have he : k ∉ CellRegion.activeSet c W A.profiles a A.carrierStart m 4 := by
      rintro ⟨i,hi,h⟩
      have hcount : 5 ≤ 4 := h.2.2.1
      omega
    simp only [he, ite_false, Pi.zero_apply]
  · have hh : (n : ℝ) ∉ ({4} : Set ℝ) := by
      intro h
      apply hn
      have he : (n : ℝ) = 4 := h
      exact_mod_cast he
    simp only [hh, ite_false, ite_self, Pi.zero_apply]

/-- If the actual shell terms are supported on the active region and
preserve spatial momentum, the rounded trial fixes and kills exactly
the same four-occupation columns as the free boundary. -/
theorem coarseRoundedShellTrialCut_fourOccupation {ζ b : ℝ} {C : ℕ → Op x.H}
    (D : TrialShellBounds x.F.energy C (c.mass*a) ζ) (hb : 0 < b) (s : ℝ)
    (hActive : ∀ j, C j * A.active = C j)
    (hSpatial : ∀ j, Commute (C j) (coarseSpatialCut x b)) :
    coarseRoundedTrialCut x hb (D.compression_selfAdjoint (32*b)) s * x.F.number.P {(4 : ℝ)} =
      x.F.energy.P (Iio b) * x.F.number.P {(4 : ℝ)} := by
  let Q := 1 - A.active
  let N := x.F.number.P {(4 : ℝ)}
  have hQ : IsStarProjection Q :=
    (show IsStarProjection A.active from ⟨A.projection.2, A.projection.1⟩).one_sub
  have hE (E : Set ℝ) (hE : MeasurableSet E) : Commute Q (x.F.energy.P E) := by
    rw [x.F.totalEnergy E hE]
    exact (Commute.one_left _).sub_left (active_commutes_charge x A (measurable_fst hE))
  have hS : Commute Q (coarseSpatialCut x b) :=
    (Commute.one_left _).sub_left (active_commutes_charge x A (coarseSpatialCut_measurable b))
  have hP : Commute (x.F.energy.P (Iic (32*b))) (coarseSpatialCut x b) := by
    rw [x.F.totalEnergy _ measurableSet_Iic]
    exact projectionsCommute x.F.charge (measurable_fst measurableSet_Iic) (coarseSpatialCut_measurable b)
  have hCut : Commute (D.compression (32*b)) (coarseSpatialCut x b) :=
    D.compression_commutes _ hP hSpatial
  have hZero (j : ℕ) : C j * Q = 0 := by
    change C j * (1-A.active) = 0
    rw [mul_sub, mul_one, hActive j, sub_self]
  have hCQ : D.compression (32*b) * Q = 0 := by
    unfold TrialShellBounds.compression
    rw [Finset.sum_mul]
    apply Finset.sum_eq_zero
    intro j _
    let P := x.F.energy.P (Iic (32*b))
    have hQP : Commute Q P := hE _ measurableSet_Iic
    change P * C j * P * Q = 0
    rw [mul_assoc (P * C j), hQP.symm.eq, ← mul_assoc (P * C j) Q P,
      mul_assoc P (C j) Q, hZero, mul_zero, zero_mul]
  have hQN : Q * N = N := by
    change (1-A.active) * N = N
    rw [sub_mul, one_mul, active_kills_fourOccupation x A, sub_zero]
  have he := coarseRoundedTrialCut_on_inactive x hb (D.compression_selfAdjoint (32*b)) s
    Q hQ hCQ hE hS hCut
  have h := congrArg (· * N) he
  simpa only [mul_assoc, hQN] using h

/-- For the literal soft trial family the four-occupation identity
requires only spatial commutation of the compressed Wick rows. -/
theorem coarseRoundedSoftShellTrialCut_fourOccupation {M : RadialDelay.UpperMesh}
    (d : RadialDelay.Design c M) {a : ℝ} {m : ℕ} (A : CellRegion.Data x d.windows a m)
    (p : ℕ → ℝ[X]) (N : ℕ → Op x.H) {ζ b : ℝ}
    (D : TrialShellBounds x.F.energy
      (fun i => if m ≤ i then trialSoftShell x d A i (p i) (N i) else 0) (c.mass*a) ζ)
    (hb : 0 < b) (s : ℝ) (hN : ∀ i, IsSelfAdjoint (N i))
    (hSpace : ∀ i, Commute (N i) (coarseSpatialCut x b)) :
    coarseRoundedTrialCut x hb (D.compression_selfAdjoint (32*b)) s * x.F.number.P {(4 : ℝ)} =
      x.F.energy.P (Iio b) * x.F.number.P {(4 : ℝ)} := by
  apply coarseRoundedShellTrialCut_fourOccupation x A D hb s
  · intro i
    split_ifs with hi
    · let L := trialSoftMultiplier x d A.profiles a A.carrierStart i
      have hL := trialSoftMultiplier_selfAdjoint x d A.profiles A.a_pos A.carrierStart i
      have hAL : A.active * L = L := trialSoftMultiplier_active_support x d A hi
      exact (trialSaturatedSoftShell_support (p i) _ _ hAL
        (trialSoft_active_sandwich A.projection.1 hL hAL)).2
    · exact zero_mul _
  · intro i
    split_ifs
    · exact trialSoftShell_charge x d A i (p i) (hN i)
        (coarseSpatialCut_measurable b) (hSpace i)
    · exact Commute.zero_left _

private theorem freeCut_sub_freeCut {l u : ℝ} (hlu : l ≤ u) :
    x.F.energy.P (Iio u) - x.F.energy.P (Iio l) = x.F.energy.P (Ico l u) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [sub_apply, ← boundedInd _ (measurableSet_Iio (a := u)),
    ← boundedInd _ (measurableSet_Iio (a := l)), ← boundedInd _ (measurableSet_Ico (a := l) (b := u)),
    ← boundedSub _ (indBB measurableSet_Iio) (indBB measurableSet_Iio)]
  congr 2
  ext e
  by_cases hl : e < l
  · have hu : e < u := hl.trans_le hlu
    simp [ind, hl, hu, hl.not_ge]
  · by_cases hu : e < u
    · simp [ind, hl, hu, le_of_not_gt hl]
    · simp [ind, hl, hu]

/-- The actual adjacent rounded soft decisions restrict to the
half-open free cell on the entire four-occupation sector. -/
theorem coarseRoundedSoftShellCell_fourOccupation {M : RadialDelay.UpperMesh}
    (d : RadialDelay.Design c M) {a : ℝ} {m : ℕ} (A : CellRegion.Data x d.windows a m)
    (p : ℕ → ℝ[X]) (N : ℕ → Op x.H) {ζ l u : ℝ}
    (D : TrialShellBounds x.F.energy
      (fun i => if m ≤ i then trialSoftShell x d A i (p i) (N i) else 0) (c.mass*a) ζ)
    (hl : 0 < l) (hu : 0 < u) (hlu : l ≤ u) (s : ℝ) (hN : ∀ i, IsSelfAdjoint (N i))
    (hSpace : ∀ i B, MeasurableSet B → Commute (N i) (x.F.charge.P (Prod.snd ⁻¹' B))) :
    (coarseRoundedTrialCut x hu (D.compression_selfAdjoint (32*u)) s -
      coarseRoundedTrialCut x hl (D.compression_selfAdjoint (32*l)) s) * x.F.number.P {(4 : ℝ)} =
      x.F.energy.P (Ico l u) * x.F.number.P {(4 : ℝ)} := by
  have hC (b : ℝ) (hb : 0 < b) :=
    coarseRoundedSoftShellTrialCut_fourOccupation x d A p N D hb s hN
      (fun i => hSpace i {P : Space3 | ‖P‖ < b} (measurableSet_lt continuous_norm.measurable measurable_const))
  rw [sub_mul, hC u hu, hC l hl, ← sub_mul, freeCut_sub_freeCut x hlu]

end QG.Scalar.Scattering
