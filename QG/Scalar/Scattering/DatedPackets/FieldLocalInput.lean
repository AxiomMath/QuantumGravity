import QG.Scalar.Scattering.DatedPackets.FieldJoin
import QG.Scalar.Scattering.DatedPackets.FieldJoinWave
import QG.Scalar.Scattering.DatedPackets.FieldLocalRow
import QG.Scalar.Scattering.Products.FieldRemove
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicSectorSum

/-! Local input translations and the finite-count physical removal estimates. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields

open private countSpatial countSpatial_wave countSpatial_continuous countSpatial_cis_mul
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountSpatial
open private countOuterRow from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact
open private regularSector_mass_nonneg from QG.Scalar.Fields.Energy.Traces.RegularSpatialPairCarrier
open private wickVertexDyadic_finset_sectorMass
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicSectorSum
open private orderedCount_wave orderedCount_wave_other from QG.Scalar.Scattering.Products.OrderedPower
open private orderedSplit_adjoint_count from QG.Scalar.Scattering.DatedPackets.FieldJoin
open private fieldJoinAppend fieldJoinAppend_preserving from QG.Scalar.Scattering.DatedPackets.FieldJoinWave

variable {H : Hilbert} (S : Sectors H)

/-- Spatially translate the input so that removal at the origin tests the mode at `b`. -/
def fieldLocalInput (ħ : ℝ) (b : Space3) : Unitary H H :=
  countSpatial S ħ (-b)

private theorem fieldLocalInput_count {ħ : ℝ} (hħ : ħ ≠ 0) (b : Space3) (n : ℕ) (u : H.E) :
    orderedCount S n (fieldLocalInput S ħ b u) =
      fieldLocalInput S ħ b (orderedCount S n u) := by
  unfold fieldLocalInput
  apply S.ext
  intro m
  filter_upwards [orderedCount_wave S n m (countSpatial S ħ (-b) u),
    orderedCount_wave S n m u, countSpatial_wave S hħ (-b) m u,
    countSpatial_wave S hħ (-b) m (orderedCount S n u)] with k h₁ h₂ h₃ h₄
  rw [h₁, h₄, h₃, h₂]
  split <;> simp

/-- Local input translation preserves every finite count prefix. -/
theorem fieldLocalInput_low {ħ : ℝ} (hħ : ħ ≠ 0) (b : Space3) {R : ℕ} {u : H.E}
    (hu : u ∈ orderedLow S R) : fieldLocalInput S ħ b u ∈ orderedLow S R := by
  intro n hn
  rw [fieldLocalInput_count S hħ, hu n hn, map_zero]

private theorem fieldLocalInput_symmetrize {ħ : ℝ} (hħ : ħ ≠ 0)
    (b : Space3) (i j : ℕ) (u v : H.E) :
    ∀ᵐ k ∂volume,
      symmetrize (addSlot (S.wave i (fieldLocalInput S ħ b u))
        (S.wave j (fieldLocalInput S ħ b v))) k =
      cis (⟪∑ l, k l, -b⟫_ℝ) • symmetrize (addSlot (S.wave i u) (S.wave j v)) k := by
  let U := addSlot (S.wave i (fieldLocalInput S ħ b u)) (S.wave j (fieldLocalInput S ħ b v))
  let V := addSlot (S.wave i u) (S.wave j v)
  let e := fieldJoinAppend i j
  have he := (fieldJoinAppend_preserving i j).symm e
  have hAppend : ∀ᵐ k ∂volume, U k = cis (⟪∑ l, k l, -b⟫_ℝ) • V k := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst.comp he.quasiMeasurePreserving).ae
        (countSpatial_wave S hħ (-b) i u),
      (Measure.quasiMeasurePreserving_snd.comp he.quasiMeasurePreserving).ae
        (countSpatial_wave S hħ (-b) j v)] with k hu hv
    change S.wave i (fieldLocalInput S ħ b u) (k ∘ Fin.castAdd j) =
      cis (⟪∑ l, k (Fin.castAdd j l), -b⟫_ℝ) • S.wave i u (k ∘ Fin.castAdd j) at hu
    change S.wave j (fieldLocalInput S ħ b v) (k ∘ Fin.natAdd i) =
      cis (⟪∑ l, k (Fin.natAdd i l), -b⟫_ℝ) • S.wave j v (k ∘ Fin.natAdd i) at hv
    funext spin
    simp only [U, V, addSlot, ← Function.comp_def, hu, hv, Pi.smul_apply, smul_eq_mul,
      Fin.sum_univ_add, inner_add_left, countSpatial_cis_mul]
    ring
  have hPerm (σ : Equiv.Perm (Fin (i+j))) : ∀ᵐ k ∂volume,
      U (k ∘ σ) = cis (⟪∑ l, k l, -b⟫_ℝ) • V (k ∘ σ) := by
    filter_upwards [(Boson.shell_perm_preserving σ).quasiMeasurePreserving.ae hAppend] with k hk
    change U (k ∘ σ) = cis (⟪∑ l, k (σ l), -b⟫_ℝ) • V (k ∘ σ) at hk
    rwa [Equiv.sum_comp σ k] at hk
  filter_upwards [ae_all_iff.mpr hPerm] with k hk
  change symmetrize U k = cis (⟪∑ l, k l, -b⟫_ℝ) • symmetrize V k
  funext spin
  simp only [symmetrize, hk, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]

private theorem fieldLocalInput_splitAdjoint {ħ : ℝ} (hħ : ħ ≠ 0)
    (b : Space3) (i j : ℕ) (u v : H.E) :
    fieldLocalInput S ħ b ((orderedSplit S i j).adjoint (orderedPure u v)) =
      (orderedSplit S i j).adjoint
        (orderedPure (fieldLocalInput S ħ b u) (fieldLocalInput S ħ b v)) := by
  let w := (orderedSplit S i j).adjoint (orderedPure u v)
  let z := (orderedSplit S i j).adjoint
    (orderedPure (fieldLocalInput S ħ b u) (fieldLocalInput S ħ b v))
  apply S.ext
  intro n
  change S.wave n (fieldLocalInput S ħ b w) =ᵐ[volume] S.wave n z
  by_cases hn : n = i+j
  · subst n
    filter_upwards [countSpatial_wave S hħ (-b) (i+j) w, orderedSplit_adjoint_wave S i j u v,
      orderedSplit_adjoint_wave S i j (fieldLocalInput S ħ b u) (fieldLocalInput S ħ b v),
      fieldLocalInput_symmetrize S hħ b i j u v] with k h₁ h₂ h₃ h₄
    rw [show S.wave (i+j) (fieldLocalInput S ħ b w) k = _ from h₁,
      show S.wave (i+j) w k = _ from h₂, show S.wave (i+j) z k = _ from h₃]
    simp only [Pi.smul_apply] at h₄ ⊢
    rw [h₄, smul_comm]
  · have hw := orderedCount_wave_other S hn w
    have hz := orderedCount_wave_other S hn z
    rw [show orderedCount S (i+j) w = w from orderedSplit_adjoint_count S i j _] at hw
    rw [show orderedCount S (i+j) z = z from orderedSplit_adjoint_count S i j _] at hz
    filter_upwards [countSpatial_wave S hħ (-b) n w, hw, hz] with k h₁ h₂ h₃
    rw [show S.wave n (fieldLocalInput S ħ b w) k = _ from h₁,
      show S.wave n w k = 0 from h₂, show S.wave n z k = 0 from h₃, smul_zero]

/-- A common spatial input translation commutes with the finite Bose join
on every pair of input vectors. -/
theorem fieldLocalInput_join {ħ : ℝ} (hħ : ħ ≠ 0) (b : Space3) (r s : ℕ) (u v : H.E) :
    fieldLocalInput S ħ b (fieldJoin S r s (orderedPure u v)) =
      fieldJoin S r s (orderedPure (fieldLocalInput S ħ b u) (fieldLocalInput S ħ b v)) := by
  simp only [fieldJoin, sum_apply, map_sum, fieldLocalInput_splitAdjoint S hħ]

private theorem fieldLocalInput_row_norm {ħ : ℝ} (hħ : ħ ≠ 0) (n : ℕ)
    {f : Amp} (hf : Amplitude f) (u : H.E) (b : Space3) :
    ‖relativeEntry_countAnnihilation S n (relativeEntry_countProbe_memLp hf 0)
      (fieldLocalInput S ħ b u)‖ =
    ‖relativeEntry_countAnnihilation S n (relativeEntry_countProbe_memLp hf b) u‖ := by
  rw [relativeEntry_countAnnihilation_spatial S hħ n hf u b, LinearIsometryEquiv.norm_map]
  rfl

/-- The translated finite-count removal map is square integrable in the
translation coordinate, with a bound uniform in the input vector. -/
theorem fieldLocalInput_remove_memLp {ħ : ℝ} (hħ : ħ ≠ 0) (R : ℕ) {f : Amp}
    (hf : Amplitude f) {M : ℝ} (hSup : ∀ i, ∀ᵐ k ∂volume, ‖f k i‖ ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H.E,
      let a := fun b => fieldRemove S R hf (fieldLocalInput S ħ b u)
      MemLp a 2 (volume : Measure Space3) ∧ Real.sqrt (∫ b, ‖a b‖^2) ≤ C * ‖u‖ := by
  let K : ℝ := (Fintype.card (Spins 1) : ℝ) * ((2 * Real.pi)^3 * M^2)
  let N : ℝ := (R : ℝ)+1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  refine ⟨Real.sqrt (N * (K*N)), Real.sqrt_nonneg _, ?_⟩
  intro u a
  let I := Finset.range (R+1)
  let A (n : ℕ) (b : Space3) := relativeEntry_countAnnihilation S n
    (relativeEntry_countProbe_memLp hf 0) (fieldLocalInput S ħ b u)
  let mass (n : ℕ) := (sectorInner (S.wave (1+n) u) (S.wave (1+n) u)).re
  have ha (b : Space3) : a b = ∑ n ∈ I, A n b := by simp only [a, A, I, fieldRemove, sum_apply]
  have hNorm (n : ℕ) (b : Space3) : ‖A n b‖ = ‖countOuterRow S n hf u b‖ :=
    fieldLocalInput_row_norm S hħ n hf u b
  have hRowLp (n : ℕ) : MemLp (A n) 2 volume := by
    have hMeas : Continuous (A n) :=
      (relativeEntry_countAnnihilation S n (relativeEntry_countProbe_memLp hf 0)).continuous.comp
        ((countSpatial_continuous S ħ u).comp continuous_neg)
    apply (memLp_two_iff_integrable_sq_norm hMeas.aestronglyMeasurable).mpr
    simpa only [hNorm] using
      (relativeEntry_countPhysicalRow_sq S hħ n hf hSup u).1.integrable_norm_pow (by decide : 2 ≠ 0)
  have hLp : MemLp a 2 volume := by
    rw [funext ha]
    exact memLp_finsetSum I (fun n _ => hRowLp n)
  have hRowBound (n : ℕ) (hn : n ∈ I) :
      (∫ b, ‖A n b‖^2) ≤ (K*N) * mass n := by
    have hn' : (n : ℝ)+1 ≤ N := by
      have hnR : n ≤ R := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
      dsimp [N]
      exact add_le_add_left (by exact_mod_cast hnR) _
    simp only [hNorm]
    refine (relativeEntry_countPhysicalRow_sq S hħ n hf hSup u).2.trans ?_
    change K * (((n : ℝ)+1) * mass n) ≤ (K*N) * mass n
    rw [mul_assoc K N]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hn' (regularSector_mass_nonneg (S.valid (1+n) u))) hK
  have hFinite : (∑ n ∈ I, mass n) ≤ ‖u‖^2 :=
    wickVertexDyadic_finset_sectorMass S u (f := fun n => 1+n)
      (fun _ _ he => Nat.add_left_cancel he) I
  have hSq : (∫ b, ‖a b‖^2) ≤ (N * (K*N)) * ‖u‖^2 := by
    have hInt (n : ℕ) : Integrable (fun b => ‖A n b‖^2) :=
      (hRowLp n).integrable_norm_pow (by decide : 2 ≠ 0)
    calc
      _ ≤ ∫ b, N * ∑ n ∈ I, ‖A n b‖^2 := by
        refine integral_mono (hLp.integrable_norm_pow (by decide : 2 ≠ 0))
          ((integrable_finsetSum I fun n _ => hInt n).const_mul N) (fun b => ?_)
        rw [ha]
        calc
          _ ≤ (∑ n ∈ I, ‖A n b‖)^2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
          _ ≤ _ := by
            have hCard : (I.card : ℝ) = N := by simp [I, N]
            simpa only [hCard] using sq_sum_le_card_mul_sum_sq (s := I) (f := fun n => ‖A n b‖)
      _ = N * ∑ n ∈ I, ∫ b, ‖A n b‖^2 := by
        rw [integral_const_mul, integral_finsetSum I (fun n _ => hInt n)]
      _ ≤ N * ((K*N) * ‖u‖^2) := by
        apply mul_le_mul_of_nonneg_left _ hN
        calc
          _ ≤ ∑ n ∈ I, (K*N) * mass n := Finset.sum_le_sum hRowBound
          _ = (K*N) * ∑ n ∈ I, mass n := (Finset.mul_sum _ _ _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left hFinite (mul_nonneg hK hN)
      _ = _ := (mul_assoc _ _ _).symm
  refine ⟨hLp, ?_⟩
  simpa only [Real.sqrt_mul (mul_nonneg hN (mul_nonneg hK hN)), Real.sqrt_sq (norm_nonneg u)] using
    Real.sqrt_le_sqrt hSq

/-- Finite-count removal of a freely flying vector decays at both time ends
uniformly in the local input translation. -/
theorem fieldLocalInput_remove_decay {c : Constants} {x : Realized c} (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (v : x.H.E) {f : Amp} (hf : Amplitude f) (R : ℕ) :
    ∀ ε > (0 : ℝ), ∀ᶠ t in cocompact ℝ, ∀ b : Space3,
      ‖fieldRemove S R hf (fieldLocalInput S c.hbar b (fieldFlight x t v))‖ < ε := by
  intro ε hε
  let I := Finset.range (R+1)
  let δ := ε / ((R : ℝ)+1)
  have hN : 0 < (R : ℝ)+1 := by positivity
  have hδ : 0 < δ := div_pos hε hN
  have h := (eventually_all_finset I).mpr
    (fun n _ => fieldLocalRow_decay S hF v hf n δ hδ)
  filter_upwards [h] with t ht b
  simp only [fieldRemove, sum_apply]
  refine (norm_sum_le _ _).trans_lt ?_
  calc
    _ < ∑ _n ∈ I, δ := by
      refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_add_one (n := R)) (fun n hn => ?_)
      rw [fieldLocalInput_row_norm S c.quantum.ne' n hf]
      exact ht n hn b
    _ = ε := by
      simp only [I, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, δ]
      rw [mul_div_cancel₀ _ hN.ne']

end QG.Scalar.Scattering
