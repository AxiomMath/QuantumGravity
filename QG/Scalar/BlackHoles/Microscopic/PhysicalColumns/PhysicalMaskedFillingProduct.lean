import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.BandFockProduct
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedExteriorPrice
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingGraph

/-! The literal band product of a fixed-degree filling and a three-leg marker. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Canonical
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalMaskedFillingProduct

open BandFockProduct (InRegion join join_inner join_wave join_support)
open QG.Canonical.BH.Driven (tensorWave)
open QG.Canonical.ReserveFibre (symmetrization)
open QG.Scalar.Binding.MovingBlockSymmetrization (assemble)
open QG.Scalar.Binding.PressureFillingOccupationLocalization (test read read_norm)
open QG.Scalar.Laboratory (oneDateMarked_test oneDateMarked_factor_le)
open QG.Canonical.BodyPlacement (Supported)
open PhysicalFillingWindowTransfer (wave_off_of_supported)
open private symmetrization_sq from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingBlockSymmetrization
open private shellParts_preserving from QG.Scalar.BlackHoles.Records.Outgoing.HousingTensorWave

variable {c : Constants} {x : Realized c} {V : Set Space3} {f T : x.H.E} {n : ℕ}

private theorem symmetrization_eq_choose (n : ℕ) :
    symmetrization n 0 3 = Real.sqrt ((n+3).choose n : ℝ) := by
  have hs : 0 ≤ symmetrization n 0 3 := Real.sqrt_nonneg _
  apply (sq_eq_sq₀ hs (Real.sqrt_nonneg _)).mp
  rw [symmetrization_sq, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp only [Nat.zero_add, Nat.factorial_zero, Nat.mul_one]
  apply (div_eq_iff (by positivity)).mpr
  rw [Nat.choose_symm_add (a := n) (b := 3)]
  exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial n 3).symm.trans (mul_assoc _ _ _)

/-- The actual normalized product is the symmetrization of the two
occupied momentum coefficients. Only one physical number split contributes. -/
theorem join_marked_wave (hV : MeasurableSet V) (hf : InRegion x Vᶜ f) (hT : InRegion x V T)
    (hn : ∀ m, m ≠ n → x.F.wave m f =ᵐ[volume] 0) :
    x.F.wave (n+3) (join hV hf hT) =ᵐ[volume] assemble (n := n) (h := 0) (l := 3)
      (addSlot (x.F.wave n f) (x.F.wave 3 T)) := by
  let s : Fin (n+3+1) := ⟨n, by omega⟩
  have hParts (m : Fin (n+3+1)) (hm : m ≠ s) (π : Equiv.Perm (Fin (n+3))) :
      let h : m.val + (n+3-m.val) = n+3 := Nat.add_sub_of_le (Nat.le_of_lt_succ m.isLt)
      ∀ᵐ k : Shell (n+3) ∂volume,
        x.F.wave m.val f (k ∘ π ∘ fun i => Fin.cast h (Fin.castAdd (n+3-m.val) i)) = 0 := by
    let h : m.val + (n+3-m.val) = n+3 := Nat.add_sub_of_le (Nat.le_of_lt_succ m.isLt)
    have hne : m.val ≠ n := fun he => hm (Fin.ext he)
    exact ((Measure.quasiMeasurePreserving_fst.comp
      (shellParts_preserving h π).quasiMeasurePreserving).ae (hn m.val hne))
  filter_upwards [join_wave hV hf hT (n+3), ae_all_iff.mpr (fun m =>
    ae_all_iff.mpr fun hm : m ≠ s => ae_all_iff.mpr (hParts m hm))] with k hK hk
  funext σ
  rw [hK]
  unfold tensorWave
  rw [Finset.sum_eq_single s]
  · have hSplit (b : ℕ) (hb : b = 3) (h : n + b = n + 3)
        (π : Equiv.Perm (Fin (n+3))) :
        let head := fun i : Fin n => Fin.cast h (Fin.castAdd b i)
        let tail := fun i : Fin b => Fin.cast h (Fin.natAdd n i)
        x.F.wave n f (k ∘ π ∘ head) (σ ∘ π ∘ head) *
          x.F.wave b T (k ∘ π ∘ tail) (σ ∘ π ∘ tail) =
          addSlot (x.F.wave n f) (x.F.wave 3 T) (k ∘ π) (σ ∘ π) := by
      subst b
      rfl
    simp only [s, QG.Scalar.Binding.MovingBlockSymmetrization.assemble, symmetrization_eq_choose,
      Pi.smul_apply, smul_eq_mul, symmetrize]
    simp only [div_eq_mul_inv, mul_assoc]
    rw [mul_comm ((↑(n+3).factorial : ℂ)⁻¹) (∑ π : Equiv.Perm (Fin (n+3)), _)]
    apply congrArg (fun t : ℂ => (Real.sqrt ((n+3).choose n) : ℂ) *
      (t * ((↑(n+3).factorial : ℂ)⁻¹)))
    exact Finset.sum_congr rfl fun π _ => hSplit (n+3-n) (by omega) _ π
  · intro m _ hm
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun π _ => ?_)
    rw [hk m hm π]
    simp
  · simp

theorem join_norm (hV : MeasurableSet V) (hf : InRegion x Vᶜ f) (hT : InRegion x V T) :
    ‖join hV hf hT‖ = ‖f‖ * ‖T‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, norm_sq_eq_re_inner (𝕜 := ℂ), join_inner]
  change (⟪f, f⟫_ℂ * ⟪T, T⟫_ℂ).re = _
  rw [Complex.mul_re]
  simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]

theorem join_energy_support (hV : MeasurableSet V) (hf : InRegion x Vᶜ f) (hT : InRegion x V T)
    {Ef ET : ℝ} (hF : Supported x f (fun m k _ => m = n ∧ Body.energy c k ≤ Ef))
    (hM : Supported x T (fun m k _ => m = 3 ∧ Body.energy c k ≤ ET)) :
    Supported x (join hV hf hT) (fun m k _ => m = n+3 ∧ Body.energy c k ≤ Ef+ET) := by
  intro m
  refine (join_support hV hf hT hF hM m).mono fun k h σ hnz => ?_
  obtain ⟨a, b, e, ⟨ha, hE⟩, ⟨hb, hE'⟩⟩ := h σ hnz
  have hCard := Fintype.card_congr e
  simp only [Fintype.card_sum, Fintype.card_fin, ha, hb] at hCard
  refine ⟨hCard.symm, ?_⟩
  unfold Body.energy at *
  rw [← e.sum_comp, Fintype.sum_sum_type]
  exact add_le_add hE hE'

/-- The polynomial symmetrization loss is independent of the size of
the filling coefficient space. -/
theorem join_exterior (hV : MeasurableSet V) (hf : InRegion x Vᶜ f) (hT : InRegion x V T)
    (hn : ∀ m, m ≠ n → x.F.wave m f =ᵐ[volume] 0) {a : ℝ} (ha : 0 < a) (R : ℝ) :
    ‖test x ha R (n+3) (join hV hf hT)‖ ≤ ((n : ℝ)+3)^2 *
      (‖test x ha R n f‖ * ‖T‖ + ‖f‖ * ‖test x ha R 3 T‖) := by
  have hRead (m : ℕ) (v : x.H.E) : ‖read x ha m v‖ ≤ ‖v‖ := by
    simpa only [one_mul] using (read x ha m).le_of_opNorm_le (read_norm x ha m) v
  refine (oneDateMarked_test x ha R f T _ (join_marked_wave hV hf hT hn)).trans ?_
  gcongr <;> first | exact oneDateMarked_factor_le n | exact hRead _ _

end QG.Scalar.Microscopic.PhysicalMaskedFillingProduct
