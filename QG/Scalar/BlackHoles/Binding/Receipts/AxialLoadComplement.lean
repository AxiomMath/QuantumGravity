import QG.Scalar.BlackHoles.Binding.Receipts.AxialColumnAssembly

/-! The actual scalar launch is in the complex orthogonal complement of
the entire axial amplitude space on the original Fourier measure. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Boson
open QG.Canonical.BH.AxialInput (axial annularAxial complement)
open scoped Classical ComplexConjugate Topology

namespace QG.Scalar.Binding.AxialLoadComplement

private theorem span_tensor {H : Harmonics} {g : Amp}
    (hg : g ∈ Submodule.span ℂ (annularAxial H)) : TensorOnly g := by
  have hz : ∀ k, g k sc = 0 := by
    apply Submodule.span_induction (p := fun a _ => ∀ k, a k sc = 0) _ _ _ _ hg
    · rintro _ ⟨l, j, hl, f, -, -, rfl⟩ _
      rfl
    · intro _
      rfl
    · intro u v _ _ hu hv k
      change u k sc + v k sc = 0
      rw [hu, hv, add_zero]
    · intro z u _ hu k
      change z * u k sc = 0
      rw [hu, mul_zero]
  exact ae_of_all _ hz

/-- Every admissible scalar amplitude is complementary to the closed
space, with orthogonality against all angular orders and radial profiles. -/
theorem scalar_complement (H : Harmonics) {b : Amp} (hb : Amplitude b)
    (hs : ScalarOnly b) : complement H b := by
  refine ⟨hb, fun a ha => ?_⟩
  obtain ⟨u, hSpan, hA, hu, hlim⟩ := ha
  let v n := if Amplitude (u n) then u n else 0
  have hv (n : ℕ) : Amplitude (v n) := by
    by_cases hn : Amplitude (u n) <;> simp [v, hn, zero_amplitude]
  have hT (n : ℕ) : TensorOnly (v n) := by
    by_cases hn : Amplitude (u n)
    · simpa only [v, ite_eq_left hn] using span_tensor (hSpan n)
    · rw [show v n = 0 from ite_eq_right hn]
      exact ae_of_all _ fun _ => rfl
  have hEq : (fun n => normAmp (u n - a)) =ᶠ[atTop] fun n => normAmp (v n - a) := by
    filter_upwards [hu] with n hn
    simp [v, hn]
  have hv' := (ampLp_tendsto hv hA).mpr (hlim.congr' hEq)
  have hp := pair_tendsto hv (fun _ => hb) hA hb hv' tendsto_const_nhds
  have hz (n : ℕ) : pairAmp (v n) b = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hs, hT n] with k hsk htk
    apply Finset.sum_eq_zero
    rintro (⟨i,j⟩ | ⟨⟩) _
    · change conj (v n k (tt i j)) * b k (tt i j) = 0
      rw [hsk, mul_zero]
    · change conj (v n k sc) * b k sc = 0
      rw [htk, map_zero, zero_mul]
  simp_rw [hz] at hp
  exact tendsto_nhds_unique hp tendsto_const_nhds

variable {c : Constants} {x : Realized c} {w : Field x} {fac : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w fac J F}

/-- The physical load amplitude is complementary before the Wick twist.
The only remaining load-parity premise concerns that twist. -/
theorem physical_complement (B : QG.Canonical.BH.System w fac J F) (i : Bool)
    {R : ℝ} (hR : 0 < R) :
    complement B.H (R • dilate (length c R) (QG.Canonical.BH.initial (B.pair.ref i) 8)) := by
  let A := B.pair.ref i
  let T := A.evolution.launch 8
  let f := QG.Canonical.BH.initial A 8
  let L := length c R
  have hL : 0 < L := mul_pos hR (Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum))
  have hf : Amplitude f := (A.evolution.lift T).2.2.1
  have hScalar : ScalarOnly f := by
    filter_upwards [(A.evolution.lift T).1] with k hk
    intro a b
    show toAmp units (A.evolution.y T) k (tt a b) = 0
    simp [toAmp, weightedAmp, hk a b]
  apply scalar_complement B.H
  · rw [← Complex.coe_smul]
    exact amplitude_smul _ (dilate_valid hL hf)
  · filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae hScalar]
      with k hk
    intro a b
    change (R • dilate L f) k (tt a b) = 0
    simp [dilate, hk a b]

end QG.Scalar.Binding.AxialLoadComplement
