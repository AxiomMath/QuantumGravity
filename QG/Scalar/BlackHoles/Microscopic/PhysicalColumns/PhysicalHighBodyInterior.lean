import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHighBodyBandTest
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHighBodyPositionGraph
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredPartnerColumns

/-! Coherent exterior estimates for the literal filling, hard and stored band product. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalHighBodyInterior

open QG.Canonical.BodyPlacement (InteriorGraph Supported Product)
open BandFockProduct (InRegion join join_support eq_of_coherent join_coherent)
open PhysicalMaskedFillingProduct (join_norm)
open PhysicalMaskedFillingCutGraph (length_pos)
open PhysicalHighBodyBandTest (restore_join_test restore_inRegion restore_join)
open PhysicalHighBodyPositionGraph (test_zero graph_of_tests)
open PhysicalFillingWindowTransfer (wave_off_of_supported restore_supported)
open QG.Scalar.Binding.PressureFillingOccupationLocalization (test)
open StoredPartnerColumns (count count_cases)
open private restore_norm from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalRecoilMomentum

variable {c : Constants} {x : Realized c}

private theorem sum_supported {ι : Type} [Fintype ι] {u : ι → x.H.E}
    (a : ι → ℂ) {A : ∀ n, Shell n → Spins n → Prop}
    (h : ∀ i, Supported x (u i) A) : Supported x (∑ i, a i • u i) A := by
  intro n
  let S := visitSectors x
  filter_upwards [QG.Scalar.Fields.wave_sum S Finset.univ (fun i => a i • u i) n,
    ae_all_iff.mpr (fun i => S.wave_smul n (a i) (u i)), ae_all_iff.mpr (fun i => h i n)]
    with k hw ha hs σ hnz
  change S.wave n (∑ i, a i • u i) k σ ≠ 0 at hnz
  rw [hw] at hnz
  simp only [Finset.sum_apply] at hnz
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  rw [ha i] at hi
  exact hs i σ (right_ne_zero_of_mul hi)

private theorem join_outside {U V : Set Space3} {f h : x.H.E}
    (hU : MeasurableSet U) (hf : InRegion x Uᶜ f) (hh : InRegion x U h)
    (hf' : InRegion x Vᶜ f) (hh' : InRegion x Vᶜ h) : InRegion x Vᶜ (join hU hf hh) := by
  intro n
  filter_upwards [join_support hU hf hh hf' hh' n] with k hk σ hn j
  obtain ⟨_, _, e, hL, hR⟩ := hk σ hn
  obtain ⟨i, rfl⟩ := e.surjective j
  rcases i with i | i
  · exact hL i
  · exact hR i

private theorem join_energy_support {U : Set Space3} {f g : x.H.E} {n m : ℕ} {E F : ℝ}
    (hU : MeasurableSet U) (hf : InRegion x Uᶜ f) (hg : InRegion x U g)
    (hF : Supported x f (fun j k _ => j = n ∧ Body.energy c k ≤ E))
    (hG : Supported x g (fun j k _ => j = m ∧ Body.energy c k ≤ F)) :
    Supported x (join hU hf hg) (fun j k _ => j = n+m ∧ Body.energy c k ≤ E+F) := by
  intro j
  refine (join_support hU hf hg hF hG j).mono fun k h σ hnz => ?_
  obtain ⟨a, b, e, ⟨ha, hE⟩, ⟨hb, hF⟩⟩ := h σ hnz
  have hCard := Fintype.card_congr e
  simp only [Fintype.card_sum, Fintype.card_fin, ha, hb] at hCard
  refine ⟨hCard.symm, ?_⟩
  unfold Body.energy at *
  rw [← e.sum_comp, Fintype.sum_sum_type]
  exact add_le_add hE hF

private theorem fixed_off {v : x.H.E} {n : ℕ} {E : ℝ}
    (h : Supported x v (fun m k _ => m = n ∧ Body.energy c k ≤ E)) :
    ∀ m, m ≠ n → x.F.wave m v =ᵐ[volume] 0 :=
  wave_off_of_supported x h (fun _ _ _ h => h.1)

/-- The opening's stored factor can be a superposition of both scalar sectors.
Its coherent coefficients are relative to the supplied finite angular family. -/
structure Factors {d : ℕ} {ι : Type} [Fintype ι] (x : Realized c)
    (axis : Fin d → x.H.E) (n : ℕ) where
  filling : Fin d → x.H.E
  hard : x.H.E
  partner : ι → x.H.E
  odd : ι → Bool
  coefficients : Fin d → ι → ℂ
  coefficient_bound : ∀ j i, ‖coefficients j i‖ ≤ 1
  hardBand : Set Space3
  storedBand : Set Space3
  hardBand_measurable : MeasurableSet hardBand
  storedBand_measurable : MeasurableSet storedBand
  filling_outside_hard : ∀ j, InRegion x hardBandᶜ (filling j)
  filling_outside_stored : ∀ j, InRegion x storedBandᶜ (filling j)
  hard_in : InRegion x hardBand hard
  hard_outside_stored : InRegion x storedBandᶜ hard
  partner_in : ∀ i, InRegion x storedBand (partner i)
  filling_energy : ℝ
  hard_energy : ℝ
  partner_energy : ℝ
  filling_support : ∀ j, Supported x (filling j) (fun m k _ => m = n ∧ Body.energy c k ≤ filling_energy)
  hard_support : Supported x hard (fun m k _ => m = 8 ∧ Body.energy c k ≤ hard_energy)
  partner_support : ∀ i, Supported x (partner i)
    (fun m k _ => m = count (odd i) ∧ Body.energy c k ≤ partner_energy)
  filling_bound : ∀ a : Fin d → ℂ, (∑ j, ‖a j‖^2) ≤ 1 → ‖∑ j, a j • filling j‖ ≤ 1
  hard_bound : ‖hard‖ ≤ 1
  partner_bound : ∀ i, ‖partner i‖ ≤ 1
  product : ∀ j, Product x (axis j) (filling j) hard (∑ i, coefficients j i • partner i)

variable {d : ℕ} {ι : Type} [Fintype ι] {axis : Fin d → x.H.E} {n : ℕ}
  (F : Factors (ι := ι) x axis n)

namespace Factors

private def fillingGroup (a : Fin d → ℂ) (i : ι) : x.H.E :=
  ∑ j, (a j * F.coefficients j i) • F.filling j

private theorem fillingGroup_hard (a : Fin d → ℂ) (i : ι) :
    InRegion x F.hardBandᶜ (F.fillingGroup a i) :=
  sum_supported _ F.filling_outside_hard

private theorem fillingGroup_stored (a : Fin d → ℂ) (i : ι) :
    InRegion x F.storedBandᶜ (F.fillingGroup a i) :=
  sum_supported _ F.filling_outside_stored

private def fillingHardGroup (a : Fin d → ℂ) (i : ι) : x.H.E :=
  join F.hardBand_measurable (F.fillingGroup_hard a i) F.hard_in

private theorem fillingHardGroup_stored (a : Fin d → ℂ) (i : ι) :
    InRegion x F.storedBandᶜ (F.fillingHardGroup a i) :=
  join_outside F.hardBand_measurable (F.fillingGroup_hard a i) F.hard_in
    (F.fillingGroup_stored a i) F.hard_outside_stored

private def wholeGroup (a : Fin d → ℂ) (i : ι) : x.H.E :=
  join F.storedBand_measurable (F.fillingHardGroup_stored a i) (F.partner_in i)

private theorem grouped_axis (a : Fin d → ℂ) :
    (∑ j, a j • axis j) = ∑ i, F.wholeGroup a i := by
  apply eq_of_coherent
  intro f hf
  simp only [inner_sum, inner_smul_right, F.product _ f hf]
  simp only [wholeGroup, fillingHardGroup, join_coherent _ _ _ hf, fillingGroup,
    inner_sum, inner_smul_right]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem group_support (a : Fin d → ℂ) (i : ι) :
    Supported x (F.fillingHardGroup a i) (fun m k _ =>
      m = n+8 ∧ Body.energy c k ≤ F.filling_energy+F.hard_energy) :=
  join_energy_support F.hardBand_measurable (F.fillingGroup_hard a i) F.hard_in
    (sum_supported _ F.filling_support) F.hard_support

private theorem whole_support (a : Fin d → ℂ) (i : ι) :
    Supported x (F.wholeGroup a i) (fun m k _ =>
      m = n+8+count (F.odd i) ∧ Body.energy c k ≤ F.filling_energy+F.hard_energy+F.partner_energy) :=
  join_energy_support F.storedBand_measurable (F.fillingHardGroup_stored a i) (F.partner_in i)
    (F.group_support a i) (F.partner_support i)

private theorem group_coefficients {a : Fin d → ℂ} (ha : (∑ j, ‖a j‖^2) ≤ 1) (i : ι) :
    (∑ j, ‖a j * F.coefficients j i‖^2) ≤ 1 := by
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) ha
  rw [norm_mul]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_right (norm_nonneg _) (F.coefficient_bound j i)) 2

private theorem group_test {a : Fin d → ℂ} (ha : (∑ j, ‖a j‖^2) ≤ 1)
    (i : ι) (X : Space3) (R ε : ℝ) (hε : 0 ≤ ε)
    (hF : ‖test x (length_pos x) R n (restore x 0 X (F.fillingGroup a i))‖ ≤ ε)
    (hH : ‖test x (length_pos x) R 8 (restore x 0 X F.hard)‖ ≤ ε)
    (hP : ‖test x (length_pos x) R (count (F.odd i)) (restore x 0 X (F.partner i))‖ ≤ ε) :
    ‖test x (length_pos x) R (n+8+count (F.odd i)) (restore x 0 X (F.wholeGroup a i))‖ ≤
      3 * (1+(n+15:ℕ):ℝ)^15 * ε := by
  let A : ℝ := 1+(n+15:ℕ)
  have hA : 1 ≤ A := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hNormF : ‖F.fillingGroup a i‖ ≤ 1 := F.filling_bound _ (F.group_coefficients ha i)
  have hNormH : ‖F.fillingHardGroup a i‖ ≤ 1 := by
    rw [fillingHardGroup, join_norm]
    exact (mul_le_of_le_one_right (norm_nonneg _) F.hard_bound).trans hNormF
  have hJ₁ := restore_join_test (length_pos x) R X F.hardBand_measurable
    (F.fillingGroup_hard a i) F.hard_in
    (fixed_off (restore_supported x (sum_supported _ F.filling_support) X)) (m := 8)
  have hJ₂ := restore_join_test (length_pos x) R X F.storedBand_measurable
    (F.fillingHardGroup_stored a i) (F.partner_in i)
    (fixed_off (restore_supported x (F.group_support a i) X)) (m := count (F.odd i))
  simp only [restore_norm] at hJ₁ hJ₂
  have hJ₁' : ‖test x (length_pos x) R (n+8) (restore x 0 X (F.fillingHardGroup a i))‖ ≤
      A^8 * (ε+ε) := by
    refine hJ₁.trans ?_
    have hBase : (1+(n+8:ℕ):ℝ) ≤ A := by
      dsimp only [A]
      exact_mod_cast (show 1+(n+8) ≤ 1+(n+15) by omega)
    apply mul_le_mul (pow_le_pow_left₀ (by positivity) hBase 8) _ (by positivity) (by positivity)
    exact add_le_add
      ((mul_le_of_le_one_right (norm_nonneg _) F.hard_bound).trans hF)
      ((mul_le_of_le_one_left (norm_nonneg _) hNormF).trans hH)
  have hCount : count (F.odd i) ≤ 7 := (count_cases (F.odd i)).elim (by omega) (by omega)
  have hPow : (1+(n+8+count (F.odd i):ℕ):ℝ)^count (F.odd i) ≤ A^7 :=
    (pow_le_pow_left₀ (by positivity) (by dsimp [A]; exact_mod_cast (show 1+(n+8+count (F.odd i)) ≤ 1+(n+15) by omega)) _).trans
      (pow_le_pow_right₀ hA hCount)
  refine hJ₂.trans ?_
  calc
    _ ≤ A^7 * ((A^8 * (ε+ε)) * 1 + 1 * ε) := by
      gcongr
      exact F.partner_bound i
    _ ≤ A^7 * (A^8 * (ε+ε) + A^8 * ε) := by
      simp only [mul_one, one_mul]
      gcongr
      exact le_mul_of_one_le_left hε (one_le_pow₀ hA)
    _ = _ := by dsimp only [A]; ring

end Factors

/-- The actual coherent product has its original number graph. The only
cardinality cost is the stored angular family, with its two possible degrees. -/
theorem interiorGraph {R shift δ ε : ℝ} (hε : 0 ≤ ε) (l : ℕ)
    (hF : ∀ X : Space3, ‖X‖ ≤ shift → ∀ a : Fin d → ℂ, (∑ j, ‖a j‖^2) ≤ 1 →
      ‖test x (length_pos x) R n (restore x 0 X (∑ j, a j • F.filling j))‖ ≤ ε)
    (hH : ∀ X : Space3, ‖X‖ ≤ shift →
      ‖test x (length_pos x) R 8 (restore x 0 X F.hard)‖ ≤ ε)
    (hP : ∀ X : Space3, ‖X‖ ≤ shift → ∀ i,
      ‖test x (length_pos x) R (count (F.odd i)) (restore x 0 X (F.partner i))‖ ≤ ε)
    (hRate : (1+(n+15:ℕ):ℝ)^l * ((Fintype.card ι : ℝ) * (3 * (1+(n+15:ℕ):ℝ)^15 * ε)) ≤ δ/2) :
    InteriorGraph x axis R shift δ l := by
  intro X hX a ha
  let S : Finset ℕ := {n+8+6,n+8+7}
  let g (i : ι) := restore x 0 X (F.wholeGroup a i)
  have hGroup (i : ι) : Supported x (g i) (fun m k _ =>
      m = n+8+count (F.odd i) ∧ Body.energy c k ≤ F.filling_energy+F.hard_energy+F.partner_energy) :=
    restore_supported x (F.whole_support a i) X
  have hTotal : Supported x (∑ i, g i) (fun m k _ =>
      m ∈ S ∧ Body.energy c k ≤ F.filling_energy+F.hard_energy+F.partner_energy) := by
    have hEach (i : ι) : Supported x (g i) (fun m k _ =>
        m ∈ S ∧ Body.energy c k ≤ F.filling_energy+F.hard_energy+F.partner_energy) := by
      intro m
      refine (hGroup i m).mono fun _ hk σ h => ⟨?_, (hk σ h).2⟩
      rw [(hk σ h).1]
      rcases count_cases (F.odd i) with h6 | h7
      · simp [S, h6]
      · simp [S, h7]
    simpa only [one_smul] using sum_supported (fun _ : ι => (1 : ℂ)) hEach
  have hTest (m : ℕ) (i : ι) :
      ‖test x (length_pos x) R m (g i)‖ ≤ 3 * (1+(n+15:ℕ):ℝ)^15 * ε := by
    by_cases hm : m = n+8+count (F.odd i)
    · subst m
      exact F.group_test ha i X R ε hε
        (hF X hX _ (F.group_coefficients ha i)) (hH X hX) (hP X hX i)
    · rw [test_zero R (fixed_off (hGroup i) m hm), norm_zero]
      positivity
  have hMass (m : ℕ) (hm : m ∈ S) :
      (1+(m:ℝ))^l * ‖test x (length_pos x) R m (∑ i, g i)‖ ≤ δ/2 := by
    have hm' : m ≤ n+15 := by simp [S] at hm; omega
    rw [map_sum]
    refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)) ?_
    refine le_trans ?_ hRate
    have hSum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hTest m i
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hSum
    exact mul_le_mul (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast (show 1+m ≤ 1+(n+15) by omega)) l) hSum (by positivity) (by positivity)
  change ∃ z, _ ∧ _
  rw [F.grouped_axis a, map_sum]
  refine graph_of_tests S l hTotal ?_
  calc
    _ ≤ ∑ _m ∈ S, ENNReal.ofReal ((δ/2)^2) := by
      exact Finset.sum_le_sum fun m hm =>
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (hMass m hm) _)
    _ = ENNReal.ofReal (2*(δ/2)^2) := by
      have hcard : S.card = 2 := by simp [S]
      simp only [Finset.sum_const, hcard, two_nsmul, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        two_mul]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg δ])

end QG.Scalar.Microscopic.PhysicalHighBodyInterior
