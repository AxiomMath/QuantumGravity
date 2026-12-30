import QG.Boson.Removal.Extension
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicNumberNormalization

/-! Real configuration powers on the exact number sectors. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition Fields

open private config_total from QG.Boson.Removal.Extension

variable {H : Hilbert} (S : Sectors H)

/-- The spectral projection onto an exact particle number. -/
def orderedCount (n : ℕ) : Op H :=
  (ShellObservable.number.spectral S).P {(n : ℝ)}

/-- The (n)-particle part of a real configuration exponential vector. -/
def orderedPower (n : ℕ) (u : realFrameSpace) : H.E :=
  orderedCount S n (S.expVec (configuration u))

private theorem orderedCount_wave (n m : ℕ) (v : H.E) :
    ∀ᵐ k ∂volume, S.wave m (orderedCount S n v) k =
      if m = n then S.wave m v k else 0 := by
  filter_upwards [ShellObservable.number.spectral_event S {(n : ℝ)}
    (measurableSet_singleton _) m v] with k hk
  simpa only [orderedCount, ShellObservable.number, mem_singleton_iff, Nat.cast_inj] using hk

private theorem orderedCount_wave_same (n : ℕ) (v : H.E) :
    S.wave n (orderedCount S n v) =ᵐ[volume] S.wave n v := by
  filter_upwards [orderedCount_wave S n n v] with k hk
  exact hk.trans (ite_eq_left rfl)

private theorem orderedCount_wave_other {n m : ℕ} (hm : m ≠ n) (v : H.E) :
    S.wave m (orderedCount S n v) =ᵐ[volume] 0 := by
  filter_upwards [orderedCount_wave S n m v] with k hk
  change S.wave m (orderedCount S n v) k = 0
  exact hk.trans (ite_eq_right hm)

theorem orderedCount_adjoint (n : ℕ) : (orderedCount S n).adjoint = orderedCount S n :=
  ((ShellObservable.number.spectral S).symm _ (measurableSet_singleton _)).star_eq

theorem orderedCount_count (m n : ℕ) (v : H.E) :
    orderedCount S m (orderedCount S n v) = if m = n then orderedCount S n v else 0 := by
  let N := ShellObservable.number.spectral S
  change N.P {(m : ℝ)} (N.P {(n : ℝ)} v) = _
  rw [← mul_apply_eq_comp, ← N.inter _ _ (measurableSet_singleton _) (measurableSet_singleton _)]
  by_cases h : m = n
  · subst m
    rw [inter_self, ite_eq_left rfl]
    rfl
  · have hmn : Disjoint ({(m : ℝ)} : Set ℝ) {(n : ℝ)} :=
      Set.disjoint_singleton.mpr fun he => h (Nat.cast_injective he)
    rw [Set.disjoint_iff_inter_eq_empty.mp hmn, ite_eq_right h]
    exact (lawZero N MeasurableSet.empty v).mp measure_empty

theorem orderedCount_power (n : ℕ) (u : realFrameSpace) :
    orderedCount S n (orderedPower S n u) = orderedPower S n u := by
  unfold orderedPower
  rw [orderedCount_count, ite_eq_left rfl]

theorem orderedCount_orthogonal {m n : ℕ} (hmn : m ≠ n) (u v : H.E) :
    ⟪orderedCount S m u, orderedCount S n v⟫_ℂ = 0 := by
  rw [← ContinuousLinearMap.adjoint_inner_right, orderedCount_adjoint, orderedCount_count,
    ite_eq_right hmn, inner_zero_right]

theorem orderedPower_orthogonal {m n : ℕ} (hmn : m ≠ n) (u v : realFrameSpace) :
    ⟪orderedPower S m u, orderedPower S n v⟫_ℂ = 0 :=
  orderedCount_orthogonal S hmn _ _

theorem orderedPower_inner (n : ℕ) (u v : realFrameSpace) :
    ⟪orderedPower S n u, orderedPower S n v⟫_ℂ = (⟪u, v⟫_ℝ : ℂ) ^ n / n.factorial := by
  rw [← (S.inner (orderedPower S n u) (orderedPower S n v)).tsum_eq, tsum_eq_single n]
  · have hu := (orderedCount_wave_same S n _).trans (S.exponential (config_valid u) n)
    have hv := (orderedCount_wave_same S n _).trans (S.exponential (config_valid v) n)
    unfold orderedPower
    rw [sectorInner_congr hu hv, exponential_inner, config_pair]
  · intro m hm
    apply integral_eq_zero_of_ae
    filter_upwards [orderedCount_wave_other S hm (S.expVec (configuration u))] with k hk
    change S.wave m (orderedPower S n u) k = 0 at hk
    simp [hk]

theorem orderedPower_zero (u : realFrameSpace) : orderedPower S 0 u = S.vac := by
  apply S.ext
  intro m
  by_cases hm : m = 0
  · subst m
    calc
      _ =ᵐ[volume] exponentialSector (configuration u) 0 :=
        (orderedCount_wave_same S 0 _).trans (S.exponential (config_valid u) 0)
      _ =ᵐ[volume] exponentialSector 0 0 :=
        ae_of_all _ fun k => funext fun i => by simp [exponentialSector]
      _ =ᵐ[volume] _ := (S.exponential zero_amplitude 0).symm
  · have hZero : exponentialSector 0 m = 0 := by
      funext k i
      simp [exponentialSector, Finset.prod_const, hm]
    exact (orderedCount_wave_other S hm _).trans
      (((S.exponential zero_amplitude m).trans (EventuallyEq.of_eq hZero)).symm)

theorem orderedPower_smul (n : ℕ) (t : ℝ) (u : realFrameSpace) :
    orderedPower S n (t • u) = (t : ℂ) ^ n • orderedPower S n u := by
  have hConfig := S.expVec_congr (config_valid (t • u))
    (amplitude_smul (t : ℂ) (config_valid u)) (config_smul t u)
  unfold orderedPower
  rw [hConfig]
  apply S.ext
  intro m
  have hRight := S.wave_smul m ((t : ℂ) ^ n) (orderedCount S n (S.expVec (configuration u)))
  by_cases hm : m = n
  · subst m
    have hLeft := (orderedCount_wave_same S n _).trans
      (S.exponential (amplitude_smul (t : ℂ) (config_valid u)) n)
    have h := (orderedCount_wave_same S n _).trans (S.exponential (config_valid u) n)
    exact hLeft.trans ((EventuallyEq.of_eq (exponential_scale (t : ℂ) (configuration u) n)).trans
      (hRight.trans (h.const_smul ((t : ℂ) ^ n))).symm)
  · have h := orderedCount_wave_other S hm (S.expVec (configuration u))
    have hRightZero := hRight.trans (h.const_smul ((t : ℂ) ^ n))
    rw [smul_zero] at hRightZero
    exact (orderedCount_wave_other S hm _).trans hRightZero.symm

theorem orderedPower_sum (t : ℝ) (u : realFrameSpace) :
    HasSum (fun n => (t : ℂ) ^ n • orderedPower S n u)
      (S.expVec (configuration (t • u))) := by
  refine (wickVertexDyadic_numberSector_sum S _).congr_fun fun n => ?_
  exact (orderedPower_smul S n t u).symm

/-- Projecting the total family of real configuration exponentials gives
a dense span in each exact number sector. -/
theorem orderedPower_span (n : ℕ) (v : H.E) :
    orderedCount S n v ∈ (Submodule.span ℂ (Set.range (orderedPower S n))).topologicalClosure := by
  let V := Submodule.span ℂ (Set.range (fun u : realFrameSpace => S.expVec (configuration u)))
  let W := Submodule.span ℂ (Set.range (orderedPower S n))
  have hMap : MapsTo (orderedCount S n) (V : Set H.E) (W : Set H.E) := by
    change V ≤ W.comap (orderedCount S n).toLinearMap
    apply Submodule.span_le.mpr
    rintro _ ⟨u, rfl⟩
    exact Submodule.subset_span (Set.mem_range_self u)
  exact (hMap.closure (orderedCount S n).continuous) (((totalSpan _).mp (config_total S)) v)

end QG.Scalar.Scattering
