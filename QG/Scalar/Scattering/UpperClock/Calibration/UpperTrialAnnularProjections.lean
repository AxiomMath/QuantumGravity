import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCountMass
import QG.Scalar.Scattering.Delay.DelayOrthogonalPieces

/-! Joint total-occupation and active-count cuts on the physical Fock
space. Different pairs of counts are exactly orthogonal. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel
open private fockSectorCoordinates from QG.Scalar.Scattering.Radial.FockRadialAssembly
open private fixedSubspace mem_fixedSubspace fixedSubspaces_orthogonal projection_norm_sq_summable from
  QG.Scalar.Scattering.Delay.DelayOrthogonalPieces

variable {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
variable {V : Set Space3} (hV : MeasurableSet V)

/-- Project to the pair of active and inactive occupations in the same annulus. -/
def trialAnnularProjection (p q : ℕ) : Op H :=
  F.number.P {((p+q : ℕ) : ℝ)} * (trialActiveCountSpectrum F hV).P {p}

private def trialAnnularSectorEvent (V : Set Space3) (p q m : ℕ) : Set (Shell m) :=
  {k | m = p+q ∧ k ∈ trialActiveCountEvent V m p}

theorem trialAnnularProjection_wave (p q m : ℕ) (v : H.E) :
    F.wave m (trialAnnularProjection F hV p q v) =ᵐ[volume]
      (trialAnnularSectorEvent V p q m).indicator (F.wave m v) := by
  filter_upwards [F.count {((p+q : ℕ) : ℝ)} (measurableSet_singleton _)
    m ((trialActiveCountSpectrum F hV).P {p} v), trialActiveCountSpectrum_wave F hV m p v]
    with k h₁ h₂
  change F.wave m (F.number.P {((p+q : ℕ) : ℝ)} ((trialActiveCountSpectrum F hV).P {p} v)) k = _
  rw [h₁, h₂, mem_singleton_iff, Nat.cast_inj]
  by_cases hm : m = p+q
  · simp [hm, trialAnnularSectorEvent]
  · simp [hm, trialAnnularSectorEvent]

private theorem trialAnnularProjection_commute (p q : ℕ) :
    Commute (F.number.P {((p+q : ℕ) : ℝ)}) ((trialActiveCountSpectrum F hV).P {p}) := by
  apply ContinuousLinearMap.ext
  intro v
  apply wave_extensionality F
  intro m
  filter_upwards [trialAnnularProjection_wave F hV p q m v,
    trialActiveCountSpectrum_wave F hV m p (F.number.P {((p+q : ℕ) : ℝ)} v),
    F.count {((p+q : ℕ) : ℝ)} (measurableSet_singleton _) m v] with k h₁ h₂ h₃
  change F.wave m (trialAnnularProjection F hV p q v) k =
    F.wave m ((trialActiveCountSpectrum F hV).P {p} (F.number.P {((p+q : ℕ) : ℝ)} v)) k
  rw [h₁, h₂]
  by_cases hk : k ∈ trialActiveCountEvent V m p
  · rw [indicator_of_mem hk, h₃, mem_singleton_iff, Nat.cast_inj]
    by_cases hm : m = p+q
    · rw [indicator_of_mem (show k ∈ trialAnnularSectorEvent V p q m from ⟨hm,hk⟩),
        ite_eq_left hm]
    · rw [indicator_of_notMem (show k ∉ trialAnnularSectorEvent V p q m from fun hk => hm hk.1),
        ite_eq_right hm]
  · rw [indicator_of_notMem hk,
      indicator_of_notMem (show k ∉ trialAnnularSectorEvent V p q m from fun h => hk h.2)]

theorem trialAnnularProjection_selfAdjoint (p q : ℕ) :
    IsSelfAdjoint (trialAnnularProjection F hV p q) := by
  have hN := F.number.symm {((p+q : ℕ) : ℝ)} (measurableSet_singleton _)
  have hP := (trialActiveCountSpectrum F hV).symm {p} (measurableSet_singleton _)
  rw [IsSelfAdjoint, trialAnnularProjection, star_mul, hN.star_eq, hP.star_eq]
  exact (trialAnnularProjection_commute F hV p q).eq.symm

theorem trialAnnularProjection_idempotent (p q : ℕ) (v : H.E) :
    trialAnnularProjection F hV p q (trialAnnularProjection F hV p q v) =
      trialAnnularProjection F hV p q v := by
  apply wave_extensionality F
  intro m
  filter_upwards [trialAnnularProjection_wave F hV p q m (trialAnnularProjection F hV p q v),
    trialAnnularProjection_wave F hV p q m v] with k h₁ h₂
  by_cases hk : k ∈ trialAnnularSectorEvent V p q m
  · simpa only [indicator_of_mem hk] using h₁
  · rw [h₁, h₂, indicator_of_notMem hk, indicator_of_notMem hk]

theorem trialAnnularProjection_disjoint {i j : ℕ × ℕ} (hij : i ≠ j) (v : H.E) :
    trialAnnularProjection F hV i.1 i.2 (trialAnnularProjection F hV j.1 j.2 v) = 0 := by
  apply wave_extensionality F
  intro m
  have hzero : F.wave m (0 : H.E) =ᵐ[volume] 0 := by
    simpa only [fockSectorCoordinates, zero_smul] using (fockSectorCoordinates F).wave_smul m 0 (0 : H.E)
  filter_upwards [trialAnnularProjection_wave F hV i.1 i.2 m (trialAnnularProjection F hV j.1 j.2 v),
    trialAnnularProjection_wave F hV j.1 j.2 m v, hzero] with k hi hj h0
  rw [hi, h0]
  by_cases hk : k ∈ trialAnnularSectorEvent V i.1 i.2 m
  · have hjk : k ∉ trialAnnularSectorEvent V j.1 j.2 m := by
      intro hl
      have hp : i.1 = j.1 := hk.2.symm.trans hl.2
      have hn : i.1+i.2 = j.1+j.2 := hk.1.symm.trans hl.1
      exact hij (Prod.ext hp (by omega))
    rw [indicator_of_mem hk, hj, indicator_of_notMem hjk]
    rfl
  · exact indicator_of_notMem hk _

theorem trialAnnularProjection_norm_sq (p q : ℕ) (v : H.E) :
    ‖trialAnnularProjection F hV p q v‖ ^ 2 =
      (Boson.sectorMass (F.wave (p+q) v)).real (trialActiveCountEvent V (p+q) p) := by
  let w := trialAnnularProjection F hV p q v
  let a := (Boson.sectorMass (F.wave (p+q) v)).real (trialActiveCountEvent V (p+q) p)
  have hVec := fock_sector_diagonal_hasSum F w
  have hm : HasSum (fun m => if m = p+q then a else 0) a := hasSum_ite_eq _ _
  refine hVec.unique (hm.congr_fun fun m => ?_)
  by_cases h : m = p+q
  · subst m
    have h' := trialAnnularProjection_wave F hV p q (p+q) v
    change F.wave (p+q) w =ᵐ[volume] _ at h'
    have he : trialAnnularSectorEvent V p q (p+q) = trialActiveCountEvent V (p+q) p := by
      ext
      simp [trialAnnularSectorEvent]
    rw [he] at h'
    rw [ite_eq_left rfl]
    rw [Boson.sectorInner_congr h' h', Boson.sectorMass_mask (F.valid (p+q) v)
      (trialActiveCountEvent_measurable hV (p+q) p), Complex.ofReal_re]
  · have h' := (trialAnnularProjection_wave F hV p q m v).mono fun k hk => by
      simpa [trialAnnularSectorEvent, h] using hk
    change F.wave m w =ᵐ[volume] 0 at h'
    rw [ite_eq_right h, Boson.sectorInner_congr h' h']
    simp [sectorInner]

theorem trialAnnularProjection_sq_summable (a : ℕ) (v : H.E) :
    Summable fun i : ℕ × ℕ => ‖trialAnnularProjection F hV (i.1+a) i.2 v‖ ^ 2 :=
  projection_norm_sq_summable (fun i : ℕ × ℕ => trialAnnularProjection F hV (i.1+a) i.2)
    (fun i => (trialAnnularProjection_selfAdjoint F hV (i.1+a) i.2).adjoint_eq)
    (fun i => trialAnnularProjection_idempotent F hV (i.1+a) i.2)
    (fun i j h => trialAnnularProjection_disjoint F hV (i := (i.1+a,i.2)) (j := (j.1+a,j.2))
      (fun h' => by
        have h₁ : i.1+a = j.1+a := congrArg Prod.fst h'
        have h₂ := congrArg (fun k : ℕ × ℕ => k.2) h'
        exact h (Prod.ext (Nat.add_right_cancel h₁) h₂))) v

theorem trialAnnularProjection_sq_tsum_le (a : ℕ) (v : H.E) :
    (∑' i : ℕ × ℕ, ‖trialAnnularProjection F hV (i.1+a) i.2 v‖ ^ 2) ≤ ‖v‖ ^ 2 := by
  let P (i : ℕ × ℕ) := trialAnnularProjection F hV (i.1+a) i.2
  have hAdj (i : ℕ × ℕ) : (P i).adjoint = P i :=
    (trialAnnularProjection_selfAdjoint F hV (i.1+a) i.2).adjoint_eq
  have hDisj ⦃i j : ℕ × ℕ⦄ (h : i ≠ j) (u : H.E) : P i (P j u) = 0 :=
    trialAnnularProjection_disjoint F hV (i := (i.1+a,i.2)) (j := (j.1+a,j.2)) (fun h' => by
      have h₁ : i.1+a = j.1+a := congrArg Prod.fst h'
      have h₂ := congrArg (fun k : ℕ × ℕ => k.2) h'
      exact h (Prod.ext (Nat.add_right_cancel h₁) h₂)) u
  let z (i : ℕ × ℕ) : fixedSubspace (P i) :=
    ⟨P i v, (mem_fixedSubspace (P i) _).mpr (trialAnnularProjection_idempotent F hV (i.1+a) i.2 v)⟩
  refine (trialAnnularProjection_sq_summable F hV a v).tsum_le_of_sum_le fun D => ?_
  let w := ∑ i ∈ D, P i v
  have hw : ‖w‖ ^ 2 = ∑ i ∈ D, ‖P i v‖ ^ 2 :=
    (fixedSubspaces_orthogonal P hAdj hDisj).norm_sum z D
  have hinner (i : ℕ × ℕ) : ⟪P i v, v⟫_ℂ = ⟪P i v, P i v⟫_ℂ := calc
    _ = ⟪P i (P i v), v⟫_ℂ := by
      rw [show P i (P i v) = P i v from trialAnnularProjection_idempotent F hV (i.1+a) i.2 v]
    _ = _ := by rw [← (P i).adjoint_inner_right, hAdj]
  have hRe : (⟪w, v⟫_ℂ).re = ‖w‖ ^ 2 := by
    simp only [w, sum_inner, hinner, inner_self_eq_norm_sq_to_K,
      Complex.re_sum, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
    exact hw.symm
  have h := (Complex.re_le_norm ⟪w,v⟫_ℂ).trans (norm_inner_le_norm w v)
  rw [hRe, pow_two] at h
  have hn : ‖w‖ ≤ ‖v‖ := by
    by_cases hz : ‖w‖ = 0
    · exact hz.symm ▸ norm_nonneg v
    · exact (mul_le_mul_iff_right₀ ((norm_nonneg _).lt_of_ne' hz)).mp h
  exact hw.symm.trans_le (pow_le_pow_left₀ (norm_nonneg _) hn 2)

end QG.Scalar.Scattering
