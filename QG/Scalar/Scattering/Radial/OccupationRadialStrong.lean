import QG.Scalar.Scattering.Radial.OccupationRadialIntertwine
import Mathlib.Order.Filter.AtTopBot.Field

/-! The fixed-width and star free limits on the entire realized Fock space. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

variable {H : Hilbert} {hbar : ℝ}

/-- Orthogonal projection onto occupations of at least two. -/
def fockHighCountProjection (F : Fock H hbar) : Op H := F.number.P (Set.Ici 2)

theorem fockHighCountProjection_sq (F : Fock H hbar) :
    fockHighCountProjection F * fockHighCountProjection F = fockHighCountProjection F := by
  unfold fockHighCountProjection
  rw [← F.number.inter _ _ measurableSet_Ici measurableSet_Ici, Set.inter_self]

theorem fockHighCountProjection_selfAdjoint (F : Fock H hbar) :
    IsSelfAdjoint (fockHighCountProjection F) := F.number.symm _ measurableSet_Ici

theorem fockHighCountProjection_wave_low (F : Fock H hbar) {n : ℕ} (hn : n < 2) (v : H.E) :
    F.wave n (fockHighCountProjection F v) =ᵐ[volume] 0 := by
  change ∀ᵐ k ∂volume, F.wave n (fockHighCountProjection F v) k = 0
  have hcast : (n : ℝ) < 2 := by exact_mod_cast hn
  simpa only [fockHighCountProjection, Set.mem_Ici, ite_eq_right (not_le.mpr hcast)] using
    F.count (Set.Ici 2) measurableSet_Ici n v

theorem fockHighCountProjection_wave_high (F : Fock H hbar) {n : ℕ} (hn : 2 ≤ n) (v : H.E) :
    F.wave n (fockHighCountProjection F v) =ᵐ[volume] F.wave n v := by
  change ∀ᵐ k ∂volume, F.wave n (fockHighCountProjection F v) k = F.wave n v k
  have hcast : (2 : ℝ) ≤ n := by exact_mod_cast hn
  simpa only [fockHighCountProjection, Set.mem_Ici, ite_eq_left hcast] using
    F.count (Set.Ici 2) measurableSet_Ici n v

variable {c : Constants} {x : Realized c} {ϑ : Cutoff} {width : ℕ → Option ℝ}

/-- The free conjugate uses the realized Fock evolution at both endpoints. -/
def occupationRadialFreeConjugate (T : Carrier x ϑ width) (t : ℝ) : Op x.H :=
  x.F.free (-t) ∘L T.op ∘L x.F.free t

private theorem occupationRadialFreeConjugate_wave_low (T : Carrier x ϑ width) (t : ℝ)
    {n : ℕ} (hn : n < 2) (v : x.H.E) :
    x.F.wave n (occupationRadialFreeConjugate T t v) =ᵐ[volume] 0 := by
  have hflight := fock_energy_bounded_wave x.F (Recognition.forwardBB c.hbar (-t)) n
    (T.op (x.F.free t v))
  filter_upwards [hflight, T.wave_small hn (x.F.free t v)] with k hk hzero
  change x.F.wave n (x.F.free (-t) (T.op (x.F.free t v))) k = 0
  change x.F.wave n (x.F.free (-t) (T.op (x.F.free t v))) k = _ at hk
  rw [hk, hzero, Pi.zero_apply, smul_zero]

private theorem occupationFockRestLp_projection (c : Constants) (ϑ : Cutoff) (F : Fock H c.hbar)
    (n : ℕ) (i : Spins (2+n)) (v : H.E) :
    occupationFockRestLp c ϑ F n i (fockHighCountProjection F v) =
      occupationFockRestLp c ϑ F n i v := by
  apply Lp.ext
  have hw := fockHighCountProjection_wave_high F (by omega : 2 ≤ 2+n) v
  have he := ae_occupationRestWave_invariant_congr c ϑ n hw
  have hi : (fun z : OccupationLogMassSpace n => restWave ϑ z.1.1 z.1.2
      (invariant c (F.wave (2+n) (fockHighCountProjection F v))) z.2 i) =ᵐ[occupationLogMassProduct n]
      (fun z => restWave ϑ z.1.1 z.1.2 (invariant c (F.wave (2+n) v)) z.2 i) :=
    he.mono fun _ h => congrFun h i
  exact (occupationFockRestLp_ae c ϑ F n i (fockHighCountProjection F v)).trans
    (hi.trans (occupationFockRestLp_ae c ϑ F n i v).symm)

/-- The realized conjugate becomes the exact product conjugate at time `t / hbar`. -/
theorem occupationFockRestLp_freeConjugate (T : Carrier x ϑ width)
    (hscreen : OccupationRadialRestScreen x ϑ width) (n : ℕ) (i : Spins (2+n))
    (t : ℝ) (v : x.H.E) :
    occupationFockRestLp c ϑ x.F n i (occupationRadialFreeConjugate T t v) =
      productRadialConjugate ϑ measurable_fst (radialWidthOperator ϑ (width (2+n)))
        (t / c.hbar) (occupationFockRestLp c ϑ x.F n i v) := by
  simp only [occupationRadialFreeConjugate, ContinuousLinearMap.comp_apply,
    occupationFockRestLp_free, occupationFockRestLp_carrier T hscreen, productRadialConjugate, neg_div]

private def occupationRadialBound (ϑ : Cutoff) : ℝ :=
  max (radialMultiplierBound ϑ) (Real.sqrt 3 * starLocalBound ϑ)

private theorem radialWidthOperator_uniform_bound (ϑ : Cutoff) (w : Option ℝ) :
    ‖radialWidthOperator ϑ w‖ ≤ occupationRadialBound ϑ := by
  cases w with
  | none => exact (starRadialOperator_norm_le ϑ).trans (le_max_right _ _)
  | some w => exact (radialFourierOperator_norm_le ϑ w).trans (le_max_left _ _)

private theorem occupationRadialFreeConjugate_sector_bound (T : Carrier x ϑ width)
    (hscreen : OccupationRadialRestScreen x ϑ width) (t : ℝ) (n : ℕ) (v : x.H.E) :
    (sectorInner (x.F.wave n (occupationRadialFreeConjugate T t v))
      (x.F.wave n (occupationRadialFreeConjugate T t v))).re ≤
      occupationRadialBound ϑ ^ 2 * (sectorInner (x.F.wave n v) (x.F.wave n v)).re := by
  by_cases hn : n < 2
  · have he := occupationRadialFreeConjugate_wave_low T t hn v
    rw [Boson.sectorInner_congr he he, sectorInner_diag_re (0 : Sector n)]
    simpa only [Pi.zero_apply, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero,
      integral_zero] using mul_nonneg (sq_nonneg (occupationRadialBound ϑ)) (sectorInner_diag_nonneg (x.F.wave n v))
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 + m := ⟨n - 2, by omega⟩
    rw [occupationFockRestLp_sector_diag c ϑ x.F m (occupationRadialFreeConjugate T t v),
      occupationFockRestLp_sector_diag c ϑ x.F m v, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    rw [occupationFockRestLp_freeConjugate T hscreen, productRadialConjugate,
      (productRadialPhase ϑ measurable_fst _).norm_map]
    set R := radialProductOperator ((volume : Measure Space3).prod (occupationRestMeasure m))
      (radialWidthOperator ϑ (width (2+m)))
    refine (R.le_opNorm _).trans ?_
    rw [(productRadialPhase ϑ measurable_fst _).norm_map]
    exact mul_le_mul_of_nonneg_right ((norm_radialProductOperator_le _).trans
      (radialWidthOperator_uniform_bound ϑ _)) (norm_nonneg _)

private theorem signed_highCount_wave_low (F : Fock H hbar) (s : ℂ) {n : ℕ} (hn : n < 2) (v : H.E) :
    F.wave n (s • fockHighCountProjection F v) =ᵐ[volume] 0 := by
  let C : Boson.Sectors H := ⟨F.wave, F.valid, F.inner, F.full⟩
  exact (C.wave_smul n s (fockHighCountProjection F v)).trans
    ((fockHighCountProjection_wave_low F hn v).mono fun k hk => by
      change s • F.wave n (fockHighCountProjection F v) k = 0
      rw [hk, Pi.zero_apply, smul_zero])

private theorem signed_highCount_sector_bound (F : Fock H hbar) (s : ℂ) (hs : ‖s‖ = 1)
    (n : ℕ) (v : H.E) :
    (sectorInner (F.wave n (s • fockHighCountProjection F v))
      (F.wave n (s • fockHighCountProjection F v))).re ≤
      (sectorInner (F.wave n v) (F.wave n v)).re := by
  let C : Boson.Sectors H := ⟨F.wave, F.valid, F.inner, F.full⟩
  by_cases hn : n < 2
  · have he := signed_highCount_wave_low F s hn v
    rw [Boson.sectorInner_congr he he, sectorInner_diag_re (0 : Sector n)]
    simpa only [Pi.zero_apply, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero,
      integral_zero] using sectorInner_diag_nonneg (F.wave n v)
  · have he := (C.wave_smul n s (fockHighCountProjection F v)).trans
      ((fockHighCountProjection_wave_high F (by omega) v).const_smul s)
    rw [Boson.sectorInner_congr he he, sectorInner_diag_re, sectorInner_diag_re]
    apply le_of_eq
    apply integral_congr_ae
    exact ae_of_all _ fun k => by simp only [Pi.smul_apply, norm_smul, hs, one_mul]

private theorem productRadialWidthOperator_free_conjugates (ϑ : Cutoff) {w : Option ℝ}
    (hw : WidthValid w) (outgoing : Bool) {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : X → Space3} (hp : Measurable p) (a : RadialProductL2 μ) :
    Tendsto (fun t => productRadialConjugate ϑ hp (radialWidthOperator ϑ w) t a)
      (if outgoing then atTop else atBot)
      (𝓝 ((if outgoing then Complex.I else -Complex.I) • a)) := by
  cases w with
  | none => exact productStarRadialOperator_free_conjugates ϑ hp outgoing a
  | some w => exact productRadialFourierOperator_free_conjugates ϑ hp hw.1 outgoing a

/-- For one realized carrier with screened product outputs, both exact free conjugates
converge strongly to the signed imaginary multiple of the high-count projection. -/
theorem occupationRadialCarrier_free_conjugates (T : Carrier x ϑ width)
    (hscreen : OccupationRadialRestScreen x ϑ width) (outgoing : Bool) (v : x.H.E) :
    Tendsto (fun t => occupationRadialFreeConjugate T t v)
      (if outgoing then atTop else atBot)
      (𝓝 ((if outgoing then Complex.I else -Complex.I) • fockHighCountProjection x.F v)) := by
  let l : Filter ℝ := if outgoing then atTop else atBot
  let s : ℂ := if outgoing then Complex.I else -Complex.I
  let B : Op x.H := s • fockHighCountProjection x.F
  change Tendsto (fun t => occupationRadialFreeConjugate T t v) l (𝓝 (B v))
  have hs : ‖s‖ = 1 := by cases outgoing <;> simp [s, Complex.norm_I]
  have hscale : Tendsto (fun t : ℝ => t / c.hbar) l l := by
    cases outgoing
    · exact (tendsto_id : Tendsto (fun t : ℝ => t) atBot atBot).atBot_div_const c.quantum
    · exact (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop).atTop_div_const c.quantum
  refine fock_tendsto_of_sector_bounds (B := B) (C := occupationRadialBound ϑ) (D := 1)
    x.F v (Eventually.of_forall fun t n => occupationRadialFreeConjugate_sector_bound T hscreen t n v)
    (fun n => ?_) (fun n => ?_)
  · simpa only [B, smul_apply, one_pow, one_mul] using
      signed_highCount_sector_bound x.F s hs n v
  · by_cases hn : n < 2
    · have hzero (t : ℝ) : x.F.wave n (occupationRadialFreeConjugate T t v) - x.F.wave n (B v) =ᵐ[volume] 0 := by
        have h₁ := occupationRadialFreeConjugate_wave_low T t hn v
        have h₂ : x.F.wave n (B v) =ᵐ[volume] 0 := signed_highCount_wave_low x.F s hn v
        exact (h₁.sub h₂).trans (Eventually.of_forall fun k => by simp)
      have hdiag (t : ℝ) := congrArg Complex.re (Boson.sectorInner_congr (hzero t) (hzero t))
      simp only [sectorInner_diag_re (0 : Sector n), Pi.zero_apply, norm_zero,
        zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero, integral_zero] at hdiag
      simpa only [hdiag] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) l (𝓝 0))
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 + m := ⟨n - 2, by omega⟩
      have hchart (i : Spins (2+m)) : Tendsto
          (fun t => occupationFockRestLp c ϑ x.F m i (occupationRadialFreeConjugate T t v)) l
          (𝓝 (occupationFockRestLp c ϑ x.F m i (B v))) := by
        have hp := (productRadialWidthOperator_free_conjugates ϑ (T.widthValid (2+m)) outgoing
          measurable_fst (occupationFockRestLp c ϑ x.F m i v)).comp hscale
        change Tendsto (fun t => productRadialConjugate ϑ measurable_fst
          (radialWidthOperator ϑ (width (2+m))) (t / c.hbar) (occupationFockRestLp c ϑ x.F m i v))
          l (𝓝 (s • occupationFockRestLp c ϑ x.F m i v)) at hp
        simpa only [occupationFockRestLp_freeConjugate T hscreen,
          B, smul_apply, map_smul, occupationFockRestLp_projection] using hp
      have hdiag (t : ℝ) :
          (sectorInner (x.F.wave (2+m) (occupationRadialFreeConjugate T t v) - x.F.wave (2+m) (B v))
            (x.F.wave (2+m) (occupationRadialFreeConjugate T t v) - x.F.wave (2+m) (B v))).re =
          ∑ i, ‖occupationFockRestLp c ϑ x.F m i (occupationRadialFreeConjugate T t v) -
            occupationFockRestLp c ϑ x.F m i (B v)‖ ^ 2 := by
        have hsub := fock_wave_sub x.F (2+m) (occupationRadialFreeConjugate T t v) (B v)
        rw [← Boson.sectorInner_congr hsub hsub, occupationFockRestLp_sector_diag c ϑ x.F]
        simp only [map_sub]
      simp only [hdiag]
      have hnrm (i : Spins (2+m)) := ((tendsto_iff_dist_tendsto_zero.mp (hchart i)).pow 2)
      simpa only [dist_eq_norm, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero] using
        (tendsto_finsetSum Finset.univ fun i _ => hnrm i)

end QG.Scalar.Scattering
