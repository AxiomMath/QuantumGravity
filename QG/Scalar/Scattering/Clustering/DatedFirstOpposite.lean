import QG.Scalar.Scattering.DatedPackets.DatedAnnularRows
import QG.Scalar.Scattering.DatedPackets.DatedScalarBranches
import QG.Scalar.Scattering.Clustering.FastConversionTimed

/-! The two first flight coefficients are spin-orthogonal to the opposite trial packets. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields Canonical

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T B : Op x.H}
    {cut : ShearCut} {D : RareGapCut} {E r R a M ρ : ℝ}
    {Γ : Fin 2 → Spectrum x.H} {b : ℕ}

open private flight_count_inject from QG.Scalar.Scattering.DatedPackets.DatedGapFirst
open private spinTensorCount from QG.Scalar.Scattering.PairComparison.PairShiftProject

/-- The upper annulus radius bounds the energy of every positively dilated trial. -/
theorem DatedActive.trial (h : DatedActive p S T B cut D E r R a⁻¹)
    (hF : x.F = S.fock c.hbar) {n : ℕ} (hn : n ≤ 3)
    {u : Sector n} (hu : Ordered (cartesian c u)) (hp : DatedBand r R (cartesian c u)) :
    boundedEnergy x E (p.trial a u) := by
  let cap := (n : ℝ) * c.hbar * R
  have hCap : boundedEnergy x cap (p.inject n u) := by
    apply (boundedEnergy_iff cap _).mpr
    intro m
    by_cases hm : m = n
    · subst m
      have hBand (σ : Equiv.Perm (Fin n)) : ∀ᵐ k : Shell n ∂volume,
          cartesian c u (k ∘ σ) ≠ 0 → ∀ i, ‖(k ∘ σ) i‖ ∈ Set.Icc r R :=
        (shell_perm_preserving σ).quasiMeasurePreserving.ae hp.band
      filter_upwards [p.same n u hu, ae_all_iff.mpr hBand] with k hk hBands hHigh
      have hZero (σ : Equiv.Perm (Fin n)) : cartesian c u (k ∘ σ) = 0 := by
        by_contra hNonzero
        have hLeg (i : Fin n) : ‖k i‖ ≤ R := by
          simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
            (hBands σ hNonzero (σ.symm i)).2
        apply hHigh.not_ge
        calc
          (freeTotal c.hbar k).1 = ∑ i, c.hbar * ‖k i‖ := by
            simp only [freeTotal, Prod.fst_sum, Prod.smul_fst, smul_eq_mul]
          _ ≤ ∑ _i : Fin n, c.hbar * R :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hLeg i) c.quantum.le
          _ = cap := by simp [cap, mul_assoc]
      rw [hk]
      funext s
      simp only [symmetrize, hZero, Pi.zero_apply, Finset.sum_const_zero, zero_div]
    · filter_upwards [p.others n u hu m (Ne.symm hm)] with k hk _
      exact hk
  rw [fastConversion_trial_dilate p (inv_pos.mp h.pos) u hu]
  have hRescaled : boundedEnergy x (cap / a⁻¹) (x.F.scaling a⁻¹ (p.inject n u)) := by
    have he := rareReturn_reached_comoving_cap S hF h.pos cap (x.F.scaling a⁻¹ (p.inject n u))
    rwa [LinearIsometryEquiv.symm_apply_apply, hCap, eq_comm] at he
  apply boundedEnergy_mono _ hRescaled
  simpa only [cap, mul_div_assoc] using h.energy n hn

private theorem datedFirst_trial_pair (hF : x.F = S.fock c.hbar) (ha : 0 < a)
    {n : ℕ} {u : Sector n} (hu : Ordered (cartesian c u)) (y : x.H.E) :
    ⟪p.trial a u,y⟫_ℂ = (a : ℂ) *
      sectorInner (symmetrize (cartesian c u))
        (x.F.wave n (datedDivided x a (orderedCount S n y))) := by
  have hCount : orderedCount S n (p.trial a u) = p.trial a u :=
    flight_count_inject p hF (ordered_rescale c a ha u hu)
  let d := datedDivided x a (orderedCount S n y)
  calc
    _ = ⟪p.trial a u, orderedCount S n y⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, orderedCount_adjoint, hCount]
    _ = ⟪x.F.scaling a⁻¹ (p.inject n u), (a : ℂ) • x.F.scaling a⁻¹ d⟫_ℂ :=
      congrArg₂ (inner ℂ) (fastConversion_trial_dilate p ha u hu)
        (datedDivided_scale x ha (orderedCount S n y)).symm
    _ = (a : ℂ) * ⟪p.inject n u,d⟫_ℂ := by
      rw [inner_smul_right, LinearIsometryEquiv.inner_map_map]
    _ = _ := by
      congr 1
      rw [← (x.F.inner _ _).tsum_eq, tsum_eq_single n]
      · exact sectorInner_congr (p.same n u hu) EventuallyEq.rfl
      · intro m hm
        rw [sectorInner_congr (p.others n u hu m (Ne.symm hm)) EventuallyEq.rfl]
        simp [sectorInner]

private theorem datedFirst_symmetrize_support {n : ℕ} {u : Sector n} {P : Spins n → Prop}
    (hPerm : ∀ (σ : Equiv.Perm (Fin n)) s, P (s ∘ σ) → P s)
    (h : ∀ k s, u k s ≠ 0 → P s) {k : Shell n} {s : Spins n}
    (hs : symmetrize (cartesian c u) k s ≠ 0) : P s := by
  have hSum : (∑ σ : Equiv.Perm (Fin n), cartesian c u (k ∘ σ) (s ∘ σ)) ≠ 0 :=
    fun he => hs (by simp only [symmetrize, he, zero_div])
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hSum
  exact hPerm σ s (h (c.hbar • (k ∘ σ)) (s ∘ σ) fun hZero =>
    hσ (by simp only [cartesian, hZero, zero_div]))

private theorem datedFirst_sector_zero {n : ℕ} {F G : Sector n}
    (h : ∀ k s, F k s ≠ 0 → G k s = 0) : sectorInner F G = 0 := by
  apply integral_eq_zero_of_ae
  refine Eventually.of_forall fun k => Finset.sum_eq_zero fun s _ => ?_
  by_cases hz : F k s = 0
  · simp [hz]
  · simp [h k s hz]

/-- The first scalar and tensor coefficients vanish against the opposite trials
at independent dates on the common annulus. -/
theorem DatedActive.first_opposite (h : DatedActive p S T B cut D E r R a⁻¹)
    (hB : DatedGapSum x S Γ b E B) (hb : 1 ≤ b) (hF : x.F = S.fock c.hbar)
    {i : Fin 2 → MarkKind} {j : Fin 3 → MarkKind}
    (C : DatedFlightColumns z S T i) (C' : DatedFlightColumns z S T j)
    (P : DatedResidueMaps z i M ρ) (P' : DatedResidueMaps z j M ρ)
    (t s : ℝ) {u : Sector 2} {v : Sector 3}
    (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v))
    (hsc : ScalarPair u) (hten : TensorTriple v) (hr : 0 < r) (hR : 0 < R)
    (hp : DatedBand r R (cartesian c u)) (hp' : DatedBand r R (cartesian c v)) :
    ⟪p.trial a v, C.coefficient Γ P t (rescalePacket a u) 1⟫_ℂ = 0 ∧
      ⟪C'.coefficient Γ P' s (rescalePacket a v) 1, p.trial a u⟫_ℂ = 0 := by
  have ha := inv_pos.mp h.pos
  have hRowU := h.scalar_packet hB hb hF C P t hu hsc hp (h.trial hF (by decide) hu hp)
  have hRowV := h.tensor_packet hB hb hF C' P' s hv hten hr hR hp' (h.trial hF (by decide) hv hp')
  constructor
  · rw [datedFirst_trial_pair hF ha hv, sectorInner_congr EventuallyEq.rfl hRowU]
    suffices sectorInner (symmetrize (cartesian c v))
        (datedScalarRow c cut D a⁻¹ (a*t) i (cartesian c u)) = 0 by rw [this, mul_zero]
    refine datedFirst_sector_zero fun k d hne => ?_
    have hs : ∀ i, d i ≠ sc := datedFirst_symmetrize_support
      (P := fun d => ∀ i, d i ≠ sc)
      (fun σ d h i => by
        simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h (σ.symm i))
      (fun k d hnz i hi => hnz (hten k d ⟨i, hi⟩)) hne
    have hCount : spinTensorCount d = 3 := by simp [spinTensorCount, hs]
    by_contra hNonzero
    have hOne := datedScalarRow_spin c cut D a⁻¹ (a*t) i (cartesian c u) k d hNonzero
    omega
  · have hPair : ⟪p.trial a u, C'.coefficient Γ P' s (rescalePacket a v) 1⟫_ℂ = 0 := by
      rw [datedFirst_trial_pair hF ha hu, sectorInner_congr EventuallyEq.rfl hRowV]
      suffices sectorInner (symmetrize (cartesian c u))
          (datedTensorRow c cut D a⁻¹ (a*s) j (cartesian c v)) = 0 by rw [this, mul_zero]
      refine datedFirst_sector_zero fun k d hne => ?_
      have hs : allScalar d := datedFirst_symmetrize_support
        (P := allScalar)
        (fun σ d h i => by
          simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h (σ.symm i))
        (fun k d hnz => by_contra fun hd => hnz (hsc k d hd)) hne
      have hMask : ∃ i, d i = sc := ⟨0, hs 0⟩
      simp only [datedTensorRow, datedTensorIntegral, datedTensorWeight, ite_eq_left hMask,
        fastTensorBranch, fastTensorKernel, zero_mul, zero_add, mul_zero, integral_zero,
        Finset.sum_const_zero]
    simpa only [inner_conj_symm, map_zero] using congrArg (starRingEnd ℂ) hPair

end QG.Scalar.Scattering
