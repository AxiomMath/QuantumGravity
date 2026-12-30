import QG.Boson.Ordinary

/-! The first ordinary kick on packets with no occupied leg in its band.
The coherent transform separates the incident packet from the added band. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson

variable {H : Hilbert}

theorem expVec_pair_eq_of_wave_outside (S : Sectors H) {V : Set Space3}
    {g h : Amp} (hg : Amplitude g) (hh : Amplitude h) (he : ∀ᵐ k ∂volume, k ∉ V → g k = h k)
    {v : H.E} (hv : ∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n v k σ ≠ 0 → ∀ j, k j ∉ V) :
    ⟪S.expVec g,v⟫_ℂ = ⟪S.expVec h,v⟫_ℂ := by
  rw [← (S.inner (S.expVec g) v).tsum_eq, ← (S.inner (S.expVec h) v).tsum_eq]
  apply tsum_congr
  intro n
  unfold sectorInner
  apply integral_congr_ae
  have hn : ∀ᵐ k : Shell n ∂volume, ∀ j, k j ∉ V → g (k j) = h (k j) :=
    ae_all_iff.mpr fun j =>
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure Space3)) j).ae he
  filter_upwards [S.exponential hg n, S.exponential hh n, hv n, hn] with k hkg hkh hkv hk
  rw [hkg, hkh]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hs : S.wave n v k σ = 0
  · simp [hs]
  · congr 2
    unfold exponentialSector
    congr 1
    exact Finset.prod_congr rfl fun j _ => congrFun (hk j (hkv σ hs j)) (σ j)

/-- The exact ordinary Weyl action on the coherent transform of a packet
whose legs miss the label's momentum band. The first factor is the
vacuum weight, with all nonvacuum band contributions in the second. -/
theorem sharpReturn_bandVacuum_coherent_pair (S : Sectors H) {V : Set Space3}
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (hfV : ∀ᵐ k ∂volume, k ∉ V → f k = 0)
    {v : H.E} (hv : ∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n v k σ ≠ 0 → ∀ j, k j ∉ V) :
    ⟪S.expVec g,S.displacement f v⟫_ℂ =
      Complex.exp (-pairAmp f f / 2) * Complex.exp (pairAmp g f) * ⟪S.expVec g,v⟫_ℂ := by
  have he : ⟪S.expVec g,S.displacement f v⟫_ℂ =
      ⟪(S.displacement f).symm (S.expVec g),v⟫_ℂ := by
    simpa only [LinearIsometryEquiv.apply_symm_apply] using
      (S.displacement f).inner_map_map ((S.displacement f).symm (S.expVec g)) v
  have hself : pairAmp (-f) (-f) = pairAmp f f := by
    rw [← neg_one_smul ℂ f, pair_smul_left, pair_smul_right]
    simp
  have hcross : pairAmp (-f) g = -pairAmp f g := by
    rw [← neg_one_smul ℂ f, pair_smul_left]
    simp
  have hpair : ⟪S.expVec (-f+g),v⟫_ℂ = ⟪S.expVec g,v⟫_ℂ := by
    apply expVec_pair_eq_of_wave_outside S (amplitude_add (amplitude_neg hf) hg) hg _ hv
    filter_upwards [hfV] with k hk hn
    change -f k + g k = g k
    rw [hk hn, neg_zero, zero_add]
  rw [he,S.displacement_symm hf,S.ordinary (amplitude_neg hf) hg,inner_smul_left,
    shiftCoeff,hself,hcross,sub_neg_eq_add,Complex.exp_add,map_mul,hpair]
  simp [← Complex.exp_conj,pair_conj,map_ofNat]

end QG.Scalar.Fields
