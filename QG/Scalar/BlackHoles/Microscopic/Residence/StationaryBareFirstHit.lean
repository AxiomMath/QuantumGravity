import QG.Scalar.BlackHoles.Microscopic.Residence.StationarySelectedFirstHit
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryLogicalResidenceSelection

/-! The two first-hit tests on the original ordinary walk supply its
actual vacuum-loaded terminal decomposition at the early visit. -/

noncomputable section

open Finset QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical InnerProductSpace Matrix

namespace QG.Scalar.Microscopic.StationaryFirstZeroSelection

open StationaryUpperResidence StationaryFirstZeroTrace StationaryFirstZeroEffect
open private Body Q q_past norm_sum_sq evolved_firstZero_orthogonal upperStep_iterate_norm_le
  from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryUpperResidence
open private load S load_norm_sq load_orthogonal recordWave prefixRecord prefixRecord_norm prefixRecord_orthogonal
  prefixColumn prefixCoefficient installTuple_mix rootRecord rootRecord_wave rootRecord_norm_sq Q_load
  bodyBasis load_bodyBasis mulVec_bodyBasis from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstZeroTrace
open private vacuum_past U from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstArrival
open private coefficient_of_matchingMixers from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstZeroSelection

variable {s : IdleLaw.Setting} {c : Constants} (x : Realized c) (H : Harmonics)
  {F : Barrier} {d : Mesh s} {initial : ℕ} (A : Allocation d) (root : UpperLevel (d := d) initial)
  (G G' : StationaryContactData d) (E : ExteriorFallbackMargins d)

private theorem cutoff_upper_norm (i : Fin (dimension d root.val)) (N : ℕ) :
    let v := visitBody d x.H root.val i x.o
    ‖StationaryFirstArrival.upper x H G' A F E v N‖ ≤
      ‖noZero x H G' A F E (Q x H v) N‖ +
        Real.sqrt (∑ j ∈ Finset.range N, ‖firstZero x H G' A F E (Q x H v) j‖ ^ 2) := by
  let v := visitBody d x.H root.val i x.o
  let w := Q x H v
  let K := upperStep x H G' A F E
  let u (j : ℕ) := K^[N-1-j] (firstZero x H G' A F E w j)
  have hp : w ∈ visitBodySpace x H d (1 ≤ ·) :=
    q_past x H (StationaryFirstArrival.initial_past x H root.val i)
  have ho (j : ℕ) (hj : j ∈ Finset.range N) (k : ℕ) (hk : k ∈ Finset.range N) (hn : j ≠ k) :
      ⟪u j, u k⟫_ℂ = 0 := by
    rcases lt_or_gt_of_ne hn with hjk | hkj
    · exact evolved_firstZero_orthogonal x H G' A F E hp hjk (Finset.mem_range.mp hk)
    · rw [← inner_conj_symm, show ⟪u k, u j⟫_ℂ = 0 from
        evolved_firstZero_orthogonal x H G' A F E hp hkj (Finset.mem_range.mp hj), map_zero]
  have hz : ‖∑ j ∈ Finset.range N, u j‖ ^ 2 ≤
      ∑ j ∈ Finset.range N, ‖firstZero x H G' A F E w j‖ ^ 2 := by
    rw [norm_sum_sq x _ u ho]
    exact Finset.sum_le_sum fun j _ =>
      pow_le_pow_left₀ (norm_nonneg _) (upperStep_iterate_norm_le x H G' A F E _ _) 2
  have hz' := (Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).mpr hz
  change ‖StationaryFirstArrival.upper x H G' A F E v N‖ ≤ _
  rw [StationaryFirstArrival.upper_iterate]
  change ‖K^[N] w‖ ≤ ‖noZero x H G' A F E w N‖ + _
  rw [show K^[N] w = _ from expand x H G' A F E w N]
  exact (norm_add_le _ _).trans (add_le_add le_rfl hz')

/-- The literal vacuum-loaded ordinary survivor has the full Haar
survival effect as its squared norm, with unit entrance normalization. -/
theorem bare_noZero_norm_sq_of_matchingMixers
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (z : MixerTuple (LevelDimension (d := d) (initial := initial)))
    (hmix : ∀ m : UpperLevel (d := d) initial, G'.mix m.val = (z m).val)
    (i : Fin (dimension d root.val)) (N : ℕ) :
    let v := visitBody d x.H root.val i x.o
    ‖noZero x H G' A F E (Q x H v) N‖ ^ 2 =
      (dotProduct (star (bodyBasis i)) (survivalEffect A root (F := F) G E N z *ᵥ bodyBasis i)).re := by
  let u := rootRecord x H G'
  have hq : Q x H (visitBody d x.H root.val i x.o) =
      load x root.val (bodyBasis i) (recordWave x H G'.spacing_pos u) := by
    rw [show recordWave x H G'.spacing_pos u = x.o from rootRecord_wave x H G']
    rw [← load_bodyBasis x root.val i x.o, Q_load x H _ _ (vacuum_past x H (d := d)),
      ite_eq_right root.property.2.2]
  dsimp only
  rw [hq, noZero_prefix_sum x H A root G' E hsep, norm_sum_sq x,
    survivalEffect_quadratic A root G E N z]
  · apply Finset.sum_congr rfl
    intro p _
    dsimp only [prefixColumn]
    rw [load_norm_sq, ((S (d := d) x H G'.spacing_pos).V _).norm_map, prefixRecord_norm,
      show ‖u.val‖ ^ 2 = 1 from rootRecord_norm_sq x H G', mul_one,
      coefficient_of_matchingMixers A root G E G' z hmix,
      coefficient_of_matchingMixers A root G E (installTuple G z) z (installTuple_mix G z)]
  · intro p _ q _ hpq
    apply load_orthogonal x
    change ⟪(S (d := d) x H G'.spacing_pos).V _ _, (S (d := d) x H G'.spacing_pos).V _ _⟫_ℂ = 0
    rw [LinearIsometry.inner_map_map]
    exact prefixRecord_orthogonal x H G'.spacing_pos A root u N p q hpq

/-- Including the original microscopic basis among the two coherent
menus gives the canonical early terminal cutoff on the same gates.
The first-zero and strict-survival errors are paid separately. -/
theorem bare_terminalCutoff_of_firstHitMenu
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (N : ℕ) (hN : N + 1 ≤ root.val + 1) {p : ℝ}
    (hslots : Real.sqrt (((N+1 : ℕ) : ℝ) + 1) ≤ r s.1 ^ p)
    (J : Finset ℕ) (hJ : ∀ m : UpperLevel (d := d) initial, m.val ∈ J)
    (z : MixerTuple (fun j : J => dimension d j.val)) (hmix : ∀ j : J, G'.mix j.val = (z j).val)
    {ι : Type} [Fintype ι] [Nonempty ι]
    (rows : ι → EuclideanSpace ℂ (Fin (dimension d root.val)))
    (hbasis : ∀ i : Fin (dimension d root.val), ∃ j, rows j = ket i)
    {t₀ t₁ : ℝ} (ht₁ : 0 ≤ t₁)
    (hfirst : logicalMenuError x H A root (F := F) G E J hJ rows z ≤ t₀)
    (hsurv : survivalMenuError A root (F := F) G E N J hJ rows z ≤ t₁)
    (hprice : Real.sqrt t₀ + Real.sqrt t₁ ≤ r s.1 ^ (-Real.log (Real.log (r s.1))) / 2) :
    StationaryTerminalCutoff x H (U x H G' A F E) root.val (N+1) p := by
  apply StationaryFirstArrival.terminalCutoff x H G' A F E root.val (N+1) hslots
  intro i
  obtain ⟨j, hj⟩ := hbasis i
  let v := visitBody d x.H root.val i x.o
  let u := WithLp.ofLp (rows j)
  have hu : u = bodyBasis i := by
    change WithLp.ofLp (rows j) = _
    rw [hj]
    funext k
    simp [ket, EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply, bodyBasis]
  have hfirst' := logicalEffect_le_of_menuError x H A root G E J hJ hsep rows z G' hmix hfirst j
  change (dotProduct (star u) (effect x H G' A F E root.val (root.val+1) *ᵥ u)).re ≤ t₀ at hfirst'
  have hdiag (M : Matrix (Fin (dimension d root.val)) (Fin (dimension d root.val)) ℂ) :
      dotProduct (star (bodyBasis i)) (M *ᵥ bodyBasis i) = M i i := by
    simp [dotProduct, bodyBasis, apply_ite, mulVec_bodyBasis]
  rw [hu, hdiag, effect_diagonal] at hfirst'
  have hz : (∑ n ∈ Finset.range (N+1), ‖firstZero x H G' A F E (Q x H v) n‖ ^ 2) ≤ t₀ :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN) (fun _ _ _ => sq_nonneg _)).trans hfirst'
  have hsurv' := survivalEffect_le_of_menuError A root G E N J hJ rows z hsurv j
  change (dotProduct (star u) (survivalEffect A root (F := F) G E (N+1)
    (restrictMenuTuple J hJ z) *ᵥ u)).re ≤ t₁ at hsurv'
  have he := bare_noZero_norm_sq_of_matchingMixers (F := F) x H A root G G' E hsep
    (restrictMenuTuple J hJ z) (fun m => hmix ⟨m.val, hJ m⟩) i (N+1)
  rw [hu, ← he] at hsurv'
  have hnorm := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    (by rwa [Real.sq_sqrt ht₁] : ‖noZero x H G' A F E (Q x H v) (N+1)‖ ^ 2 ≤ (Real.sqrt t₁)^2)
  exact (cutoff_upper_norm (F := F) x H A root G' E i (N+1)).trans
    ((add_le_add hnorm (Real.sqrt_le_sqrt hz)).trans ((add_comm _ _).le.trans hprice))

end QG.Scalar.Microscopic.StationaryFirstZeroSelection
