import QG.Scalar.Scattering.Clustering.FastScalarBranch
import QG.Scalar.Scattering.Clustering.FastSplitDates
import QG.Scalar.Scattering.Clustering.FastShiftChannels

/-! Weak convergence of the annular scalar opening branches in Fock space. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel Fields

open private rareSplitGap_continuous rareSplitGap_smul from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private fastScalarBranch_pair_quasi from QG.Scalar.Scattering.Clustering.FastScalarBranch
open private split_phase_integrable from QG.Scalar.Scattering.Clustering.FieldSplitSector

/-- A sharp count-three wave given by finitely many permuted scalar branches
with the physical splitting phases converges weakly at either signed end.
The sector coefficients are taken with respect to product Lebesgue measure. -/
theorem fastScalar_fock {c : Constants} (x : Realized c) (v : ℕ → x.H.E)
    (hNumber : ∀ l, x.F.number.P {3} (v l) = v l)
    (out : Bool) (t : ℕ → ℝ) (ht : Tendsto t atTop (times out))
    (cut : ShearCut) (D : RareGapCut) {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop) {ι : Type} [Fintype ι]
    (g : ι → ℕ → Sector 2) (hg : ∀ b l a, Measurable (fun p => g b l p a)) {B : ι → ℝ}
    (hB : ∀ b l p a, ‖g b l p a‖ ≤ B b)
    (hSupport : ∀ b l p a, g b l p a ≠ 0 → ∀ j, ‖p j‖ ∈ Set.Icc δ R)
    (hCompact : ∀ b (s : ℕ → ℕ), StrictMono s → ∃ r : ℕ → ℕ, StrictMono r ∧
      ∃ g' : Sector 2, ∀ p a, Tendsto (fun l => g b (s (r l)) p a) atTop (𝓝 (g' p a)))
    (σ : ι → Equiv.Perm (Fin 3)) (α β : ι → Spins 3 → ℂ) (i j : ι → Spins 3 → Axis)
    (hWave : ∀ l, ∀ᵐ k ∂volume, ∀ a, x.F.wave 3 (v l) k a =
      ∑ b, cis (t l * rareSplitGap (k (σ b 0), k (σ b 1))) *
        fastScalarBranch c cut D δ R (α b a) (β b a) (i b a) (j b a) (L l) (g b l) (k ∘ σ b)) :
    ∀ w : x.H.E, Tendsto (fun l => ⟪w, v l⟫_ℂ) atTop (𝓝 0) := by
  intro w
  let reindex (b : ι) (k : Shell 3) : Shell 3 := k ∘ σ b
  let phase (b : ι) (l : ℕ) (k : Shell 3) := t l * rareSplitGap (k (σ b 0), k (σ b 1))
  let branch (b : ι) (a : Spins 3) (l : ℕ) :=
    fastScalarBranch c cut D δ R (α b a) (β b a) (i b a) (j b a) (L l) (g b l)
  let coeff (b : ι) (a : Spins 3) (l : ℕ) (k : Shell 3) :=
    conj (x.F.wave 3 w k a) * branch b a l (reindex b k)
  let term (b : ι) (a : Spins 3) (l : ℕ) (k : Shell 3) := cis (phase b l k) * coeff b a l k
  have hTerm (b : ι) (a : Spins 3) :
      (∀ l, Integrable (term b a l)) ∧
      Tendsto (fun l => ∫ k, term b a l k) atTop (𝓝 0) := by
    have hPerm := Boson.shell_perm_preserving (σ b)
    have hQuasi := hPerm.quasiMeasurePreserving
    have hTest := (x.F.valid 3 w).1 a
    obtain ⟨hMeas, M, hM, hBound, hSub⟩ :=
      fastScalar_branch c cut D hδ hR (α b a) (β b a) (i b a) (j b a) L hL
        (g b) (hg b) (hB b) (hSupport b) (hCompact b)
    have hDom : Integrable (fun k => ‖x.F.wave 3 w k a‖ * M (reindex b k)) :=
      hTest.norm.integrable_mul (hM.comp_measurePreserving hPerm)
    have hCoeffMeas (l : ℕ) : AEMeasurable (coeff b a l) volume :=
      hTest.star.aemeasurable.mul ((hMeas l).comp_quasiMeasurePreserving hQuasi)
    have hCoeffBound (l : ℕ) : ∀ᵐ k ∂volume,
        ‖coeff b a l k‖ ≤ ‖x.F.wave 3 w k a‖ * M (reindex b k) := by
      filter_upwards [hQuasi.ae (hBound l)] with k hk
      dsimp only [coeff]
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left hk (norm_nonneg _)
    have hPhaseMeas (l : ℕ) : Measurable (phase b l) :=
      (rareSplitGap_continuous.measurable.comp
        ((measurable_pi_apply (σ b 0)).prodMk (measurable_pi_apply (σ b 1)))).const_mul _
    refine ⟨fun l => split_phase_integrable (hPhaseMeas l)
      (hDom.mono' (hCoeffMeas l).aestronglyMeasurable (hCoeffBound l)), ?_⟩
    refine fastSplit_dilation (phase b) hPhaseMeas ?_ ?_ (coeff b a)
      hCoeffMeas hDom hCoeffBound ?_
    · intro l q hq k
      change t l * rareSplitGap (q • (k (σ b 0), k (σ b 1))) =
        q * (t l * rareSplitGap (k (σ b 0), k (σ b 1)))
      rw [rareSplitGap_smul hq.le]
      ring
    · filter_upwards [hQuasi.ae (fastScalarBranch_pair_quasi.ae rareSplitGap_pos_ae)] with k hk
      cases out
      · exact (ht.atBot_mul_const hk).mono_right atBot_le_cocompact
      · exact (ht.atTop_mul_const hk).mono_right atTop_le_cocompact
    · intro s hs
      obtain ⟨r, hr, h, hh⟩ := hSub s hs
      exact ⟨r, hr, fun k => conj (x.F.wave 3 w k a) * h (reindex b k),
        (hQuasi.ae hh).mono fun _ hk => tendsto_const_nhds.mul hk⟩
  have hSum : Tendsto (fun l => ∑ a : Spins 3, ∑ b, ∫ k, term b a l k) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun a _ =>
        tendsto_finsetSum Finset.univ (fun b _ => (hTerm b a).2))
  refine hSum.congr fun l => ?_
  rw [← (x.F.inner w (v l)).tsum_eq, tsum_eq_single 3]
  · have hIntegral (a : Spins 3) :
        (∑ b, ∫ k, term b a l k) = ∫ k, ∑ b, term b a l k :=
      (integral_finsetSum Finset.univ (fun b _ => (hTerm b a).1 l)).symm
    simp_rw [hIntegral]
    rw [← integral_finsetSum Finset.univ (fun a _ =>
      integrable_finsetSum Finset.univ (fun b _ => (hTerm b a).1 l))]
    apply integral_congr_ae
    filter_upwards [hWave l] with k hk
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hk a, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by
      dsimp only [term, coeff, phase, branch, reindex]
      ring
  · intro m hm
    rw [Boson.sectorInner_congr EventuallyEq.rfl (fastSharp_other (i := 3) (hNumber l) hm)]
    simp [sectorInner]

end QG.Scalar.Scattering
