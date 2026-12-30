import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularProfiles
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerPacketSigns

/-! The common stored frame carries the canonical full proper rotation
matrix, scalar number sign and spatial inversion on the realized Fock space. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical QG.Scalar.Binding
open scoped Classical ComplexConjugate ContDiff InnerProductSpace

namespace QG.Scalar.Microscopic.StoredAngularFock

open StoredAngularProfiles StoredPolygonCoordinates StoredPartnerColumns
open private vacancyFock_boost_singleScalar from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertRotation

variable {c : Constants} (x : Realized c) {s : IdleLaw.Setting} {μ : Measure Mat3}
  {e m τ C : ℝ} (D : PartnerFrame.Data s μ) {W : Bool → Fin 3 → ℝ → ℝ}
  (U : ∀ odd, PriceEnvelope c s e m τ C (W odd) odd)
  (hW : ∀ odd j, ContDiff ℝ ∞ (W odd j))

private theorem sums_wave {ι : Type} [Fintype ι] (n : ℕ)
    (u : ι → x.H.E) (a : ι → ℂ) (g : ι → Sector n)
    (hu : ∀ i, x.F.wave n (u i) =ᵐ[volume] g i) :
    x.F.wave n (∑ i, a i • u i) =ᵐ[volume] ∑ i, a i • g i := by
  let S := visitSectors x
  have hscale (i : ι) : S.wave n (a i • u i) =ᵐ[volume] a i • g i :=
    (S.wave_smul n (a i) (u i)).trans ((hu i).const_smul (a i))
  filter_upwards [QG.Scalar.Fields.wave_sum S Finset.univ (fun i => a i • u i) n,
    ae_all_iff.mpr hscale] with k hk hs
  change S.wave n (∑ i, a i • u i) k = (∑ i, a i • g i) k
  rw [hk, Finset.sum_apply, Finset.sum_apply]
  simp_rw [hs]

include hW

/-- Realize the full original `PartnerFrame`, with no column-dependent
narrowing of the occupied price interval. -/
theorem install (hμ : uniformFrames μ) :
    ∃ v : D.Index → x.H.E, PartnerFrame.Carries D x v ∧
      ∀ j, BodyPlacement.Partner x s e m τ C (v j) ∧
        x.F.wave (count j.2.2) (v j) =ᵐ[volume]
          vacancyScalarSector (wave D (U j.2.2) (j.1,j.2.1)) := by
  let P (j : D.Index) := profile D (U j.2.2) (hW j.2.2) hμ (j.1,j.2.1)
  choose v hv hr hz using fun j => (P j).exists_column x
  refine ⟨v, ⟨?_, ?_, ?_, ?_⟩, fun j => ⟨hv j, hr j⟩⟩
  · rintro ⟨i,a,b⟩ ⟨j,a',b'⟩
    by_cases h : b = b'
    · subst b'
      rw [same_sector_inner (hr ⟨i,a,b⟩) (hr ⟨j,a',b⟩) (hz ⟨j,a',b⟩)]
      simpa only [P, StoredAngularProfiles.profile, Prod.mk.injEq, and_true] using
        wave_gram D (U b) (hW b) hμ (i,a) (j,a')
    · have hn : count b ≠ count b' := by cases b <;> cases b' <;> simp_all [StoredPartnerColumns.count]
      rw [distinct_sector_inner hn (hz ⟨i,a,b⟩) (hz ⟨j,a',b'⟩)]
      exact (ite_eq_right (fun he => h (congrArg (fun j : D.Index => j.2.2) he))).symm
  · intro j
    rw [scalar_sign (hr j) (hz j)]
    simp [PartnerFrame.character]
  · intro j
    exact spatial_parity (hr j) (hz j) (wave_reflect D (U j.2.2) (j.1,j.2.1))
  · intro G A hG hA hcoords j
    let d := count j.2.2
    let k (i : Fin D.n) : D.Index := (i,j.2)
    let r (i : Fin D.n) := D.rotation G (k i) j
    let w := ∑ i, r i • v (k i)
    have hw : (∑ q, D.rotation G q j • v q) = w := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single j.2]
      · intro b _ hb
        simp [PartnerFrame.Data.rotation, hb]
      · simp
    rw [hw]
    let Φ (p : Shell d) := ∑ i, r i * wave D (U j.2.2) (i,j.2.1) p
    have hread : x.F.wave d w =ᵐ[volume] vacancyScalarSector Φ := by
      refine (sums_wave x d (fun i => v (k i)) r
        (fun i => vacancyScalarSector (wave D (U j.2.2) (i,j.2.1))) (fun i => hr (k i))).mono ?_
      intro p hp
      rw [hp]
      funext σ
      by_cases hσ : σ = vacancyScalarSpin d
      · simp only [vacancyScalarSector, hσ, ite_true, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Φ]
      · simp only [vacancyScalarSector, hσ, ite_false, Finset.sum_apply, Pi.smul_apply,
          smul_zero, Finset.sum_const_zero]
    have hzero (n : ℕ) (hne : n ≠ d) : x.F.wave n w =ᵐ[volume] 0 := by
      simpa only [smul_zero, Finset.sum_const_zero] using
        sums_wave x n (fun i => v (k i)) r (fun _ => 0) (fun i => hz (k i) n hne)
    have hrotate (p : Shell d) :
        vacancyShellIsometry (vacancyLorentzRotation A hA).val d p = spun G p := by
      funext i
      ext q
      have h := congrArg (fun x : Four => x.2 q) (vacancyLorentzRotation_apply A hA (0,p i))
      exact h.symm.trans (hcoords (p i) q)
    exact vacancyFock_boost_singleScalar x.F A hA (hr j) hread (hz j) hzero
      (Eventually.of_forall fun p => by
        change Φ (vacancyShellIsometry _ d p) = _
        rw [hrotate]
        exact (wave_forward D (U j.2.2) hG (j.1,j.2.1) p).symm)

end QG.Scalar.Microscopic.StoredAngularFock
