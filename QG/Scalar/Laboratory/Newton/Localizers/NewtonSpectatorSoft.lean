import QG.Scalar.Integration.Splitting.RegisteredSpeciesSpectators
import QG.Scalar.Laboratory.Newton.Localizers.NewtonSoftLegs

/-! Soft support passes from the physical Fock columns to the active fibres. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Boson.Removal Fields ScalarConversion
open private spectatorFibres_ae from QG.Scalar.Integration.Splitting.RegisteredSpeciesSpectators
open private spectatorChart spectatorChart_preserving from QG.Scalar.Fields.Occupation.ScalarConversionFock

set_option autoImplicit false

private theorem newton_soft_fibres {H : Hilbert} {c : Constants} {B : ℝ}
    {S : Sectors H} {v : H.E} (hv : NewtonSoftLegs c B S v) (d n : ℕ) :
    ∀ᵐ x ∂dm n, NewtonSoftModes c B
      (spectatorFibres d n (hardFockColumn (S.fock c.hbar) (d+n) v) x) := by
  let w := hardFockColumn (S.fock c.hbar) (d+n) v
  have hModes : NewtonSoftModes c B w := by
    have hWave := (Measure.quasiMeasurePreserving_fst
      (ν := (Measure.count : Measure (Spins (d+n))))).ae (hv (d+n))
    filter_upwards [hardFockColumn_ae (S.fock c.hbar) (d+n) v, hWave] with p hp hs hne
    apply hs
    intro hz
    exact hne (hp.trans (congrFun hz p.2))
  have hProd : ∀ᵐ z ∂(dm n).prod (dm d), w (Removal.join z.2 z.1) ≠ 0 →
      ∀ i, frequency c ((Removal.join z.2 z.1).1 i) < B^(-(1/8):ℝ) := by
    filter_upwards [(spectatorChart_preserving d n).quasiMeasurePreserving.ae hModes] with z hz
    have hAt : spectatorChart d n z = Removal.join z.2 z.1 := by
      change joinEquiv d n z.swap = _
      rw [joinEquiv_apply]
      rfl
    simpa only [hAt] using hz
  filter_upwards [spectatorFibres_ae w, Measure.ae_ae_of_ae_prod hProd] with x hRead hSupport
  filter_upwards [hRead, hSupport] with y hy hs hne i
  have h := hs (fun he => hne (hy.trans he)) (Fin.castAdd n i)
  simpa only [Removal.join, Fin.append_left] using h

/-- Neither direction of a collision with unchanged spectators acts on
a physical Fock column whose legs are all below the conversion floor. -/
theorem newton_spectator_soft {H : Hilbert} {c : Constants} {B : ℝ} {d e n : ℕ}
    {T : Lp ℂ 2 (dm d) →L[ℂ] Lp ℂ 2 (dm e)} (hT : NewtonSoftTransfer c B T)
    {A : Lp ℂ 2 (dm (d+n)) →L[ℂ] Lp ℂ 2 (dm (e+n))}
    (hA : ∀ u, ∀ᵐ x ∂dm n, spectatorFibres e n (A u) x = T (spectatorFibres d n u x))
    {S : Sectors H} {v : H.E} (hv : NewtonSoftLegs c B S v) :
    hardFockCollision (S.fock c.hbar) A v = 0 ∧
      (hardFockCollision (S.fock c.hbar) A).adjoint v = 0 := by
  let F := S.fock c.hbar
  let u := hardFockColumn F (d+n) v
  let w := hardFockColumn F (e+n) v
  have hForward : A u = 0 := by
    apply (spectatorFibres e n).injective
    rw [map_zero]
    apply Lp.ext
    filter_upwards [hA u, newton_soft_fibres hv d n, Lp.coeFn_zero (Lp ℂ 2 (dm e)) 2 (dm n)]
      with x hx hs hz
    exact hx.trans ((hT.1 _ hs).trans (hz.symm))
  have hPair (z : Lp ℂ 2 (dm (d+n))) : ⟪z, A.adjoint w⟫_ℂ = 0 := by
    rw [ContinuousLinearMap.adjoint_inner_right, ← (spectatorFibres e n).inner_map_map, L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [hA z, newton_soft_fibres hv e n] with x hx hs
    rw [hx, ← ContinuousLinearMap.adjoint_inner_right, hT.2 _ hs, inner_zero_right]
    rfl
  have hReverse : A.adjoint w = 0 :=
    (inner_self_eq_zero (𝕜 := ℂ)).mp (hPair (A.adjoint w))
  constructor
  · change (hardFockColumn F (e+n)).adjoint (A u) = 0
    rw [hForward, map_zero]
  · rw [hardFockCollision_adjoint]
    change (hardFockColumn F (d+n)).adjoint (A.adjoint w) = 0
    rw [hReverse, map_zero]

end QG.Scalar.Laboratory
