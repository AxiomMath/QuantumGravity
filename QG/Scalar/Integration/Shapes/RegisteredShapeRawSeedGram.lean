import QG.Scalar.BlackHoles.Microscopic.Residence.StationarySeedPlacement

/-! The old entrance has the exact one-sign Gram before choosing a
system. The upper-level hypothesis is only needed at the entrance. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.Null
open QG.Canonical
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

set_option autoImplicit false
set_option maxHeartbeats 580000

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
    {s : ScalarModel.BH.IdleLaw.Setting} {d : Mesh s} {gates : Gates F d}
    {m n : ℕ} {L : Canonical.BH.IdleLaw.Frames s n (dimension d m)}
    {D : PartnerFrame.Data s L.μ} {P : PartnerPorts.Data x H F d D}
    {W : PartnerSplit.Data P} {S : Canonical.BH.OldSource.Sections x L} {Y : Walk x H gates}
    (A : PartnerEntry.Admission W S) (T : PartnerWalk.Data Y P)

private theorem body_vacuum_orthonormal (high : threshold s < mass s m) :
    Orthonormal ℂ (fun i : Fin (dimension d m) × D.Index => T.body m i.1 (some i.2) x.o) := by
  refine ⟨fun i => (T.isometry m i.1 (some i.2) high x.o).trans
    (QG.Cutoffs.vacuumNorm x.D), ?_⟩
  intro i j hij
  refine T.separate m m i.1 j.1 (some i.2) (some j.2) ?_ _ _
  intro h
  exact hij (Prod.ext (Fin.ext (congrArg (fun t => t.2.1) h))
    (Option.some.inj (congrArg (fun t => t.2.2) h)))

/-- One of the four signs spends exactly one quarter of the entrance Gram. -/
theorem rawSeed_inner (high : threshold s < mass s m) {g : Mat3} (hg : spinFrame g)
    (a : PartnerFrame.Signs) (v w : (Dits n).E) :
    ⟪PartnerEntry.seed A T g a v, PartnerEntry.seed A T g a w⟫_ℂ = ⟪v, w⟫_ℂ / 4 := by
  let b (i : Fin (dimension d m) × D.Index) := T.body m i.1 (some i.2) x.o
  let u (v : (Dits n).E) := L.enter ((A.rotate g a).symm v)
  let f (j : D.Index) := D.partner L.χ g a j
  have seed (z : (Dits n).E) :
      PartnerEntry.seed A T g a z = ∑ i, (u z i.1 * f i.2 / 2) • b i := by
    rw [Fintype.sum_prod_type]
    rfl
  have gram : Orthonormal ℂ b := body_vacuum_orthonormal T high
  have norm : ∑ j, ((‖f j‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_sum, QG.Scalar.Microscopic.StationaryExterior.seed_partner_norm_sq L D a hg,
      Complex.ofReal_one]
  have isom : ⟪u v, u w⟫_ℂ = ⟪v, w⟫_ℂ :=
    (L.enter.inner_map_map _ _).trans ((A.rotate g a).symm.inner_map_map _ _)
  rw [seed v, seed w, gram.inner_sum, Fintype.sum_prod_type, ← isom,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    _ = ∑ j, (u w i * conj (u v i) / 4) * ((‖f j‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, map_div₀, map_mul, map_ofNat]
      ring
    _ = _ := by rw [← Finset.mul_sum, norm, mul_one]; rfl

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
