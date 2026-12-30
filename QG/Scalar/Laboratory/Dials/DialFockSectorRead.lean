import QG.Scalar.Laboratory.Dials.DialOrderedPermutations
import QG.Scalar.Laboratory.Dials.DialCappedPolarization

/-! Bounded exact maps between Fock sector coordinates and the ordered chart. -/

noncomputable section

set_option maxHeartbeats 1000000

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson
open private AmbientSector sectorRep sectorInner_rep from QG.Boson.Completion
open private ambient_eq sectorRep_sum sectorRep_smul from QG.Scalar.BlackHoles.Records.Release.PacketOccupationComparison
open private dialScreenPoint from QG.Scalar.Laboratory.Dials.DialOrderedSector

variable {H : Hilbert} (s : Sectors H)

private def dialFockSectorLinear (n : ℕ) : H.E →ₗ[ℂ] dialOrderedSpace n where
  toFun v := dialOrderedOfWave (s.wave n v) (s.valid n v)
  map_add' v w := by
    let U := dialOrderedOfWave (s.wave n v) (s.valid n v)
    let V := dialOrderedOfWave (s.wave n w) (s.valid n w)
    apply Subtype.ext
    apply ambient_eq
    filter_upwards [dialOrderedOfWave_rep (s.wave n (v + w)) (s.valid n (v + w)),
      s.wave_add n v w, dialOrderedOfWave_rep (s.wave n v) (s.valid n v),
      dialOrderedOfWave_rep (s.wave n w) (s.valid n w), Lp.coeFn_add (U : AmbientSector n) (V : AmbientSector n)]
      with k hu hAdd hv hw h
    change sectorRep (dialOrderedOfWave (s.wave n (v+w)) (s.valid n (v+w)) : AmbientSector n) k =
      sectorRep ((U : AmbientSector n) + (V : AmbientSector n)) k
    have he : sectorRep ((U : AmbientSector n) + (V : AmbientSector n)) k =
        sectorRep (U : AmbientSector n) k + sectorRep (V : AmbientSector n) k :=
      congrArg WithLp.ofLp h
    rw [hu, hAdd, he, hv, hw]
    rfl
  map_smul' z v := by
    apply Subtype.ext
    apply ambient_eq
    filter_upwards [dialOrderedOfWave_rep (s.wave n (z • v)) (s.valid n (z • v)),
      s.wave_smul n z v, dialOrderedOfWave_rep (s.wave n v) (s.valid n v),
      sectorRep_smul z (dialOrderedOfWave (s.wave n v) (s.valid n v))] with k hz hs hv h
    change sectorRep (dialOrderedOfWave (s.wave n (z • v)) (s.valid n (z • v)) : AmbientSector n) k =
      sectorRep (z • (dialOrderedOfWave (s.wave n v) (s.valid n v) : AmbientSector n)) k
    rw [hz, hs, h, Pi.smul_apply, Pi.smul_apply, hv]

private theorem dialFockSectorLinear_norm_sq (n : ℕ) (v : H.E) :
    ‖dialFockSectorLinear s n v‖ ^ 2 = (sectorInner (s.wave n v) (s.wave n v)).re := by
  let u := dialOrderedOfWave (s.wave n v) (s.valid n v)
  have he := dialOrderedOfWave_rep (s.wave n v) (s.valid n v)
  change ‖(u : AmbientSector n)‖ ^ 2 = _
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← sectorInner_rep, sectorInner_congr he he]
  rfl

/-- Read the exact `n`-particle wave as an ordered L² class. -/
def dialFockSectorRead (n : ℕ) : H.E →L[ℂ] dialOrderedSpace n :=
  (dialFockSectorLinear s n).mkContinuous 1 fun v => by
    rw [one_mul]
    apply le_of_sq_le_sq _ (norm_nonneg v)
    have h := Complex.hasSum_re (s.inner v v)
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re] at h
    have hNorm : HasSum (fun m => ‖dialFockSectorLinear s m v‖ ^ 2) (‖v‖ ^ 2) :=
      h.congr_fun fun m => dialFockSectorLinear_norm_sq s m v
    exact le_hasSum hNorm n (fun _ _ => sq_nonneg _)

theorem dialFockSectorRead_rep (n : ℕ) (v : H.E) :
    sectorRep (dialFockSectorRead s n v : AmbientSector n) =ᵐ[volume] s.wave n v :=
  dialOrderedOfWave_rep (s.wave n v) (s.valid n v)

/-- Average the simultaneous physical momentum and spin permutations. -/
def dialOrderedSym (n : ℕ) : dialOrderedSpace n →L[ℂ] dialOrderedSpace n :=
  (n.factorial : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin n), dialOrderedPerm σ

theorem dialOrderedSym_rep (n : ℕ) (u : dialOrderedSpace n) :
    sectorRep (dialOrderedSym n u : AmbientSector n) =ᵐ[volume]
      symmetrize (sectorRep (u : AmbientSector n)) := by
  let U := fun σ : Equiv.Perm (Fin n) => (dialOrderedPerm σ u : AmbientSector n)
  have hU : (dialOrderedSym n u : AmbientSector n) = (n.factorial : ℂ)⁻¹ • ∑ σ, U σ := by
    simp only [dialOrderedSym, smul_apply, sum_apply, Submodule.coe_smul,
      Submodule.coe_sum, U]
  rw [hU]
  filter_upwards [sectorRep_smul ((n.factorial : ℂ)⁻¹) (∑ σ, U σ),
    sectorRep_sum Finset.univ U, ae_all_iff.mpr (fun σ => dialOrderedPerm_rep σ u)] with k hs ha hp
  rw [hs, Pi.smul_apply, ha]
  funext i
  simp only [symmetrize, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, hp, U]
  rw [div_eq_inv_mul]

theorem dialOrderedSym_fixed (n : ℕ) (u : dialOrderedSpace n)
    (hu : ∀ σ : Equiv.Perm (Fin n), dialOrderedPerm σ u = u) : dialOrderedSym n u = u := by
  simp only [dialOrderedSym, smul_apply, sum_apply, hu,
    Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hFact : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hFact, one_smul]

theorem dialFockSectorRead_coherent (n : ℕ) {f : Amp} (hf : Amplitude f) :
    dialFockSectorRead s n (s.expVec f) =
      ((Real.sqrt n.factorial : ℂ)⁻¹) • dialOrderedPoint n (fun _ => dialScreenPoint f hf) := by
  let g : Fin n → dialScreen := fun _ => dialScreenPoint f hf
  let z : ℂ := (Real.sqrt n.factorial : ℂ)⁻¹
  have hg (j : Fin n) := (Measure.quasiMeasurePreserving_eval
    (fun _ : Fin n => (volume : Measure Space3)) j).ae (frameRep_ampLp hf)
  apply Subtype.ext
  apply ambient_eq
  filter_upwards [dialFockSectorRead_rep s n (s.expVec f), s.exponential hf n,
    sectorRep_smul z (dialOrderedPoint n g), dialOrderedPoint_rep n g, ae_all_iff.mpr hg]
    with k hs he hZ hG hgk
  change sectorRep (dialFockSectorRead s n (s.expVec f) : AmbientSector n) k =
    sectorRep (z • (dialOrderedPoint n g : AmbientSector n)) k
  rw [hs, he, hZ, Pi.smul_apply, hG]
  funext i
  have hProd : productSector (fun j => frameRep (g j : RealFrameAmbient)) k i =
      productSector (fun _ => f) k i := Finset.prod_congr rfl fun j _ => congrFun (hgk j) (i j)
  change exponentialSector f n k i = z * productSector (fun j => frameRep (g j : RealFrameAmbient)) k i
  rw [hProd, mul_comm]
  exact div_eq_mul_inv _ _

end QG.Scalar.Laboratory
