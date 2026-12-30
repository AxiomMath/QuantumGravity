import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLiftPhysical

/-! Weyl transport and spare retention on the entire tested coherent sector. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.Boson QG.Recognition
open scoped Classical InnerProductSpace

namespace QG.Scalar.Barriers.ApertureCoherentLift

open private fock_expVec_congr fiveArmInner from QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLiftPhysical

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

private theorem pair_total {H P N : Hilbert} (J : Split H P N) :
    Total (fun p : H.E × P.E => J.pair p.1 p.2) := by
  rw [totalSpan]
  apply J.full.mono (Submodule.span_mono ?_)
  rintro _ ⟨v, z, rfl⟩
  exact ⟨(v, z), rfl⟩

private theorem pair_smul {H P N : Hilbert} (J : Split H P N) (d : ℂ) (v : H.E) (z : P.E) :
    J.pair (d • v) z = d • J.pair v z := by
  apply eqByTotal (pair_total J)
  intro p
  simp only [J.inner, inner_smul_right]
  ring

private theorem copies_smul {H K : Hilbert} {arms : Fin 5 → Channel K H} (B : QG.Canonical.Copies arms)
    (d : Fin 5 → ℂ) (v : Fin 5 → H.E) :
    B.tensor (fun a => d a • v a) = (∏ a, d a) • B.tensor v := by
  apply eqByTotal ((totalSpan B.tensor).mpr B.full)
  intro w
  simp only [B.pairing, inner_smul_right, Finset.prod_mul_distrib]

private theorem exp_point_shift {H : Hilbert} {hbar : ℝ} (F : Fock H hbar) (e f : OneParticle) :
    F.D (frameRep e) (F.expVec (frameRep f)) =
      Complex.exp (-⟪e, e⟫_ℂ / 2 - ⟪e, f⟫_ℂ) • F.expVec (frameRep (e + f : OneParticle)) := by
  rw [F.ordinary _ _ (rep_valid e) (rep_valid f), rep_pair, rep_pair]
  rw [fock_expVec_congr F (amplitude_add (rep_valid e) (rep_valid f))
    (rep_valid (e + f)) (frameRep_add _ _).symm]

variable {H P K N : Hilbert} {hbar : ℝ} (F : Fock H hbar)
  {arms : Fin 5 → Channel K H} {spare : Channel K P} (B : PhysicalSplit arms spare)
  (J : Split H P N) {V : Submodule ℂ OneParticle}

private theorem source_shift (e : V) (p : V × P.E) :
    J.left.pull (unitaryOp (F.D (frameRep (e : OneParticle)))) (sourceCoherent F J p) =
      Complex.exp (-⟪e, e⟫_ℂ / 2 - ⟪e, p.1⟫_ℂ) • sourceCoherent F J (e + p.1, p.2) := by
  simp only [sourceCoherent, J.first, unitaryOp, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, exp_point_shift, pair_smul]
  rfl

private theorem output_shift (A : V →ₗᵢ[ℂ] FiveArms) (e : V) (p : V × P.E) :
    (List.ofFn fun a => (arms a).pull (unitaryOp (F.D (frameRep (A e a))))).prod
      (outputCoherent F B A p) =
      Complex.exp (-⟪e, e⟫_ℂ / 2 - ⟪e, p.1⟫_ℂ) • outputCoherent F B A (e + p.1, p.2) := by
  let d (a : Fin 5) : ℂ := -⟪A e a, A e a⟫_ℂ / 2 - ⟪A e a, A p.1 a⟫_ℂ
  have hd : (∏ a : Fin 5, Complex.exp (d a)) = Complex.exp (-⟪e, e⟫_ℂ / 2 - ⟪e, p.1⟫_ℂ) := by
    calc
      _ = Complex.exp (∑ a, d a) := (Complex.exp_sum _ _).symm
      _ = _ := congrArg Complex.exp <| calc
        _ = -(∑ a, ⟪A e a, A e a⟫_ℂ) / 2 - (∑ a, ⟪A e a, A p.1 a⟫_ℂ) := by
          simp only [d, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_neg_distrib]
        _ = _ := congrArg₂ (fun r t : ℂ => -r / 2 - t) (fiveArmInner A e e) (fiveArmInner A e p.1)
  unfold outputCoherent
  rw [B.tensor_arms]
  simp only [unitaryOp, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, exp_point_shift, PhysicalSplit.tensor, copies_smul,
    pair_smul, map_add, PiLp.add_apply]
  exact congrArg (fun k : ℂ => k • B.split.pair
    (B.copies.tensor fun a => F.expVec (frameRep (A e a + A p.1 a : OneParticle))) p.2) hd

private def restrictCoherent (U : Op N)
    (h : ∀ p : V × P.E, U (sourceCoherent F J p) ∈ CoherentSector F J V) :
    CoherentSector F J V →L[ℂ] CoherentSector F J V :=
  let S := CoherentSector F J V
  (U.comp S.subtypeL).codRestrict S fun v => by
    let W := S.comap U.toLinearMap
    have hgen : range (sourceCoherent F J : V × P.E → N.E) ⊆ W := by rintro _ ⟨p, rfl⟩; exact h p
    exact closure_minimal (Submodule.span_le.mpr hgen)
      ((Submodule.isClosed_topologicalClosure _).preimage U.continuous) v.property

/-- The actual entering Weyl operator restricted to the tested coherent sector. -/
def sectorWeyl (e : V) : CoherentSector F J V →L[ℂ] CoherentSector F J V :=
  restrictCoherent F J (J.left.pull (unitaryOp (F.D (frameRep (e : OneParticle))))) fun p => by
    rw [source_shift]
    exact Submodule.smul_mem _ _ (coherentColumn F J (e + p.1, p.2)).property

theorem sectorWeyl_coe (e : V) (v : CoherentSector F J V) :
    (sectorWeyl F J e v : N.E) = J.left.pull (unitaryOp (F.D (frameRep (e : OneParticle)))) v := rfl

private theorem sectorWeyl_column (e : V) (p : V × P.E) :
    sectorWeyl F J e (coherentColumn F J p) =
      Complex.exp (-⟪e, e⟫_ℂ / 2 - ⟪e, p.1⟫_ℂ) • coherentColumn F J (e + p.1, p.2) := by
  apply Subtype.ext
  exact source_shift F J e p

/-- The output Weyl word intertwines the entering Weyl on all vectors of the tested sector. -/
theorem transport (A : V →ₗᵢ[ℂ] FiveArms) (e : V) (v : CoherentSector F J V) :
    coherent F B J A (sectorWeyl F J e v) =
      (List.ofFn fun a => (arms a).pull (unitaryOp (F.D (frameRep (A e a))))).prod
        (coherent F B J A v) := by
  let L := (coherent F B J A).toContinuousLinearMap
  let D := (List.ofFn fun a => (arms a).pull (unitaryOp (F.D (frameRep (A e a))))).prod
  have he : L.comp (sectorWeyl F J e) = D.comp L := by
    apply onTotal (column_total (sourceCoherent F J : V × P.E → N.E))
    intro p
    change coherent F B J A (sectorWeyl F J e (coherentColumn F J p)) =
      D (coherent F B J A (coherentColumn F J p))
    let k := Complex.exp (-⟪e, e⟫_ℂ / 2 - ⟪e, p.1⟫_ℂ)
    let q : V × P.E := (e + p.1, p.2)
    calc
      _ = coherent F B J A (k • coherentColumn F J q) :=
        congrArg (coherent F B J A) (sectorWeyl_column F J e p)
      _ = k • coherent F B J A (coherentColumn F J q) := (coherent F B J A).map_smul k _
      _ = k • outputCoherent F B A q := congrArg (k • ·) (coherent_on_column F B J A q)
      _ = D (outputCoherent F B A p) := (output_shift F B A e p).symm
      _ = _ := congrArg D (coherent_on_column F B J A p).symm
  exact DFunLike.congr_fun he v

/-- The actual entering spectator action restricted to the same coherent sector. -/
def sectorSpare (C : Op P) : CoherentSector F J V →L[ℂ] CoherentSector F J V :=
  restrictCoherent F J (J.right.pull C) fun p => by
    rw [sourceCoherent, J.second]
    exact (coherentColumn F J (p.1, C p.2)).property

theorem sectorSpare_coe (C : Op P) (v : CoherentSector F J V) :
    (sectorSpare (V := V) F J C v : N.E) = J.right.pull C v := rfl

private theorem sectorSpare_column (C : Op P) (p : V × P.E) :
    sectorSpare F J C (coherentColumn F J p) = coherentColumn F J (p.1, C p.2) := by
  apply Subtype.ext
  exact J.second C _ _

/-- The same spectator operator acts before and after the coherent lift, including entangled vectors. -/
theorem retainsSpare (A : V →ₗᵢ[ℂ] FiveArms) (C : Op P) (v : CoherentSector F J V) :
    spare.pull C (coherent F B J A v) = coherent F B J A (sectorSpare F J C v) := by
  let L := (coherent F B J A).toContinuousLinearMap
  have he : (spare.pull C).comp L = L.comp (sectorSpare F J C) := by
    apply onTotal (column_total (sourceCoherent F J : V × P.E → N.E))
    intro p
    change spare.pull C (coherent F B J A (coherentColumn F J p)) =
      coherent F B J A (sectorSpare F J C (coherentColumn F J p))
    rw [sectorSpare_column F J C p, coherent_on_column F B J A p,
      coherent_on_column F B J A (p.1, C p.2), outputCoherent, B.tensor_spare]
    rfl
  exact DFunLike.congr_fun he v

end QG.Scalar.Barriers.ApertureCoherentLift
