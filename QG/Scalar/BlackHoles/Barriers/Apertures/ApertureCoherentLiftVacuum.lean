import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLiftCanonical

/-! The original carrier and five physical output arms satisfy the horizontal vacuum tests. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.Boson
open QG.Canonical.ReleasedColumn
open scoped Classical InnerProductSpace

namespace QG.Scalar.Barriers.ApertureCoherentLift

open private packet_memLp from QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLift
open private sourceCoherent_inner from QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLiftPhysical
open private sectorWeyl_column from QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLiftTransport
open private canonical_inputWeyl from QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLiftCanonical

set_option maxHeartbeats 180000

private theorem sectorSeed_inputVacuum {H P N : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    (J : Split H P N) {V : Submodule ℂ OneParticle} (e : V) (z w : P.E) :
    ⟪sectorSeed (V := V) F J z, sectorWeyl F J e (sectorSeed F J w)⟫_ℂ =
      Complex.exp (-⟪e,e⟫_ℂ / 2) * ⟪z,w⟫_ℂ := by
  let v := coherentColumn F J ((0 : V), z)
  let u := coherentColumn F J ((0 : V), w)
  let q := coherentColumn F J (e + 0, w)
  have hshift : sectorWeyl F J e u = Complex.exp (-⟪e,e⟫_ℂ / 2) • q := by
    have hzero : ⟪e, (0 : V)⟫_ℂ = 0 := inner_zero_right (𝕜 := ℂ) e
    have h := sectorWeyl_column F J e ((0 : V), w)
    change sectorWeyl F J e u = Complex.exp (-⟪e,e⟫_ℂ / 2 - ⟪e,(0 : V)⟫_ℂ) • q at h
    simpa only [hzero, sub_zero] using h
  have hpair : ⟪v,q⟫_ℂ = ⟪z,w⟫_ℂ := by
    have hzero : ⟪(0 : V), e + 0⟫_ℂ = 0 := inner_zero_left (𝕜 := ℂ) (e + 0)
    have h := sourceCoherent_inner F J ((0 : V), z) (e + 0, w)
    change ⟪v,q⟫_ℂ = Complex.exp ⟪(0 : V), e + 0⟫_ℂ * ⟪z,w⟫_ℂ at h
    simpa only [hzero, Complex.exp_zero, one_mul] using h
  calc
    _ = ⟪v, sectorWeyl F J e u⟫_ℂ :=
      congrArg₂ (fun a b : CoherentSector F J V => ⟪a,sectorWeyl F J e b⟫_ℂ)
        (sectorSeed_eq_column F J z) (sectorSeed_eq_column F J w)
    _ = ⟪v, Complex.exp (-⟪e,e⟫_ℂ / 2) • q⟫_ℂ := congrArg (fun t => ⟪v,t⟫_ℂ) hshift
    _ = _ := (inner_smul_right _ _ _).trans (congrArg (Complex.exp (-⟪e,e⟫_ℂ / 2) * ·) hpair)

variable {c : Constants} {x : Realized c} {P N : Hilbert}
  {F : Barrier} {E : QG.Canonical.Aperture.Family F} {l : Tag}
  {s : Schedule} {b : QG.Canonical.Aperture.Travel E s}
  {arms : Fin 5 → Channel x.H x.H} {spare : Channel x.H P}
  (H : Harmonics) (L : QG.Canonical.BH.Labelled E l)
  {e : ℝ} {U : FourCurrents x e (centre l)} (I : BandIdentification H L U)
  {D T : Set ℝ}
  (S : Split (IncidentComplement x.F (Tested H l E D)) I.other P)
  (J : Split x.H P N) (B : PhysicalSplit arms spare)
  (y : QG.Canonical.Aperture.Optics b l) (hM : 0 < M l)
  (hD : MeasurableSet D) (hT : MeasurableSet T) (hpos : T ⊆ Ioi (0 : ℝ))
  (hy : QG.Canonical.Aperture.lossless y)
  (extra : ℝ → Tested H l E D →ₗᵢ[ℂ] FiveArms)
  (hExtra : ∀ u ∈ QG.Canonical.Horizontal.ages l, ¬ workingAge l u →
    ∀ p : Packet E l D,
    outputWeyl H L y D T arms u p.val =
      (List.ofFn fun a => (arms a).pull (unitaryOp (x.F.D (frameRep
        (extra u (column (incidentPoint H) p) a))))).prod)

local notation "lift" => canonicalHorizontal H L I S J B y hM hD hT hpos hy extra hExtra

theorem canonical_includesVacuum (z : I.other.E) :
    (lift).seed (spectatorColumn x.F (Tested H l E D) S (0, z)) = I.split.pair x.F.o z := by
  let enter := incidentEquiv x.F (Tested H l E D) I.split S J
  let r := spectatorColumn x.F (Tested H l E D) S (0, z)
  change enter.symm (sectorSeed x.F J r) = I.split.pair x.F.o z
  apply enter.injective
  exact (enter.apply_symm_apply _).trans ((sectorSeed_eq_column x.F J r).trans
    (incidentEquiv_seed x.F (Tested H l E D) I.split S J z).symm)

theorem canonical_inputVacuum (p : Packet E l D) (z w : P.E) :
    ⟪(lift).seed z, inputWeyl H I p.val ((lift).seed w)⟫_ℂ =
      (Real.exp (-(normAmp (mode H p.val.1 p.val.2))^2/2) : ℂ) * ⟪z,w⟫_ℂ := by
  let enter := incidentEquiv x.F (Tested H l E D) I.split S J
  let v := enter.symm (sectorSeed x.F J z)
  let u := enter.symm (sectorSeed x.F J w)
  let f := incidentLabel (D := D) (l := l) (E := E) H p.val
  change ⟪v,inputWeyl H I p.val u⟫_ℂ = _
  have hf := aperture_mode_valid H p.val.1 (packet_memLp p)
  have hn : ⟪f,f⟫_ℂ = (normAmp (mode H p.val.1 p.val.2) : ℂ)^2 := by
    let g := column (incidentPoint H) p
    have he : f = g := incidentLabel_eq H p
    exact (congrArg (fun t : Tested H l E D => ⟪t,t⟫_ℂ) he).trans
      ((point_inner hf hf).trans (pair_norm_sq hf))
  have hW : enter (inputWeyl H I p.val u) = sectorWeyl x.F J f (sectorSeed x.F J w) :=
    (canonical_inputWeyl H L I S J p.val p.property u).trans
      (congrArg (sectorWeyl x.F J f) (enter.apply_symm_apply (sectorSeed x.F J w)))
  calc
    _ = ⟪enter v, enter (inputWeyl H I p.val u)⟫_ℂ := (enter.inner_map_map _ _).symm
    _ = ⟪sectorSeed x.F J z, sectorWeyl x.F J f (sectorSeed x.F J w)⟫_ℂ :=
      congrArg₂ (fun a b : CoherentSector x.F J (Tested H l E D) => ⟪a,b⟫_ℂ) (enter.apply_symm_apply _) hW
    _ = Complex.exp (-⟪f,f⟫_ℂ / 2) * ⟪z,w⟫_ℂ := sectorSeed_inputVacuum x.F J f z w
    _ = _ := by rw [hn, Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg,
      Complex.ofReal_pow, Complex.ofReal_ofNat]

theorem canonical_outputVacuum (A : Fin 5 → Op x.H) (z w : P.E) :
    ⟪(lift).anchor z, (List.ofFn fun a => (arms a).pull (A a)).prod ((lift).anchor w)⟫_ℂ =
      (∏ a, ev x.F.o (A a)) * ⟪z,w⟫_ℂ := by
  let a0 := flightAt (c := c) H L y hM hD hT hpos hy extra 0
  let vac : Fin 5 → x.H.E := fun _ => x.F.o
  let op := (List.ofFn fun a => (arms a).pull (A a)).prod
  change ⟪coherent x.F B J a0 (sectorSeed x.F J z),
    op (coherent x.F B J a0 (sectorSeed x.F J w))⟫_ℂ = _
  calc
    _ = ⟪B.tensor vac z, op (B.tensor vac w)⟫_ℂ :=
      congrArg₂ (fun a b : x.H.E => ⟪a,op b⟫_ℂ) (coherent_seed x.F B J a0 z) (coherent_seed x.F B J a0 w)
    _ = ⟪B.tensor vac z, B.tensor (fun a => A a (vac a)) w⟫_ℂ :=
      congrArg (fun t : x.H.E => ⟪B.tensor vac z,t⟫_ℂ) (B.tensor_arms A vac w)
    _ = _ := B.tensor_inner vac (fun a => A a (vac a)) z w

end QG.Scalar.Barriers.ApertureCoherentLift
