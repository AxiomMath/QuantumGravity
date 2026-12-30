import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLiftTransport

/-! The fixed vacuum, physical horizontal transport, and canonical aperture vacuum test. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.Boson QG.Recognition
open QG.Canonical.ReleasedColumn
open scoped Classical InnerProductSpace

namespace QG.Scalar.Barriers.ApertureCoherentLift

open private withLeft from QG.Canonical.BlackHoles.TravelSplit
open private packet_memLp from QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLift
open private fock_coherent_pair fock_expVec_congr from QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLiftPhysical

set_option maxHeartbeats 150000
set_option synthInstance.maxHeartbeats 100000

private theorem fock_displacement_congr {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) (he : f =ᵐ[volume] g) : F.D f = F.D g := by
  have ht : Total (fun p : ValidAmp => F.expVec p) := by
    rw [totalSpan, coherent_range]
    exact F.total
  apply unitaryOnTotal ht
  rintro ⟨p, hp⟩
  change F.D f (F.expVec p) = F.D g (F.expVec p)
  rw [F.ordinary _ _ hf hp, F.ordinary _ _ hg hp, realFrame_pair_congr he he,
    realFrame_pair_congr he EventuallyEq.rfl,
    fock_expVec_congr F (amplitude_add hf hp) (amplitude_add hg hp) (he.add EventuallyEq.rfl)]

section Horizontal

variable {H P K N W : Hilbert} {hbar : ℝ} (F : Fock H hbar)
  {arms : Fin 5 → Channel K H} {spare : Channel K P} (B : PhysicalSplit arms spare)
  (J : Split H P N) {V : Submodule ℂ OneParticle}

private theorem vacuum_pair_norm (z : P.E) : ‖J.pair F.o z‖ = ‖z‖ := by
  have hz : ⟪F.o, F.o⟫_ℂ = 1 := by
    unfold Fock.o
    simpa only [pair_norm_sq zero_amplitude, normAmp_zero, Complex.ofReal_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), Complex.exp_zero] using fock_coherent_pair F zero_amplitude zero_amplitude
  have h : ⟪J.pair F.o z, J.pair F.o z⟫_ℂ = ⟪z,z⟫_ℂ :=
    (J.inner F.o z F.o z).trans (by rw [hz, one_mul])
  exact (norm_eq_sqrt_re_inner (𝕜 := ℂ) (J.pair F.o z)).trans
    ((congrArg (fun w : ℂ => Real.sqrt w.re) h).trans (norm_eq_sqrt_re_inner (𝕜 := ℂ) z).symm)

/-- The tested vacuum with the whole supplied spectator space adjoined. -/
def sectorSeed : P.E →ₗᵢ[ℂ] CoherentSector F J V where
  toLinearMap := (withLeft J F.o).toLinearMap.codRestrict (CoherentSector F J V) fun z => by
    change J.pair F.o z ∈ CoherentSector F J V
    exact (sourceCoherent_zero (V := V) F J z) ▸ (coherentColumn F J ((0 : V), z)).property
  norm_map' := vacuum_pair_norm F J

theorem sectorSeed_coe (z : P.E) :
    (sectorSeed (V := V) F J z : N.E) = J.pair F.o z := rfl

theorem sectorSeed_eq_column (z : P.E) : sectorSeed (V := V) F J z = coherentColumn F J (0, z) :=
  Subtype.ext (sourceCoherent_zero (V := V) F J z).symm

theorem coherent_seed (A : V →ₗᵢ[ℂ] FiveArms) (z : P.E) :
    coherent F B J A (sectorSeed F J z) = B.tensor (fun _ => F.o) z :=
  (congrArg (coherent F B J A) (sectorSeed_eq_column F J z)).trans
    ((coherent_on_column F B J A (0, z)).trans (outputCoherent_zero F B A z))

/-- A physical identification of the entering Hilbert carrier with its supplied coherent sector. -/
def physicalFlight (enter : W.E ≃ₗᵢ[ℂ] CoherentSector F J V) (A : V →ₗᵢ[ℂ] FiveArms) : Iso W K :=
  (coherent F B J A).comp enter.toLinearIsometry

/-- The physical input spectator action transports through the same carrier identification. -/
theorem physical_retainsSpare (enter : W.E ≃ₗᵢ[ℂ] CoherentSector F J V)
    (A : V →ₗᵢ[ℂ] FiveArms) (C : Op P) (Cin : Op W)
    (hC : ∀ v, enter (Cin v) = sectorSpare F J C (enter v)) (v : W.E) :
    spare.pull C (physicalFlight F B J enter A v) = physicalFlight F B J enter A (Cin v) := by
  change spare.pull C (coherent F B J A (enter v)) = coherent F B J A (enter (Cin v))
  rw [hC, retainsSpare]

/-- The horizontal field follows from a coherent realization on the supplied
age set, a cyclic incident seed, and the physical identifications of the Weyl tests. -/
def horizontal {α : Type} (D : Set ℝ) (packet : Set α) (a : α → V)
    (enter : W.E ≃ₗᵢ[ℂ] CoherentSector F J V) (A : ℝ → V →ₗᵢ[ℂ] FiveArms)
    (input : α → Op W) (output : ℝ → α → Op K)
    (hin : ∀ p ∈ packet, ∀ v, enter (input p v) = sectorWeyl F J (a p) (enter v))
    (hout : ∀ u ∈ D, ∀ p ∈ packet, output u p =
      (List.ofFn fun j => (arms j).pull (unitaryOp (F.D (frameRep (A u (a p) j))))).prod)
    (cyclic : Dense (Submodule.span ℂ
      {v | ∃ g : List α, (∀ p ∈ g, p ∈ packet) ∧
        ∃ z, v = QG.Canonical.Horizontal.word input g (enter.symm (sectorSeed F J z))} : Set W.E)) :
    QG.Canonical.Horizontal.Lift D (fun u => physicalFlight F B J enter (A u)) input output packet where
  rest := P
  seed := enter.symm.toLinearIsometry.comp (sectorSeed F J)
  anchor := (coherent F B J (A 0)).comp (sectorSeed F J)
  dense := cyclic
  fixed u _ z := by
    change coherent F B J (A u) (enter (enter.symm (sectorSeed F J z))) =
      coherent F B J (A 0) (sectorSeed F J z)
    exact (congrArg (coherent F B J (A u)) (enter.apply_symm_apply (sectorSeed F J z))).trans
      ((coherent_seed F B J (A u) z).trans (coherent_seed F B J (A 0) z).symm)
  transport u hu p hp v := by
    change coherent F B J (A u) (enter (input p v)) =
      output u p (coherent F B J (A u) (enter v))
    exact (congrArg (coherent F B J (A u)) (hin p hp v)).trans
      ((transport F B J (A u) (a p) (enter v)).trans
        (congrArg (fun C : Op K => C (coherent F B J (A u) (enter v))) (hout u hu p hp).symm))

end Horizontal

section Flight

variable {c : Constants} {x : Realized c} {P N : Hilbert}
  {F : Barrier} {E : QG.Canonical.Aperture.Family F} {l : Tag}
  {s : Schedule} {b : QG.Canonical.Aperture.Travel E s}
  {arms : Fin 5 → Channel x.H x.H} {spare : Channel x.H P}

/-- At a working age the second-quantized packet Weyl is the literal canonical output word. -/
theorem flight_outputWeyl (H : Harmonics) (L : QG.Canonical.BH.Labelled E l)
    (y : QG.Canonical.Aperture.Optics b l) (hM : 0 < M l) {D T : Set ℝ}
    (hD : MeasurableSet D) (hT : MeasurableSet T) (hpos : T ⊆ Ioi (0 : ℝ))
    (hy : QG.Canonical.Aperture.lossless y) {u : ℝ} (hu : workingAge l u) (p : Packet E l D) :
    (List.ofFn fun a => (arms a).pull (unitaryOp (x.F.D (frameRep
      (flight (c := c) H L y hM hD hT hpos hy hu (column (incidentPoint H) p) a))))).prod =
      outputWeyl H L y D T arms u p.val := by
  rw [flight_column]
  unfold outputWeyl
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext a
  have ha := aperture_flight_armMode_valid (c := c) H p.val.1 L y hM hD hT hy hu (packet_memLp p) a
  exact congrArg (fun U => (arms a).pull (unitaryOp U))
    (fock_displacement_congr x.F (rep_valid (point ha)) ha (frameRep_ampLp ha))

/-- The passive-vacuum premise can be checked on the literal optical packet amplitudes. -/
theorem flight_passiveVacuum (B : PhysicalSplit arms spare) (J : Split x.H P N)
    (H : Harmonics) (L : QG.Canonical.BH.Labelled E l) (y : QG.Canonical.Aperture.Optics b l)
    (hM : 0 < M l) {D T : Set ℝ} (hD : MeasurableSet D) (hT : MeasurableSet T)
    (hpos : T ⊆ Ioi (0 : ℝ)) (hy : QG.Canonical.Aperture.lossless y)
    {u : ℝ} (hu : workingAge l u) (h : Fin 5 → Amp) (hh : ∀ a, Amplitude (h a))
    (ho : ∀ j g, spin j ∈ (E.design (total l)).list → positiveBand g → tsupport g ⊆ D →
      (∑ a, pairAmp (armMode (c := c) H j l (flightWaves L y D T u g) a) (h a)) = 0)
    (v w : CoherentSector x.F J (Tested H l E D)) :
    ⟪coherent x.F B J (flight (c := c) H L y hM hD hT hpos hy hu) v,
      (List.ofFn fun a => (arms a).pull (unitaryOp (x.F.D (h a)))).prod
        (coherent x.F B J (flight (c := c) H L y hM hD hT hpos hy hu) w)⟫_ℂ =
      (Real.exp (-(∑ a, normAmp (h a)^2)/2) : ℂ) * ⟪v,w⟫_ℂ := by
  apply passiveVacuum x.F B J _ h hh _ v w
  apply orthogonal_flight_range (c := c) H L y hM hD hT hpos hy hu
  intro p
  exact (show ⟪outputPoint (c := c) H L y hM hD hT hy hu p,
      WithLp.toLp 2 (fun a => point (hh a))⟫_ℂ =
      ∑ a, pairAmp (armMode (c := c) H p.val.1 l (flightWaves L y D T u p.val.2) a) (h a) by
        simp only [outputPoint, PiLp.inner_apply, point_inner]).trans
      (ho p.val.1 p.val.2 p.property.1 p.property.2.1 p.property.2.2)

end Flight
end QG.Scalar.Barriers.ApertureCoherentLift
