import QG.Scalar.BlackHoles.Binding.Receipts.AxialOneParticle

/-! The physical three-letter launch and its two-letter inclusion.
The undilated packet and exchange depend on the pulse and carrier. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.AxialLaunch

open QG.Canonical.BH.AxialInput
open AxialOneParticle

set_option maxHeartbeats 800000

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {L : QG.Canonical.BH.Strip B} {i : Bool} {R κ : ℝ}

/-- Undilated data for one pulse and one carrier. -/
structure Packet (L : QG.Canonical.BH.Strip B) (i : Bool) (κ : ℝ) where
  rails : Fin 2 ↪ Fin 5
  standard : Frame5
  canonicalStandard : canonical standard
  complexStandard : ∀ j, standard j true = Complex.I • standard j false
  orthogonal : ∀ j p m q, pairAmp (standard j p) (QG.Canonical.BH.oddAxes L i false κ m q) = 0
  standardAxial : Standard B.H standard
  initial : canonical (QG.Canonical.BH.oddAxes L i false κ)
  change : Unitary x.H x.H
  exchange : ∀ u, Amplitude u → ∀ v, change (x.F.D u v) =
    x.F.D (symplecticSwap standard (QG.Canonical.BH.oddAxes L i false κ) u) (change v)
  parity : Parity x B.H
  commute : ∀ v, parity.flip (change v) = change (parity.flip v)

variable (A : Packet L i κ)

/-- The literal undilated one-particle input used on each occupied rail. -/
def Packet.one (j : Fin 2) : x.H.E := rail x.F A.standard (A.rails j)

/-- Apply the physical load only after dilation and identification. -/
def loaded (B : QG.Canonical.BH.System w f J F) (i : Bool) (R : ℝ) : Unitary x.H x.H :=
  ((x.F.scaling (length c R)).trans x.J).trans
    (QG.Canonical.BH.load (B.pair.ref i) w R 8)

private theorem scaling_vacuum (hR : 0 < R) : x.F.scaling (length c R) x.F.o = x.F.o := by
  have hL : 0 < length c R :=
    mul_pos hR (Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum))
  have h := x.F.scalingLaw (length c R) hL 0 QG.Boson.zero_amplitude
  have hz : dilate (length c R) 0 = 0 := by
    funext k j
    simp [dilate]
  rwa [hz] at h

private def beforeLoad (j : Fin 3) : x.H.E :=
  Fin.cases x.F.o (fun l => A.change (A.one l)) j

private theorem beforeLoad_orthonormal (hv : x.J x.F.o = x.o) :
    Orthonormal ℂ (beforeLoad A) := by
  have hvac : ⟪x.F.o, x.F.o⟫_ℂ = 1 := by
    rw [← x.J.inner_map_map, hv]
    exact x.D.S.normalized
  have hRail : Orthonormal ℂ A.one :=
    (rail_orthonormal x.F A.canonicalStandard A.complexStandard).comp A.rails A.rails.injective
  have hEvenOdd (j : Fin 2) : ⟪x.F.o, A.change (A.one j)⟫_ℂ = 0 :=
    vacuum_inner_swapped_rail A.parity A.canonicalStandard A.standardAxial A.change A.commute _
  rw [orthonormal_iff_ite]
  intro k l
  induction k using Fin.cases <;> induction l using Fin.cases
  · simpa [beforeLoad] using hvac
  · simpa [beforeLoad, Ne.symm (Fin.succ_ne_zero _)] using hEvenOdd _
  · rw [← inner_conj_symm]
    simp [beforeLoad, hEvenOdd]
  · simpa [beforeLoad] using orthonormal_iff_ite.mp hRail _ _

private def fromOrthonormal {n : ℕ} {H : Hilbert} (v : Fin n → H.E) (h : Orthonormal ℂ v) :
    Iso (Dits n) H :=
  let b := EuclideanSpace.basisFun (Fin n) ℂ
  (b.toBasis.constr ℂ v).isometryOfOrthonormal (v := b.toBasis) b.orthonormal
    (by
      have he : b.toBasis.constr ℂ v ∘ b.toBasis = v :=
        funext (fun j => b.toBasis.constr_basis ℂ v j)
      rwa [he])

private theorem fromOrthonormal_ket {n : ℕ} {H : Hilbert} (v : Fin n → H.E)
    (h : Orthonormal ℂ v) (j : Fin n) : fromOrthonormal v h (ket j) = v j := by
  exact (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.constr_basis ℂ v j

/-- The three-letter preparation, with the one common load applied linearly
after the fixed undilated preparation. -/
def enter (hv : x.J x.F.o = x.o) : Iso Letters x.H :=
  (loaded B i R).toLinearIsometry.comp (fromOrthonormal _ (beforeLoad_orthonormal A hv))

private theorem enter_eq_loaded (hv : x.J x.F.o = x.o) (j : Fin 3) :
    enter (R := R) A hv (ket j) = loaded B i R (beforeLoad A j) := by
  change loaded B i R (fromOrthonormal _ _ (ket j)) = _
  rw [fromOrthonormal_ket]

theorem enter_bare (hR : 0 < R) (hv : x.J x.F.o = x.o) :
    enter (R := R) A hv (ket 0) = QG.Canonical.BH.input B i R := by
  change loaded B i R (fromOrthonormal _ _ (ket 0)) = _
  rw [fromOrthonormal_ket]
  change QG.Canonical.BH.load (B.pair.ref i) w R 8
    (x.J (x.F.scaling (length c R) x.F.o)) = _
  rw [scaling_vacuum hR, hv]
  rfl

theorem enter_axial (hv : x.J x.F.o = x.o) (j : Fin 2) :
    enter (R := R) A hv (ket j.succ) =
      QG.Canonical.BH.load (B.pair.ref i) w R 8
        (x.J (x.F.scaling (length c R) (A.change (A.one j)))) := by
  change loaded B i R (fromOrthonormal _ _ (ket j.succ)) = _
  rw [fromOrthonormal_ket]
  rfl

/-- The canonical inclusion of the two occupied letters into the three-letter span. -/
def lift : Iso Qubit Letters :=
  fromOrthonormal (fun j : Fin 2 => ket j.succ) <|
    (EuclideanSpace.basisFun (Fin 3) ℂ).orthonormal.comp Fin.succ (Fin.succ_injective 2)

theorem lift_ket (j : Fin 2) : lift (ket j) = ket j.succ :=
  fromOrthonormal_ket _ _ j

/-- The launch sign follows from covariance of the common physical loading
and identification on the whole undilated carrier. -/
theorem launchParity (hv : x.J x.F.o = x.o)
    (hLoad : ∀ z, A.parity.flip (ordinary x (loaded B i R z)) =
      ordinary x (loaded B i R (A.parity.flip z))) :
    A.parity.launch A.change (enter (R := R) A hv) := by
  refine ⟨A.commute, ?_, fun j => ?_⟩
  · rw [enter_eq_loaded]
    change A.parity.flip (ordinary x (loaded B i R x.F.o)) =
      ordinary x (loaded B i R x.F.o)
    rw [hLoad, parity_vacuum]
  · rw [enter_eq_loaded]
    change A.parity.flip (ordinary x (loaded B i R (A.change (A.one j)))) =
      -ordinary x (loaded B i R (A.change (A.one j)))
    rw [hLoad, A.commute, Packet.one, parity_rail A.parity A.canonicalStandard A.standardAxial,
      map_neg, map_neg]
    exact x.J.symm.map_neg _

/-- Assemble the frozen columns with their actual prepared vectors and the
supplied terminal physical frame on those same rails. -/
def columns (hR : 0 < R) (hκ : 0 < κ) (hv : x.J x.F.o = x.o)
    (T : OscFrame w (Fin 5)) (number : QG.Canonical.NumberRails.Physical T A.rails)
    (terminal : ∀ j, T.q j = dilate (length c R) (QG.Canonical.BH.oddAxes L i true κ j false) ∧
      T.p j = dilate (length c R) (QG.Canonical.BH.oddAxes L i true κ j true))
    (hLoad : ∀ z, A.parity.flip (ordinary x (loaded B i R z)) =
      ordinary x (loaded B i R (A.parity.flip z))) : QG.Canonical.BH.Columns L i R κ where
  positive := ⟨hR, hκ⟩
  rails := A.rails
  standard := A.standard
  orthogonal := ⟨A.canonicalStandard, fun j _ => ⟨A.complexStandard j, A.orthogonal j _⟩⟩
  standardAxial := A.standardAxial
  physical := T
  number := number
  terminal := terminal
  initial := A.initial
  change := A.change
  exchange := A.exchange
  one := A.one
  wave := fun j => rail_wave x.F A.canonicalStandard (A.rails j)
  enter := enter A hv
  bare := enter_bare A hR hv
  axial := enter_axial A hv
  parity := A.parity
  launchParity := launchParity A hv hLoad
  lift := lift
  pair := lift_ket

end QG.Scalar.Binding.AxialLaunch
