import QG.Scalar.Scattering.Reserves.ReserveAxialHalves
import QG.Scalar.Scattering.Reserves.ReserveAxialMultiplicity
import QG.Scalar.Scattering.Reserves.ReserveAxialCovariance
import QG.Scalar.Scattering.Reserves.ReserveAxialBose
import QG.Scalar.Scattering.Reserves.ReserveLargeAssembly

/-! The fixed-spatial multiplicity in each of the two closed reserve lanes. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Canonical.CellReserve Canonical.RadialDelay
open private transport_const_mul from QG.Scalar.Scattering.LateTime.Groups.LogMassReconstruct

variable {c : Constants} {M : UpperMesh}

/-- In each half of a large reserve and at every eligible spatial momentum,
each axial character and scalar parity has an orthonormal sequence of
screened Bose rest columns. The character is stated in forward coordinates
on the canonical spin transport, and all columns use the same shape field
and physical rest measure as the corresponding lane. -/
theorem reserveHalf_axialMultiplicity (C : Blocks M)
    (ϑ : Cutoff) (j m : ℕ) (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8) (right : Bool)
    (P : Space3) (hP : eligible c M j P) (s : ℤ) (odd : Bool) :
    ∃ e f : Space3, ‖e‖ = 1 ∧ ‖f‖ = 1 ∧ ⟪e,f⟫_ℝ = 0 ∧
      (ℝ ∙ e) ⊔ (ℝ ∙ f) = (ℝ ∙ P)ᗮ ∧
      ∃ v : ℕ → ReserveAxialHilbert m, Orthonormal ℂ v ∧
        ∀ l, ∃ u : Shell (m+4) → ReserveSpinSpace (m+4),
          Measurable u ∧ v l =ᵐ[reserveAxialMeasure m] u ∧
          (∀ q ∉ reserveHalfShapes (c := c) C ϑ j m right P, u q = 0) ∧
          (∀ q, SpinScreened q (u q).ofLp) ∧
          (∀ (q : Shell (m+4)) (i : Spins (m+4)) (σ : Equiv.Perm (Fin (m+4))),
            (u (q ∘ σ)).ofLp (i ∘ σ) = (u q).ofLp i) ∧
          (∀ q i, reserveScalarSign i * (u q).ofLp i =
            (if odd then -1 else 1) * (u q).ofLp i) ∧
          ∀ (R : Space3 ≃ₗᵢ[ℝ] Space3) (L : Lorentz),
            (∀ p : Four, L.L p = (p.1, R p.2)) → R P = P →
            ∀ a b : ℝ, a^2 + b^2 = 1 →
              R e = a • e + b • f → R f = -b • e + a • f →
              ∀ q, (u (R ∘ q)).ofLp =
                (((a : ℂ) + (b : ℂ) * Complex.I) ^ s) • transport L.L q (u q).ofLp := by
  obtain ⟨e,f,he,hf,hef,hplane⟩ := reserveAxialPlaneFrame_exists hP.1
  obtain ⟨v,hv,hw⟩ := reserveAxialBand_orthonormal (ϑ := ϑ) (m := m) C hP hfloor e f hplane s odd
  have hseq := reserveAxialBand_sequence (ϑ := ϑ) (m := m) C hP hfloor
  let b (l : ℕ) := 2*l + if right then 1 else 0
  have hb : Function.Injective b := by
    intro a d had
    change 2*a + (if right then 1 else 0) = 2*d + (if right then 1 else 0) at had
    omega
  refine ⟨e,f,he,hf,hef,hplane,v ∘ b,hv.comp b hb,fun l => ?_⟩
  obtain ⟨d,_,hrep⟩ := hw (b l)
  let D := reserveAxialInterval (b l)
  let U := reserveAxialBand (c := c) C ϑ j m P D
  let u := reserveAxialColumn U P e f s odd
  refine ⟨d • u, (measurable_reserveAxialColumn (hseq.1 (b l)).1.measurableSet P e f s odd).const_smul d,
    hrep, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    have hn : q ∉ unitShapes (m+4) ∩ U := fun hs => hq (reserveHalfShapes_contains (c := c) (ϑ := ϑ) (m := m) C hP hfloor right l hs)
    change d • u q = 0
    exact (congrArg (d • ·) (reserveAxialColumn_zero hn P e f s odd)).trans (smul_zero _)
  · intro q
    exact spinScreened_const_mul (d : ℂ) (reserveAxialColumn_screen C P e f D s odd q)
  · intro q i σ
    change (d : ℂ) * (u (q ∘ σ)).ofLp (i ∘ σ) = (d : ℂ) * (u q).ofLp i
    exact congrArg ((d : ℂ) * ·) (reserveAxialColumn_perm (c := c) (ϑ := ϑ) (j := j) C P e f D s odd q i σ)
  · intro q i
    have h := reserveAxialColumn_parity (c := c) (ϑ := ϑ) (j := j) (m := m) C P e f D s odd q i
    change reserveScalarSign i * ((d : ℂ) * (u q).ofLp i) =
      (if odd then -1 else 1) * ((d : ℂ) * (u q).ofLp i)
    calc
      _ = (d : ℂ) * (reserveScalarSign i * (u q).ofLp i) := by ring
      _ = (d : ℂ) * ((if odd then -1 else 1) * (u q).ofLp i) := congrArg ((d : ℂ) * ·) h
      _ = _ := by ring
  · intro R L hL hRP a b hab ha hb q
    have hr := reserveAxialColumn_rotate (c := c) (ϑ := ϑ) (j := j) (m := m)
      C R L hL hRP e f a b hab ha hb D s odd q
    funext i
    change (d : ℂ) * (u (R ∘ q)).ofLp i =
      (((a : ℂ) + (b : ℂ) * Complex.I) ^ s) *
        transport L.L q (fun i => (d : ℂ) * (u q).ofLp i) i
    rw [transport_const_mul]
    have hi := congrFun hr i
    change (u (R ∘ q)).ofLp i =
      (((a : ℂ) + (b : ℂ) * Complex.I) ^ s) * transport L.L q (u q).ofLp i at hi
    rw [hi]
    ring

end QG.Scalar.Scattering
