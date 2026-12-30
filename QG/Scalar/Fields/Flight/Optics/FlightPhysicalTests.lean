import QG.Scalar.Fields.Flight.Optics.FlightProbeDensity
import QG.Scalar.Fields.Flight.Optics.FlightWardDual

/-! Fixed annular probes of the two incident norms on one positive cone.
The probe and its displacement are selected before any test profile. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Canonical.Null QG.Scalar.Laboratory QG.Scalar.Measurements.Stations
open Barriers (modes)
open private score_screen from QG.Scalar.Laboratory.Controls.ScoreModes
open private annular_toEnergy from QG.Scalar.Laboratory.Newton.Probes.NewtonHitModes

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {τ b C : ℝ} {z : Label} {χ : Test} {θ : Param}
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)

/-- The response on a smooth finite test is exactly the integral of the
test against the derivative of the actual unrestricted master read. -/
def FlightWardRead (T : Amp → FaceAffineL2 (P.realize hχ hz).B) : Prop :=
  let D := P.realize hχ hz
  let hb := D.regular.2.2.2.2.2.2.1
  ∀ f : Amp, Annular f → ∃ w : Label, amplitude c.hbar w = f ∧
    ∃ K R A, Green c D.g D.field D.slab K R true ∧ Green c D.g D.field D.slab K A false ∧
      A-R = faceWardVariation D w ∧ ∃ V : SeedMasterMove P hχ hz (A-R),
        ∀ (G : Profile) (s : Finset ModeIndex) (hG : smoothList G (Ioo 0 D.B)),
          Function.support G ⊆ ↑s →
          (∑ j ∈ s, ∫ t in (0:ℝ)..D.B, G j t * deriv (V.read modes j) t) =
            ⟪facePosition hb (faceEnergyDomain_smooth (positive := true) hb hG),T f⟫_ℝ

theorem flight_physical_tests (hd : Canonical.Regular e (stripHistory z τ)) :
    let D := P.realize hχ hz
    let hb := D.regular.2.2.2.2.2.2.1
    Strict D C true → FacePolarCertified D → StationConeControl D →
    ∀ W : StationEnergyFamily D true,
    (∀ J : StationCompactSource D, ∃ U : SeedMasterMove P hχ hz (W.A J.slab-W.R J.slab),
      W.read modes J.val = U.read modes) →
    ∃ T : Amp → FaceAffineL2 D.B, FlightWardRead P hχ hz T ∧
      ∀ (J : StationCompactSource D) (M : ℝ), 0 ≤ M →
        let a := facePosition hb (W.read_energy modes J)
        (normAmp (W.incident J) ≤ M ↔ ∀ f, Annular f → |⟪a,T f⟫_ℝ| ≤ M * normAmp f) ∧
        (normAmp (W.v J.slab) ≤ M ↔ ∀ f, Annular f → |⟪a,T (toEnergy c f)⟫_ℝ| ≤ M * normAmp f) := by
  intro D hb hStrict hCert hc W hMaster
  choose K R A hR hA hWard V g u hRead _ hSum hPair using
    flight_probe_density P hχ hz hd hStrict hCert hc W hMaster
  choose w hw using fun f (hf : Annular f) =>
    annularAmplitude_exists_label c.quantum hf (score_screen hf)
  let T (f : Amp) : FaceAffineL2 D.B := if hf : Annular f then u (w f hf) else 0
  have hT f (hf : Annular f) : T f = u (w f hf) := dite_eq_left hf
  refine ⟨T,?_,?_⟩
  · intro f hf
    let p := w f hf
    refine ⟨p,hw f hf,K p,R p,A p,hR p,hA p,hWard p,V p,?_⟩
    intro G s hG hs
    rw [hT f hf,← (hSum p (faceEnergyDomain_smooth hb hG)).tsum_eq,tsum_eq_sum (s := s)]
    · apply Finset.sum_congr rfl
      intro j _
      rw [intervalIntegral.integral_of_le hb.le,intervalIntegral.integral_of_le hb.le,
        integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      have h : (V p).read modes j =ᶠ[𝓝 t] g p j :=
        (isOpen_Ioo.eventually_mem ht).mono fun _ hu => hRead p j hu
      exact congrArg (G j t * ·) h.deriv_eq
    · intro j hj
      have e : G j = 0 := Function.notMem_support.mp fun he => hj (hs he)
      simp [e]
  intro J M hM a
  have hq : 0 < 2*c.hbar := mul_pos two_pos c.quantum
  have hEq (f : Amp) (hf : Annular f) (r : ℝ) :
      (∃ p : Label, amplitude c.hbar p = f ∧
        |sourcePair D.g J.val (faceWardVariation D p)| ≤ 2*c.hbar * r) ↔
      |⟪a,T f⟫_ℝ| ≤ r := by
    have hValue (p : Label) (hp : amplitude c.hbar p = f) :
        sourcePair D.g J.val (faceWardVariation D p) = 2*c.hbar * ⟪a,T f⟫_ℝ := by
      rw [hT f hf,← hPair (w f hf) J]
      exact (W.dual J.slab p).trans ((congrArg
        (fun y => 2*c.hbar * (pairAmp y (W.incident J)).im) (hp.trans (hw f hf).symm)).trans
        (W.dual J.slab (w f hf)).symm)
    constructor
    · rintro ⟨p,hp,h⟩
      rwa [hValue p hp,abs_mul,abs_of_pos hq,mul_le_mul_iff_right₀ hq] at h
    · intro h
      exact ⟨w f hf,hw f hf,by
        rwa [hValue _ (hw f hf),abs_mul,abs_of_pos hq,mul_le_mul_iff_right₀ hq]⟩
  obtain ⟨hm,he⟩ := flight_ward_dual W J hM
  exact ⟨hm.trans (forall_congr' fun f => forall_congr' fun hf => hEq f hf _),
    he.trans (forall_congr' fun f => forall_congr' fun hf => hEq _ (annular_toEnergy c hf) _)⟩

end QG.Scalar.Fields
