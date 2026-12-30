import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingLadder
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingDriveVariation
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Differentiating the exact finite compression on the fixed endpoint cut. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory.NativePilotAdmission

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations QG.Canonical.PilotSettings
  QG.Canonical.StationSources QG.Recognition
open QG.ScalarModel.Stations (Record)
open private grazingOccupations upward downward grazingTransfer from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingCompression
open private grazingWindow_data grazingEndpoint_laws from QG.Scalar.Measurements.Survey.Apparatus.NativePilotGrazingForm

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]

omit [Fintype ι] in
private theorem grazing_up_add (u v : ι → Bool → ℝ) (n : ι → ℕ) (i : ι) :
    upward (u + v) n i = upward u n i + upward v n i := by
  simp only [upward, Pi.add_apply, Complex.ofReal_add]
  ring

omit [Fintype ι] in
private theorem grazing_down_add (u v : ι → Bool → ℝ) (n : ι → ℕ) (i : ι) :
    downward (u + v) n i = downward u n i + downward v n i := by
  simp only [downward, Pi.add_apply, Complex.ofReal_add]
  ring

omit [Fintype ι] in
private theorem grazing_up_smul (s : ℝ) (u : ι → Bool → ℝ) (n : ι → ℕ) (i : ι) :
    upward (s • u) n i = (s : ℂ) * upward u n i := by
  simp only [upward, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

omit [Fintype ι] in
private theorem grazing_down_smul (s : ℝ) (u : ι → Bool → ℝ) (n : ι → ℕ) (i : ι) :
    downward (s • u) n i = (s : ℂ) * downward u n i := by
  simp only [downward, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

/-- The actual compressed quadrature is continuous and real-linear in its
coefficient pair, with the physical frame and occupation cut fixed. -/
def grazingCompressionCLM (T : OscFrame w ι) (cut : Op x.H) (cap : ℝ) :
    (ι → Bool → ℝ) →L[ℝ] Op x.H :=
  LinearMap.toContinuousLinearMap {
    toFun := grazingCompression T cut cap
    map_add' := by
      intro u v
      unfold grazingCompression
      simp only [grazing_up_add, grazing_down_add, add_smul, Finset.sum_add_distrib]
      abel
    map_smul' := by
      intro s u
      unfold grazingCompression
      simp only [RingHom.id_apply, grazing_up_smul, grazing_down_smul, mul_smul,
        ← Complex.coe_smul s, Finset.smul_sum, smul_add] }

/-- A derivative of the true coefficients yields the derivative of the
literal compression. -/
theorem grazingCompression_hasDerivAt (T : OscFrame w ι) (cut : Op x.H) (cap : ℝ)
    {u : ℝ → ι → Bool → ℝ} {v : ι → Bool → ℝ} {t : ℝ}
    (hu : HasDerivAt u v t) :
    HasDerivAt (fun s => grazingCompression T cut cap (u s)) (grazingCompression T cut cap v) t :=
  (grazingCompressionCLM T cut cap).hasFDerivAt.comp_hasDerivAt t hu

/-- The derivative in physical time (s) carries one inverse factor of
(L) relative to the derivative in the transported coefficient time. -/
theorem grazingCompression_hasDerivAt_physical (T : OscFrame w ι) (cut : Op x.H) (cap : ℝ)
    {L : ℝ} {u : ℝ → ι → Bool → ℝ} {v : ι → Bool → ℝ} {s : ℝ}
    (hu : HasDerivAt u v (s / L)) :
    HasDerivAt (fun t => grazingCompression T cut cap (u (t / L)))
      (L⁻¹ • grazingCompression T cut cap v) s := by
  have ht : HasDerivAt (fun t : ℝ => t / L) L⁻¹ s := by
    simpa only [id_eq, one_div] using (hasDerivAt_id s).div_const L
  exact (grazingCompression_hasDerivAt T cut cap hu).scomp s ht

variable {L : ℝ} {e : Canonical.Background x} {H : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b H} {N : ℕ} {C : ℝ} {T : PilotPlan w P N L C}
  {i : Fin 6} {r : Record} {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ}
  {F : Bool → BumpFrame w}

private theorem grazingCap_nonnegative (site : T.sites i r = .grazing y p u date F) :
    0 ≤ C * ((T.arms i r).P : ℝ) := by
  have h := (grazingWindow_data T i r site).1 false
  rcases h with ⟨_, _, hn, hNC, _⟩
  have hn' : 0 < ((F false).n : ℝ) := by exact_mod_cast hn
  have hC := pos_of_mul_pos_left (hn'.trans_le hNC) (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  exact mul_nonneg hC.le (Nat.cast_nonneg _)

/-- The instantaneous norm estimate applies directly to the literal
compressed generator where the original endpoint powers the drive. -/
theorem pilotGrazing_endpoint_sharp_norm
    (site : T.sites i r = .grazing y p u date F) (side : Bool) {t : ℝ}
    (ht : t ∈ bumpDates u (date side)) :
    let a := T.arms i r
    ‖a.cut t * a.generator t * a.cut t‖ ≤
      2 * ‖grazingQuadratureVector ((F side).coefficients t)‖ * Real.sqrt (C * a.P) := by
  let a := T.arms i r
  obtain ⟨hCut, hEndpoint⟩ := grazingEndpoint_laws T i r site side
  obtain ⟨hActual, hLinear⟩ := hEndpoint t ht
  change ‖a.cut t * a.generator t * a.cut t‖ ≤ _
  rw [hActual, grazingCompression_eq _ _ _ _ _ hLinear]
  exact grazingCompression_sharp_norm _ _ _ (grazingCap_nonnegative site) hCut _

/-- Bounds on the scaled-time coefficients of the original two endpoint
quadratures suffice for their operator-norm jets. The coefficient extension
need only agree on the powered support. -/
theorem grazingCompressionJets_of_coefficients
    (site : T.sites i r = .grazing y p u date F)
    (U : ∀ side : Bool, ℝ → Fin (F side).n → Bool → ℝ)
    (smooth : ∀ side, ContDiff ℝ 1 (U side))
    (physical : ∀ side t, t ∈ bumpDates u (date side) → U side t = (F side).coefficients t)
    {M D : ℝ}
    (normBound : ∀ side t, t ∈ bumpDates u (date side) → ‖grazingQuadratureVector (U side t)‖ ≤ M)
    (derivBound : ∀ side t, t ∈ bumpDates u (date side) →
      ‖grazingQuadratureVector (deriv (U side) t)‖ ≤ D * T.K i) :
    Nonempty (GrazingCompressionJets (T.arms i r) u date F C (T.K i)
      (2 * M * Real.sqrt C) (2 * D * Real.sqrt C)) := by
  let a := T.arms i r
  let cap := C * (a.P : ℝ)
  let G (side : Bool) (t : ℝ) := grazingCompression (F side).frame (F side).cut cap (U side t)
  have hcap : 0 ≤ cap := grazingCap_nonnegative site
  have hCut (side : Bool) : ∀ n z, (F side).cut ((F side).frame.V n z) =
      if (∑ i, (n i : ℝ)) ≤ cap then (F side).frame.V n z else 0 :=
    (grazingEndpoint_laws T i r site side).1
  have hs (side : Bool) : ContDiff ℝ 1 (G side) :=
    (grazingCompressionCLM (F side).frame (F side).cut cap).contDiff.comp (smooth side)
  have hG (side : Bool) (t : ℝ) :
      deriv (G side) t = grazingCompression (F side).frame (F side).cut cap (deriv (U side) t) :=
    (grazingCompression_hasDerivAt (F side).frame (F side).cut cap
      ((smooth side).differentiable (by simp) t).hasDerivAt).deriv
  refine ⟨⟨G, hs, ?_, ?_, ?_, ?_⟩⟩
  · intro side t ht
    change grazingCompression (F side).frame (F side).cut cap (U side t) = _
    rw [physical side t ht]
  · intro side t _
    exact grazingCompression_selfAdjoint _ _ _ hcap (hCut side) _
  · intro side t ht
    calc
      _ ≤ 2 * ‖grazingQuadratureVector (U side t)‖ * Real.sqrt cap :=
        grazingCompression_sharp_norm _ _ _ hcap (hCut side) _
      _ ≤ 2 * M * Real.sqrt cap := by gcongr; exact normBound side t ht
      _ = _ := by rw [show cap = (a.P : ℝ) * C by exact mul_comm ..,
        Real.sqrt_mul (Nat.cast_nonneg _)]; ring
  · intro side t ht
    rw [hG]
    calc
      _ ≤ 2 * ‖grazingQuadratureVector (deriv (U side) t)‖ * Real.sqrt cap :=
        grazingCompression_sharp_norm _ _ _ hcap (hCut side) _
      _ ≤ 2 * (D * T.K i) * Real.sqrt cap := by gcongr; exact derivBound side t ht
      _ = _ := by rw [show cap = (a.P : ℝ) * C by exact mul_comm ..,
        Real.sqrt_mul (Nat.cast_nonneg _)]; ring

/-- The coefficients named in the grazing arm transport law, evaluated
on the original predicted singleton history and the fixed endpoint frame. -/
def grazingTransportedCoefficients (S : History → Tangent) (T : PilotPlan w P N L C)
    (i : Fin 6) (r : Record) (F : BumpFrame w) (f : Amp) (t : ℝ) : Fin F.n → Bool → ℝ :=
  coordinates (F.q (T.K i)) (F.p (T.K i)) ((S [(P.z (T.predict i r).val, t)]).direct f)

/-- A coefficient jet hypothesis on the actual transported input gives
operator-norm jets for the original installed compression. The matched
path, cap, predicted history and endpoint frames come from the plan. -/
theorem grazingCompressionJets_of_pairedFlight (S : History → Tangent)
    (site : T.sites i r = .grazing y p u date F) (flight : pairedFlight S T i r)
    {M D : ℝ}
    (transported : ∀ f : Amp, Amplitude f → normAmp f ≤ C →
      (∀ side t, t ∈ bumpDates u (date side) →
        (F side).coefficients t = grazingTransportedCoefficients S T i r (F side) f t) →
      ∃ U : ∀ side : Bool, ℝ → Fin (F side).n → Bool → ℝ,
        (∀ side, ContDiff ℝ 1 (U side)) ∧
        (∀ side t, t ∈ bumpDates u (date side) →
          U side t = grazingTransportedCoefficients S T i r (F side) f t) ∧
        (∀ side t, t ∈ bumpDates u (date side) → ‖grazingQuadratureVector (U side t)‖ ≤ M) ∧
        (∀ side t, t ∈ bumpDates u (date side) →
          ‖grazingQuadratureVector (deriv (U side) t)‖ ≤ D * T.K i)) :
    Nonempty (GrazingCompressionJets (T.arms i r) u date F C (T.K i)
      (2 * M * Real.sqrt C) (2 * D * Real.sqrt C)) := by
  unfold pairedFlight at flight
  rw [site] at flight
  obtain ⟨f, hAmp, hNorm, hFrame⟩ := flight
  have hFrame' : ∀ side t, t ∈ bumpDates u (date side) →
      (F side).coefficients t = grazingTransportedCoefficients S T i r (F side) f t := hFrame
  obtain ⟨U, hSmooth, hSame, hBounds, hDeriv⟩ := transported f hAmp hNorm hFrame'
  exact grazingCompressionJets_of_coefficients site U hSmooth
    (fun side t ht => (hSame side t ht).trans (hFrame' side t ht).symm) hBounds hDeriv

end QG.Scalar.Laboratory.NativePilotAdmission
