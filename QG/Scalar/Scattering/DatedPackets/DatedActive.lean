import QG.Scalar.Scattering.DatedPackets.DatedTensorActive
import QG.Scalar.Scattering.DatedPackets.DatedGapScalar

/-! The two active rows of the first flight on a common annulus.
The factor L divides out exactly one power of the small parameter. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Recognition QG.Scalar.Integration.RegisteredSplitting

variable {N : ℕ} {c : Constants} {w : SplittingWindows N c}
    {W : Canonical.RadialDelay.Windows} {j₀ : ℕ} {C : WickVertexCubeFamily N}
    {x : Realized c} {S : Sectors x.H} {Z : Unitary x.H x.H}
    {U : Fin 2 → ℕ → Op x.H} {Γ : Fin 2 → Spectrum x.H}

variable {p : Packets x} {T B : Op x.H} {cut : ShearCut} {D : RareGapCut} {b : ℕ} {E r R L : ℝ}

open private tensorScalarSector from QG.Scalar.Fields.Returns.Laws.RareFilterGraph
open private rarePairPrefactor from QG.Scalar.Fields.Returns.Laws.RareFilters
open private orderedCount_wave_same from QG.Scalar.Scattering.Products.OrderedPower

theorem datedCount_inverse {H : Hilbert} (S : Sectors H) (hL : 0 < L) (n : ℕ) (v : H.E) :
    (S.scaling L).symm (orderedCount S n v) = orderedCount S n ((S.scaling L).symm v) := by
  have h (y : H.E) : orderedCount S n (S.scaling L y) = S.scaling L (orderedCount S n y) :=
    QG.Scalar.Integration.fock_number_scaling (S.fock 1) hL (measurableSet_singleton (n : ℝ)) _
  apply (S.scaling L).injective
  rw [← h, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]

theorem datedScalar_flight {f : Amp} (t : ℝ) (hf : ScalarOnly f) :
    ScalarOnly (freeFlight t f) := by
  filter_upwards [hf] with k hk i l
  simp [freeFlight, hk i l]

/-- The tensor-first and tensor-second entries before the spectator. -/
def datedScalarPair (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (L : ℝ) (j : MarkKind) (f : Amp) : Sector 2 :=
  tensorScalarSector (fun z i l =>
    let P := rarePairPrefactor c z i l
    let s := ((‖z.1‖ + ‖z.2‖ + ‖z.1 + z.2‖ : ℝ) : ℂ)
    (Complex.I * datedFlightMark j sc * (rareShearFilter cut L z : ℂ) *
      (P / s) + (rareGapFilter cut D L z : ℂ) *
      (P * (1 / (rareSplitGap z : ℂ) - 1 / s))) * f (z.1 + z.2) sc)

/-- Both entries hold simultaneously at every date and on every
product, including products used in the ordered density argument. -/
structure DatedActive (p : Packets x) (S : Sectors x.H) (T B : Op x.H)
    (cut : ShearCut) (D : RareGapCut) (E r R L : ℝ) : Prop where
  pos : 0 < L
  energy : ∀ n : ℕ, n ≤ 3 → (n : ℝ) * c.hbar * (R/L) ≤ E
  scalar : ∀ f, Amplitude f → ScalarOnly f → inBand r R f → ∀ j : MarkKind,
    let g := dilate L f
    let v := p.single (fun k i => datedFlightMark j i * g k i)
    x.F.wave 2 ((L : ℂ) • (S.scaling L).symm (Complex.I • T v + B (p.single g))) =ᵐ[volume]
      datedScalarPair c cut D L j f
  join : ∀ f g, Amplitude f → Amplitude g → TensorOnly f → TensorOnly g →
    inBand r R f → inBand r R g → ∀ l m δ : ℂ,
      DatedTensorWave x cut D L (l*(6/c.hbar)) (m*(6/c.hbar)) (δ*(c.hbar : ℂ)⁻¹) f g
        ((L : ℂ) • (S.scaling L).symm
          (datedTensorVector p S T B l m δ (dilate L f) (dilate L g)))

theorem DatedGapSum.active (p : Packets x) (hB : DatedGapSum x S Γ b E B)
    (hE : 0 < E) (hd : 25 ≤ w.d) (h : Scheduled W j₀ w)
    (hF : x.F = S.fock c.hbar)
    (hU : ∀ i, w.DatedWindow C (ramp c) (profile c) S (U i))
    (hLimit : ∀ i, w.DatedLimit x S i (U i) (Γ i))
    (hT : OrderedVertex S (lateShear c) T) (white : WhiteBasis)
    (hr : 0 < r) (hR : 0 < R) :
    ∀ᶠ L : ℝ in atTop,
      DatedActive p S T B (lateShear c).cut (datedGapCut c W j₀ w.d) E r R L := by
  filter_upwards [hB.scalar hE h hd hF p hU hLimit hT white hr hR,
    hB.join (R := R) p hE hd h hF hU hLimit hT white hr, eventually_gt_atTop (0 : ℝ),
    eventually_ge_atTop (3*c.hbar*R/E)] with L hScalar hJoin hL hLarge
  refine ⟨hL,?_,?_,hJoin⟩
  · intro n hn
    rw [← mul_div_assoc, div_le_iff₀ hL, mul_comm E L]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show (n : ℝ) ≤ 3 by exact_mod_cast hn) c.quantum.le) hR.le).trans ((div_le_iff₀ hE).mp hLarge)
  · intro f hf hs hb j g v
    have hg := dilate_valid hL hf
    let m : Amp := fun k i => datedFlightMark j i * g k i
    have hm : Amplitude m := (datedFlight_mark p S hF j hg).1
    have hv : (fun k i => datedFlightMark j i * (L • g) k i) = (L : ℂ) • m := by
      funext k i
      simp only [m, Pi.smul_apply, Complex.real_smul, smul_eq_mul, mul_left_comm]
    have hA := hScalar f hf hs hb j
    change S.wave 2 ((S.scaling L).symm (orderedCount S 2
        (Complex.I • T (p.single (fun k i => datedFlightMark j i * (L • g) k i)) +
          B (p.single (L • g))))) =ᵐ[volume] _ at hA
    rw [hv, RCLike.real_smul_eq_coe_smul (K := ℂ) L g, single_smul p hg, single_smul p hm,
      map_smul, map_smul, smul_comm Complex.I] at hA
    rw [datedCount_inverse S hL] at hA
    rw [hF]
    refine (orderedCount_wave_same S 2 _).symm.trans ?_
    rw [← map_smul, smul_add]
    exact hA

end QG.Scalar.Scattering
