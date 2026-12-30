import QG.Scalar.Measurements.Stations.Optics.StationLowConformal
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterLowPotentials

/-! Smooth regular coefficients for the low conformal potentials. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Separate the scalar pole with a smooth remainder on an open neighborhood of the cone. -/
theorem StationProbeChart.lowSmooth {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}
    {P : SeedDiamondRawInputs e z τ b} {Q : QuotientPoint → QuotientPoint}
    {u v : QuotientPoint → ℝ} (h : StationProbeChart P b 0 Q u v)
    (hχ : Completion χ) (hz : Seed c χ θ z) (L : SeedMasterLowChart P)
    (hMap : ∀ p : QuotientPoint, 0 ≤ p.1 → p.1+p.2 ≤ b → 0 ≤ p.2 → Q p ∈ L.U ×ˢ L.I)
    {Ω : Set QuotientPoint} (ho : IsOpen Ω)
    (hΩ : ∀ p : QuotientPoint, 0 ≤ p.1 → p.1+p.2 ≤ b → 0 ≤ p.2 → p ∈ Ω)
    (hQ : ContDiffOn ℝ ∞ Q Ω) (hu : ContDiffOn ℝ ∞ u Ω)
    (j : ModeIndex) (hj : j.degree < 2) :
    let n := (order true j : ℝ)
    ∃ O : Set QuotientPoint, IsOpen O ∧
      (∀ p : QuotientPoint, 0 ≤ p.1 → p.1+p.2 ≤ b → 0 ≤ p.2 → p ∈ O) ∧
      ∃ R : QuotientPoint → ℝ, ContDiffOn ℝ ∞ R O ∧
        ∀ p : QuotientPoint, 0 ≤ p.1 → p.1+p.2 ≤ b → 0 < p.2 →
          stationLowPotential P Q j p = n*(n+1)/p.2^2 + R p := by
  intro n
  let O := Ω ∩ Q ⁻¹' (L.U ×ˢ L.I)
  have hO : IsOpen O := hQ.continuousOn.isOpen_inter_preimage ho (L.open_u.prod L.open_i)
  have hQO : ContDiffOn ℝ ∞ Q O := hQ.mono inter_subset_left
  have huO : ContDiffOn ℝ ∞ u O := hu.mono inter_subset_left
  have hD := hQO.fderiv_of_isOpen hO (m := ∞) (by simp)
  have hRho : ContDiffOn ℝ ∞ (stationPolarRho Q) O :=
    (hD.clm_apply (contDiffOn_const (c := ((1,1) : QuotientPoint)))).fst.neg.div_const 2
  have hKappa : ContDiffOn ℝ ∞ (stationPolarKappa Q) O :=
    (hD.clm_apply (contDiffOn_const (c := ((1,-1) : QuotientPoint)))).snd.neg
  let rate (p : QuotientPoint) := stationPolarRho Q p * stationPolarKappa Q p
  let a := n*(n+1)
  let Bpot (q : QuotientPoint) :=
    if j.degree = 0 then seedMonopolePotential P q else seedMasterPolarPotential P 2 q 1 1
  obtain ⟨B₀, B₁, hB₀, hB₁, hPotentials⟩ := L.seedMaster_lowPotentials hχ hz
  obtain ⟨B, hB, hRem⟩ : ∃ B : QuotientPoint → ℝ, ContDiffOn ℝ ∞ B (L.U ×ˢ L.I) ∧
      ∀ q ∈ L.positive, Bpot q + a * P.fields.k q / q.2^2 = B q := by
    by_cases hZero : j.degree = 0
    · have ha : a = 2 := by norm_num [a, n, order, hZero]
      exact ⟨B₀, hB₀, fun q hq => by
        simpa only [Bpot, ite_eq_left hZero, ha] using (hPotentials q hq).1⟩
    · have hOne : j.degree = 1 := by omega
      have ha : a = 12 := by norm_num [a, n, order, hOne]
      exact ⟨B₁, hB₁, fun q hq => by
        simpa only [Bpot, ite_eq_right hZero, ha] using (hPotentials q hq).2⟩
  let R (p : QuotientPoint) := a * u p - rate p * B (Q p)
  have hComp : ContDiffOn ℝ ∞ (fun p => B (Q p)) O := hB.comp hQO (fun _ hp => hp.2)
  have hR : ContDiffOn ℝ ∞ R O :=
    (contDiffOn_const.mul huO).sub ((hRho.mul hKappa).mul hComp)
  refine ⟨O, hO, fun p ht hb hr => ⟨hΩ p ht hb hr, hMap p ht hb hr⟩, R, hR, ?_⟩
  intro p ht hb hr
  obtain ⟨_, hPatch, _, _, _, _, _, hAngle⟩ := h.nullRates ht hb hr
  have hIn := hMap p ht hb hr.le
  have hPositive : Q p ∈ L.positive := ⟨hIn.1, hIn.2, hPatch.2.2⟩
  change (1+p.2^2*u p)/p.2^2 = rate p * P.fields.k (Q p) / (Q p).2^2 at hAngle
  have hScale : rate p * (a * P.fields.k (Q p) / (Q p).2^2) =
      a / p.2^2 + a * u p := by
    calc
      _ = a * (rate p * P.fields.k (Q p) / (Q p).2^2) := by ring
      _ = _ := by
        rw [← hAngle]
        field_simp [hr.ne']
  change -(rate p) * Bpot (Q p) = a / p.2^2 + R p
  rw [eq_sub_of_add_eq (hRem _ hPositive), neg_mul, mul_sub, neg_sub, hScale]
  unfold R
  ring

end QG.Scalar.Measurements.Stations
