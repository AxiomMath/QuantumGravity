import QG.Scalar.Measurements.Stations.Rays.StationPolarConformal
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterScaledPotential

/-! Smooth fixed-harmonic polar coefficients on an open neighborhood of the cone. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The connection and the potential with its centrifugal part removed
extend smoothly across the axis at each fixed high harmonic. -/
theorem StationProbeChart.polarSmooth {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}
    {P : SeedDiamondRawInputs e z τ b} {Q : QuotientPoint → QuotientPoint}
    {u v : QuotientPoint → ℝ} (h : StationProbeChart P b 0 Q u v)
    (hχ : Completion χ) (hz : Seed c χ θ z)
    {Ω : Set QuotientPoint} (ho : IsOpen Ω)
    (hΩ : ∀ p : QuotientPoint, 0 ≤ p.1 → p.1+p.2 ≤ b → 0 ≤ p.2 → p ∈ Ω)
    (hQ : ContDiffOn ℝ ∞ Q Ω) (hu : ContDiffOn ℝ ∞ u Ω) {a : ℝ} (ha : 6 ≤ a) :
    ∃ O : Set QuotientPoint, IsOpen O ∧
      (∀ p : QuotientPoint, 0 ≤ p.1 → p.1+p.2 ≤ b → 0 ≤ p.2 → p ∈ O) ∧
      ∃ A Z : QuotientPoint → Block2,
        (∀ i j, ContDiffOn ℝ ∞ (fun p => A p i j) O) ∧
        (∀ i j, ContDiffOn ℝ ∞ (fun p => Z p i j) O) ∧
        ∀ p : QuotientPoint, 0 ≤ p.1 → p.1+p.2 ≤ b → 0 < p.2 →
          stationPolarConnection P Q a p = A p ∧
          stationPolarPotential P Q a p = (a/p.2^2) • (1 : Block2) + Z p := by
  obtain ⟨U, hU, hCore, A₀, Z₀, hA₀, hZ₀, hCoeff⟩ := P.seedMaster_highPotentials hχ hz
  let lift (p : QuotientPoint) := (a⁻¹,Q p)
  let O := Ω ∩ lift ⁻¹' U
  have hLift : ContDiffOn ℝ ∞ lift Ω := contDiffOn_const.prodMk hQ
  have hOpen : IsOpen O := isOpen_iff_mem_nhds.mpr fun p hp =>
    inter_mem (ho.mem_nhds hp.1)
      ((hLift.continuousOn.continuousAt (ho.mem_nhds hp.1)).tendsto (hU.mem_nhds hp.2))
  have ha₀ : 0 < a := by linarith
  have hInv : a⁻¹ ∈ Icc 0 (1/6 : ℝ) := by
    refine ⟨inv_nonneg.mpr ha₀.le, ?_⟩
    simpa only [one_div] using (inv_le_inv₀ ha₀ (show (0:ℝ) < 6 by norm_num)).mpr ha
  have hChart (p : QuotientPoint) (ht : 0 ≤ p.1) (hd : p.1+p.2 ≤ b) (hr : 0 ≤ p.2) :
      Q p ∈ P.U ×ˢ (P.S ∩ Ici 0) := by
    rcases hr.eq_or_lt with hZero | hPos
    · have hPoint : p = (p.1,0) := Prod.ext rfl hZero.symm
      obtain ⟨_, hAxisU, hAxisR⟩ := h.axis p.1 ⟨ht, by linarith only [hd, hZero]⟩
      rw [hPoint]
      refine ⟨hAxisU, ?_⟩
      rw [hAxisR]
      exact ⟨P.arc ⟨le_rfl, P.rim_pos.le⟩, mem_Ici.mpr le_rfl⟩
    · obtain ⟨_, hPatch, _⟩ := h.nullRates ht hd hPos
      exact ⟨hPatch.1, hPatch.2.1, mem_Ici.mpr (mem_Ioi.mp hPatch.2.2).le⟩
  have hCone (p : QuotientPoint) (ht : 0 ≤ p.1) (hd : p.1+p.2 ≤ b) (hr : 0 ≤ p.2) :
      p ∈ O := ⟨hΩ p ht hd hr, hCore ⟨hInv, hChart p ht hd hr⟩⟩
  let ρ := stationPolarRho Q
  let κ := stationPolarKappa Q
  let σ (p : QuotientPoint) := -(ρ p * κ p)
  let A (p : QuotientPoint) := ρ p • (a⁻¹ • A₀ (lift p))
  let Z (p : QuotientPoint) := σ p • Z₀ (lift p) + (a * u p) • (1 : Block2)
  have hMap : MapsTo lift O U := fun _ hp => hp.2
  have hDeriv := hQ.fderiv_of_isOpen ho (m := ∞) (by simp)
  have hρ : ContDiffOn ℝ ∞ ρ O :=
    (((hDeriv.clm_apply (contDiffOn_const (c := ((1,1) : QuotientPoint)))).fst.neg).div_const 2).mono
      inter_subset_left
  have hκ : ContDiffOn ℝ ∞ κ O :=
    (hDeriv.clm_apply (contDiffOn_const (c := ((1,-1) : QuotientPoint)))).snd.neg.mono
      inter_subset_left
  have hA : ContDiffOn ℝ ∞ A O :=
    hρ.smul ((contDiffOn_const (c := a⁻¹)).smul (hA₀.comp (hLift.mono inter_subset_left) hMap))
  have hZ : ContDiffOn ℝ ∞ Z O :=
    ((hρ.mul hκ).neg.smul (hZ₀.comp (hLift.mono inter_subset_left) hMap)).add
      ((contDiffOn_const.mul (hu.mono inter_subset_left)).smul contDiffOn_const)
  let rows : Block2 ≃L[ℝ] (Fin 2 → Fin 2 → ℝ) :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv.symm
  let entry (i j : Fin 2) : Block2 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j).comp
      ((ContinuousLinearMap.proj i).comp rows.toContinuousLinearMap)
  refine ⟨O, hOpen, hCone, A, Z, fun i j => (entry i j).contDiff.comp_contDiffOn hA,
    fun i j => (entry i j).contDiff.comp_contDiffOn hZ, ?_⟩
  intro p ht hd hr
  obtain ⟨_, hPatch, _, _, _, _, _, hAngular⟩ := h.nullRates ht hd hr
  obtain ⟨hConnection, hPotential⟩ := hCoeff a ha (Q p) hPatch
  constructor
  · change ρ p • seedMasterPolarConnection P a (Q p) = _
    rw [hConnection]
  · have hCoefficient :
        σ p * (a * P.fields.k (Q p) / (Q p).2^2) = -(a/p.2^2 + a*u p) := by
      calc
        _ = -(a * (ρ p * κ p * P.fields.k (Q p) / (Q p).2^2)) := by unfold σ; ring
        _ = -(a * ((1+p.2^2*u p)/p.2^2)) := by rw [hAngular]
        _ = _ := by field_simp [hr.ne']
    change σ p • seedMasterPolarPotential P a (Q p) = (a/p.2^2) • (1 : Block2) + Z p
    have hReg : σ p • Z₀ (lift p) =
        σ p • seedMasterPolarPotential P a (Q p) -
          (a/p.2^2 + a*u p) • (1 : Block2) := by
      change σ p • Z₀ (a⁻¹,Q p) = _
      simp only [← hPotential, smul_add, smul_smul, hCoefficient, neg_smul, sub_eq_add_neg]
    dsimp only [Z]
    rw [hReg, add_smul]
    abel

end QG.Scalar.Measurements.Stations
