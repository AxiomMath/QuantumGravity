import QG.ScalarModel.Entanglement
import QG.Canonical.CarrierLabels
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFirstKick
import QG.Scalar.Laboratory.Paths.PathLoadAdditive

/-! Full half-energy cost of the partial inverse path load at the laboratory scale. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Boson Recognition Spectral

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

private theorem legLoad_commuting (l : Layout) (r : ℝ) (i : Paths.Slot) :
    commutingShift (legLoad l r i) = 0 := by
  funext k a
  have hzero : transform (0 : Test) k = 0 := by
    rw [← Labels.transformSchwartz_apply, map_zero, zero_apply]
  rcases a with ij | u
  · simpa [legLoad, momentumPulse, commutingShift, fourierSlice, sc] using hzero
  · cases u
    simp [legLoad, momentumPulse, commutingShift, fourierSlice_zero, sc]

private theorem pathExport_label_energy (c : Constants) (f : Amp) {L : ℝ}
    (hL : 0 < L) (b : ℝ) :
    toEnergy c ((b * L) • dilate L f) = (b * Real.sqrt L) • dilate L (toEnergy c f) := by
  funext k i
  change Real.sqrt (c.hbar * ‖k‖) • ((b * L) • ((L ^ (3 / 2 : ℝ) : ℝ) * f (L • k) i)) =
    (b * Real.sqrt L) • ((L ^ (3 / 2 : ℝ) : ℝ) *
      (Real.sqrt (c.hbar * ‖L • k‖) • f (L • k) i))
  rw [norm_smul, Real.norm_of_nonneg hL.le,
    show c.hbar * (L * ‖k‖) = L * (c.hbar * ‖k‖) by ring, Real.sqrt_mul hL.le]
  simp only [Complex.real_smul, Complex.ofReal_mul]
  have hs : (↑(Real.sqrt L) : ℂ) * ↑(Real.sqrt L) = ↑L := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hL.le]
  rw [← hs]
  ring

private theorem pathExport_energyData_valid (c : Constants) (z : Label) :
    Amplitude (energyData c z) := by
  have hUnit : xWeight 0 (energyData c z) = energyData c z := by
    funext k
    simp [xWeight, weightedAmp]
  simpa only [X, hUnit] using Canonical.CarrierLabels.smoothLabels c z 0

private theorem pathExport_norm_scaled {f : Amp} (hf : Amplitude f) {L : ℝ} (hL : 0 < L)
    {t : ℝ} (ht : 0 ≤ t) :
    normAmp (t • dilate L f) = t * normAmp f := by
  have hd := dilate_valid hL hf
  change normAmp ((t : ℂ) • dilate L f) = _
  rw [← ampLp_norm (amplitude_smul _ hd), ampLp_smul _ hd, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg ht, ampLp_norm hd]
  unfold normAmp
  rw [dilate_pair hL]

/-- In the ordinary cut at laboratory scale, the actual partial inverse path
load preserves the full shifted half-energy graph and costs at most
a fixed constant times the input graph norm plus the square-root scale
times the input Hilbert norm. -/
theorem pathExport_inverse_half (w : Field x) (l : Layout) (r : ℝ)
    (S : Sectors x.H) (A : Shear c) (e : WhiteBasis)
    (hc : x.θ.boundary = A.boundary S e) (hs : x.F = S.fock c.hbar) :
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ i : Paths.Slot, ∀ b ∈ Set.Icc (0 : ℝ) 1,
      ∀ {v y : x.H.E}, Graph (x.F.energy.power (1 / 2)) (x.J.symm v) y →
      x.F.energy.graphBound (1 / 2)
        (x.J.symm ((pathOp (l := l) (r := r) w L b i).symm v))
        (C * (‖y‖ + Real.sqrt L * ‖v‖)) := by
  let K : ℝ := ∑ i : Paths.Slot, normAmp (energyData c (legLoad l r i))
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  refine ⟨1 + K, by positivity, ?_⟩
  intro L hL i b hb v y hy
  have hLp := zero_lt_one.trans_le hL
  let F := (S.fock c.hbar).energy
  have hF : F.nonnegative := positiveMarginal _ (charge_future (S.fock c.hbar) c.quantum.le)
  let z := legLoad l r i
  let g := (b * L) • dilate L (amplitude c.hbar z)
  let U := pathOp (l := l) (r := r) w L b i
  have hg : Amplitude g :=
    amplitude_smul ((b * L : ℝ) : ℂ) (dilate_valid hLp (amplitude_valid c.quantum z))
  have hge : toEnergy c g = (b * Real.sqrt L) • dilate L (energyData c z) :=
    pathExport_label_energy c _ hLp b
  have hgE : Amplitude (toEnergy c g) := by
    rw [hge]
    exact amplitude_smul ((b * Real.sqrt L : ℝ) : ℂ)
      (dilate_valid hLp (pathExport_energyData_valid c z))
  have hgNorm : normAmp (toEnergy c g) ≤ K * Real.sqrt L := by
    have hzK : normAmp (energyData c z) ≤ K :=
      Finset.single_le_sum (fun j _ => Real.sqrt_nonneg (pairAmp
        (energyData c (legLoad l r j)) (energyData c (legLoad l r j))).re) (Finset.mem_univ i)
    rw [hge, pathExport_norm_scaled (pathExport_energyData_valid c z) hLp
      (mul_nonneg hb.1 (Real.sqrt_nonneg _))]
    calc
      _ ≤ Real.sqrt L * normAmp (energyData c z) :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (Real.sqrt_nonneg _) hb.2)
          (Real.sqrt_nonneg _)
      _ ≤ _ := (mul_le_mul_of_nonneg_left hzK (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _)
  have hU (u : x.H.E) : U (x.J u) = x.J (S.displacement g u) := by
    have he := Fields.sharpReturn_firstKick_eq_ordinary A S e hc w z
      (legLoad_commuting l r i) hLp b u
    rwa [mul_comm L b] at he
  have hInv : x.J.symm (U.symm v) = (S.displacement g).symm (x.J.symm v) := by
    apply (S.displacement g).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    have he := hU (x.J.symm (U.symm v))
    rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply] at he
    simpa only [LinearIsometryEquiv.symm_apply_apply] using (congrArg x.J.symm he).symm
  have hyF : Graph (F.power (1 / 2)) (x.J.symm v) y := by simpa only [hs] using hy
  have hvF : x.J.symm v ∈ F.root.domain := halfPowerDomain hF ▸ hyF.choose
  obtain ⟨p, hp⟩ := graphExists.mp hvF
  have hpNorm : ‖p‖ ≤ ‖y‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [halfPowerNorm hF hp hyF]
    exact le_add_of_nonneg_left (sq_nonneg _))
  obtain ⟨q, hq', hqNorm⟩ := ordinary_displacement_inverse_halfEnergy S c.quantum hg hgE hp
  change ‖q‖ ≤ ‖p‖ + normAmp (toEnergy c g) * ‖x.J.symm v‖ at hqNorm
  have hq : Graph F.root (x.J.symm (U.symm v)) q := hInv.symm ▸ hq'
  have hv' : x.J.symm (U.symm v) ∈ (F.power (1 / 2)).domain :=
    (halfPowerDomain hF).symm ▸ hq.choose
  obtain ⟨u, hu⟩ := graphExists.mp hv'
  have huNorm : ‖u‖ ≤ ‖v‖ + ‖q‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [halfPowerNorm hF hq hu, x.J.symm.norm_map, U.symm.norm_map]
    nlinarith [mul_nonneg (norm_nonneg v) (norm_nonneg q)]
  have hSqrt : 1 ≤ Real.sqrt L := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hL
  rw [hs]
  refine ⟨u, hu, huNorm.trans ?_⟩
  calc
    ‖v‖ + ‖q‖ ≤ ‖v‖ + (‖y‖ + K * Real.sqrt L * ‖v‖) := by
      apply add_le_add_right
      apply hqNorm.trans
      simpa only [x.J.symm.norm_map] using
        (add_le_add hpNorm (mul_le_mul_of_nonneg_right hgNorm (norm_nonneg v)))
    _ ≤ Real.sqrt L * ‖v‖ + (‖y‖ + K * Real.sqrt L * ‖v‖) :=
      add_le_add_left (by simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right hSqrt (norm_nonneg v))) _
    _ ≤ (1 + K) * (‖y‖ + Real.sqrt L * ‖v‖) := by
      nlinarith [mul_nonneg hK (norm_nonneg y)]

end QG.Scalar.Laboratory
