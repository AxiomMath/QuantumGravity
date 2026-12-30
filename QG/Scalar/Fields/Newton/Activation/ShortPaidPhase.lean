import QG.Scalar.Laboratory.Paths.PathControlledGate
import QG.Scalar.Laboratory.Paths.PathResidual

/-! The signed phase comparison on the actual paid reset stock. -/

noncomputable section

open Filter
open scoped ENNReal Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Paths Boson Recognition Witness QG.Spectral
open private rms_on_comoving_density from QG.Scalar.Laboratory.Paths.PathOpeningGraph
open private phase_graph_bound phase_wait from QG.Scalar.Laboratory.Paths.PathResidual

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {f : Factors x}
    {w : Field x} {l : Layout} {r : ℝ}

/-- The fitted energy centres converge and are fixed before the reset.
The squared column error on the perturbed stock is uniform over the
bounded signed wait window. -/
theorem short_paid_phase (hf : Assigned x f)
    (S : Sectors x.H) (A : Shear c) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (hs : x.F = S.fock c.hbar)
    (value : QG.Scalar.Laboratory.PathControlledValue w S l r) :
    ∃ a : ℝ → Path → ℝ, (∀ i, Tendsto (fun L => a L i) atTop (𝓝 (energy x l r i))) ∧
      ∀ {R : Reset l r c} (P : QG.Scalar.Laboratory.PathPaidReset w R) (sizes : ℕ → ℝ)
        (h : ℕ → Path → Test) (b : ℕ → ℝ),
      ErrorClass sizes h b → ∀ T > (0 : ℝ), ∀ᶠ n in atTop,
        ∀ (p : 8 < sizes n) (i : Path) (σ : ℝ), |σ| ≤ T+1 →
          let U := QG.Scalar.Laboratory.pathResetLoadChart S w l r (sizes n) i
          let ρ := inFrame ((load w l r (sizes n) (h n) i).trans U.symm) (P.stock (sizes n) p)
          ∑' j, ENNReal.ofReal
            (‖QG.Scalar.Laboratory.pathResetComovingWait S w l r (sizes n) i σ (ρ.vec j) -
              forward c.hbar σ (a (sizes n) i) • ρ.vec j‖^2) ≤
            ENNReal.ofReal (((T+1) / c.hbar)^2 / sizes n) := by
  classical
  choose a ha control using value
  let U₀ (i : Path) (ℓ : ℝ) := QG.Scalar.Laboratory.pathResetLoadChart S w l r ℓ i
  choose m hGraph using fun i => QG.Scalar.Laboratory.pathOpening_annular_of_controlled S c.quantum x.D.energy
    (U₀ i) (fun L => L * a i L) (control i)
  have hGood (i : Path) : ∀ᶠ ℓ in atTop, ∀ v y : x.H.E,
      Graph ((S.jointEnergy c.hbar 1).power (m i)) v y →
        ∃ z, Graph x.D.energy.operator (U₀ i ℓ v) z ∧
          ‖z - (ℓ * a i ℓ) • U₀ i ℓ v‖ ≤ Real.sqrt (Real.sqrt ℓ) * ‖y‖ :=
    (hGraph i).mono fun ℓ h => QG.Scalar.Laboratory.pathOpening_extend S c.quantum x.D.energy (U₀ i ℓ)
      (ℓ * a i ℓ) (Real.sqrt_nonneg _) h
  refine ⟨fun L i => a i L, ha, ?_⟩
  intro R P sizes h b herr T hT
  let chart (n : ℕ) (i : Path) := QG.Scalar.Laboratory.pathResetLoadChart S w l r (sizes n) i
  let stock (n : ℕ) (p : 8 < sizes n) (i : Path) :=
    inFrame ((load w l r (sizes n) (h n) i).trans (chart n i).symm) (P.stock (sizes n) p)
  have hMoment (i : Path) : ∀ᶠ n in atTop, ∀ p : 8 < sizes n,
      ScalarModel.moment (S.jointEnergy c.hbar 1) (stock n p i) (2 * (m i : ℝ)) ≤
        ENNReal.ofReal ((sizes n)^(1/2:ℝ)) :=
    (P.residualMoments hf S A B hx hs herr (m i) (1/2) (by norm_num)).mono fun _ hn p => hn p i
  filter_upwards [Filter.eventually_all.mpr fun i => herr.1.eventually (hGood i),
    Filter.eventually_all.mpr hMoment] with n hn hPrice p i σ hσ
  let ℓ := sizes n
  let U := chart n i
  let ρ := stock n p i
  let t := σ / ℓ
  let d := ℓ * a i ℓ
  let K := ((T+1) / c.hbar) / ℓ
  have hℓ : 0 < ℓ := by linarith only [p]
  have phase : forward c.hbar σ (a i ℓ) = forward c.hbar t d := by
    rw [phase_wait,phase_wait]
    congr 1
    dsimp only [t,d]
    field_simp
  obtain ⟨z, hz, hResidual⟩ := rms_on_comoving_density S U ρ (hn i) (hPrice i p)
  have hTime : |(-t / c.hbar)| ≤ K := calc
    _ = (|σ| / c.hbar) / ℓ := by
      simp only [t, abs_div, abs_neg, abs_of_pos hℓ, abs_of_pos c.quantum]
      exact div_right_comm _ _ _
    _ ≤ K := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hσ c.quantum.le) hℓ.le
  have hColumn (j : ℕ) :
      ‖QG.Scalar.Laboratory.pathResetComovingWait S w l r ℓ i σ (ρ.vec j) - forward c.hbar t d • ρ.vec j‖ ≤
        K * ‖z j - d • U (ρ.vec j)‖ := by
    have hTransport :
        U (QG.Scalar.Laboratory.pathResetComovingWait S w l r ℓ i σ (ρ.vec j) - forward c.hbar t d • ρ.vec j) =
          x.wait t (U (ρ.vec j)) - forward c.hbar t d • U (ρ.vec j) := by
      rw [map_sub, map_smul]
      change U (U.symm (x.wait t (U (ρ.vec j)))) - _ = _
      rw [U.apply_symm_apply]
    rw [← U.norm_map, hTransport, phase_wait, Realized.wait, x.D.wait, forwardWave]
    exact (phase_graph_bound _ (hz j) (-t / c.hbar) d).trans
      (mul_le_mul_of_nonneg_right hTime (norm_nonneg _))
  change (∑' j, ENNReal.ofReal
      (‖QG.Scalar.Laboratory.pathResetComovingWait S w l r ℓ i σ (ρ.vec j) - forward c.hbar σ (a i ℓ) • ρ.vec j‖^2)) ≤
    ENNReal.ofReal (((T+1) / c.hbar)^2 / ℓ)
  rw [phase]
  calc
    _ ≤ ∑' j, ENNReal.ofReal ((K * ‖z j - d • U (ρ.vec j)‖)^2) :=
      ENNReal.tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (norm_nonneg _) (hColumn j) 2)
    _ = ENNReal.ofReal (K^2) * ∑' j, ENNReal.ofReal (‖z j - d • U (ρ.vec j)‖^2) := by
      simp_rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg K)]
      rw [ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal (K^2) * ENNReal.ofReal ((Real.sqrt ℓ)^2) :=
      mul_le_mul' le_rfl hResidual
    _ = _ := by
      rw [← ENNReal.ofReal_mul (sq_nonneg K), Real.sq_sqrt hℓ.le]
      congr 1
      calc
        K^2 * ℓ = K * (K * ℓ) := by ring
        _ = _ := by
          rw [show K * ℓ = (T+1) / c.hbar from div_mul_cancel₀ _ hℓ.ne']
          dsimp only [K]
          rw [div_mul_eq_mul_div, ← pow_two]

end QG.Scalar.Fields
