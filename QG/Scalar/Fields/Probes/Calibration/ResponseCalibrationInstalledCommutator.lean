import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationBandSlices
import QG.Scalar.Scattering.Radial.OccupationRadialPhase
import QG.Spectral.Transport

/-! Transport the bounded laboratory energy commutator to the exact
Cartesian slices of the installed calibration. -/

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Recognition Canonical.RadialDelay QG.Spectral
open QG.Scalar.Scattering QG.Scalar.Scattering.ParticleCalibration

variable {c : Constants} (x : Realized c)

private theorem calibrationEnergy_pulled {r : ℝ} (hr : 0 < r) {f : ℝ → ℂ}
    (hf : IsBoundedBorel f) (v : x.H.E) :
    (x.F.scaling r).symm (x.F.energy.bounded f v) =
      x.F.energy.bounded (fun t => f (t/r)) ((x.F.scaling r).symm v) := by
  let q (t : ℝ) := r * t
  let g (t : ℝ) := f (t/r)
  have hq : Measurable q := measurable_const.mul measurable_id
  have hg : IsBoundedBorel g := by
    obtain ⟨C, hC⟩ := hf.2
    exact ⟨hf.1.comp (measurable_id.div_const r), C, fun t => hC _⟩
  have hT : Transported (marginal x.F.energy hq).spectral x.F.energy (x.F.scaling r).symm := by
    intro B hB u
    change (x.F.scaling r).symm (x.F.energy.P (q ⁻¹' B) u) =
      x.F.energy.P B ((x.F.scaling r).symm u)
    rw [x.F.totalEnergy B hB, x.F.totalEnergy _ (hq hB),
      trialFockScaling_charge x hr _ (measurable_fst hB)]
    rfl
  have he : g ∘ q = f := by
    funext t
    change f (r*t/r) = f t
    rw [mul_comm, mul_div_cancel_right₀ _ hr.ne']
  simpa only [marginalBounded x.F.energy hq hg, he] using transportBounded hT hg v

private theorem calibrationGate_commute_energy (W : Windows) (start D : ℝ) (d : ℕ)
    {f : ℝ → ℂ} (hf : IsBoundedBorel f) :
    Commute (gate x W start D d) (x.F.energy.bounded f) := by
  ext v : 1
  apply wave_extensionality x.F
  intro n
  filter_upwards [gate_wave x W start D d n (x.F.energy.bounded f v),
    fock_energy_bounded_wave x.F hf n v, fock_energy_bounded_wave x.F hf n (gate x W start D d v),
    gate_wave x W start D d n v] with k hGE hE hEG hG
  change x.F.wave n (gate x W start D d (x.F.energy.bounded f v)) k =
    x.F.wave n (x.F.energy.bounded f (gate x W start D d v)) k
  rw [hGE, hEG, hE, hG, smul_comm]

private theorem calibrationGated_energy (W : Windows) (start D : ℝ) (d : ℕ)
    {f : ℝ → ℂ} (hf : IsBoundedBorel f) (v : x.H.E) :
    gated x W start D d (x.F.energy.bounded f v) =
      x.F.energy.bounded (fun t => f (t / (2 : ℝ)^d)) (gated x W start D d v) := by
  unfold gated
  have h := DFunLike.congr_fun (calibrationGate_commute_energy x W start D d hf).eq v
  change gate x W start D d (x.F.energy.bounded f v) =
    x.F.energy.bounded f (gate x W start D d v) at h
  rw [h]
  exact calibrationEnergy_pulled x (by positivity) hf _

/-- A bounded real energy function inserts on both sides of each original
spectator slice. This identity has the same gates and radius as the
installed row and gives the adjoint contribution with its complex conjugation. -/
theorem responseCalibration_entry_commutator_hasSum (W : Windows) (start D : ℝ) (d : ℕ)
    (P : BandKernel c (W.stage (2^d))) (hl : Late c W d)
    {f : ℝ → ℂ} (hf : IsBoundedBorel f) (hreal : ∀ t, conj (f t) = f t)
    (v w : x.H.E) :
    let E := x.F.energy.bounded f
    let e := x.F.energy.bounded (fun t => f (t / (2 : ℝ)^d))
    let v' := gated x W start D d v
    let w' := gated x W start D d w
    HasSum (fun z : ℕ × ℕ => ((((2 : ℝ)^d)^2 : ℝ) : ℂ) *
      ((⟪e w', P.slice x d z v'⟫_ℂ + conj ⟪v', P.slice x d z (e w')⟫_ℂ) -
        (⟪w', P.slice x d z (e v')⟫_ℂ + conj ⟪e v', P.slice x d z w'⟫_ℂ)))
      ⟪w, (E * P.entry x W start D d - P.entry x W start D d * E) v⟫_ℂ := by
  intro E e v' w'
  have hAdj : E.adjoint = E := by
    rw [boundedAdj _ hf, show star f = f from funext hreal]
  have h := (P.entry_hasSum x W start D d hl v (E w)).sub
    (P.entry_hasSum x W start D d hl (E v) w)
  dsimp only [E] at h
  simp_rw [calibrationGated_energy x W start D d hf] at h
  convert h using 1
  · funext z
    dsimp only [e, v', w']
    ring
  · change ⟪w, E (P.entry x W start D d v) - P.entry x W start D d (E v)⟫_ℂ =
      ⟪E w, P.entry x W start D d v⟫_ℂ - ⟪w, P.entry x W start D d (E v)⟫_ℂ
    rw [inner_sub_right, ← hAdj, ContinuousLinearMap.adjoint_inner_right, hAdj]

end QG.Scalar.Fields
