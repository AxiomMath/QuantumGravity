import QG.Scalar.Integration.Splitting.RegisteredSpeciesMotion
import QG.Scalar.Integration.LocalTests.RegisteredTensorDaughters
import QG.Scalar.Integration.LocalTests.RegisteredTensorIncident
import QG.Scalar.Integration.LocalTests.RegisteredTensorIntegral

/-! Scalar reflection and the antiunitary mate for the ordered tensor conversion. -/

noncomputable section

open MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Integration.RegisteredTensor

open ScalarModel Boson.Removal Boson.TensorTests Scattering
open RegisteredSpeciesMotion (ModeRead)
open Fields.ScalarConversion (lowBand)
open private spinMatrix from QG.Scalar.Scattering.Radial.RadialMotionSpectator
open private trialScreenProject from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalScreenNorm
open private screenCoordinate_mate from QG.Scalar.Integration.LocalTests.RegisteredTensorDaughters

set_option autoImplicit false

private theorem incident_congr_tensor (a : ℝ) (j : ℕ) (p : Space3) {v v' : Fibre}
    (hv : ∀ x y, v' (tt x y) = v (tt x y)) : incident a j p v' = incident a j p v := by
  funext d
  by_cases hp : p ∈ lowBand a j
  · rcases d with ⟨x, y⟩ | ⟨⟩
    · change incident a j p v' (tt x y) = incident a j p v (tt x y)
      have hd : tt x y ≠ sc := by simp [tt, sc]
      simp only [incident, ite_eq_left hp, ite_eq_right hd, trialScreenProject]
      refine Finset.sum_congr rfl fun b _ => ?_
      rcases b with ⟨i, l⟩ | ⟨⟩
      · exact congrArg (· * screenCoordinate (tt i l) p (tt x y)) (hv i l)
      · simp [screenCoordinate, tt]
    · simp [incident, hp, sc]
  · simp [incident, hp]

private theorem coordinate_mate (p : Space3) (b d : Component) :
    screenCoordinate b (-p) d = conj (screenCoordinate b p d) := by
  rcases b with ⟨x, y⟩ | b
  · exact screenCoordinate_mate x y p d
  · rcases d with ⟨x, y⟩ | d <;> simp [screenCoordinate]

private theorem incident_mate (a : ℝ) (j : ℕ) (p : Space3) (v : Fibre) :
    incident a j (-p) (fun d => conj (v d)) = fun d => conj (incident a j p v d) := by
  have hBand : -p ∈ lowBand a j ↔ p ∈ lowBand a j := by simp [lowBand]
  funext d
  by_cases hp : p ∈ lowBand a j
  · by_cases hd : d = sc
    · simp [incident, hBand, hp, hd]
    · simp only [incident, hBand, ite_eq_left hp, ite_eq_right hd, trialScreenProject,
        map_sum, map_mul, coordinate_mate]
  · simp [incident, hBand, hp]

private theorem spin_sum_sign {n : ℕ} (c : Constants) (k : Shell n) (s : Spins n)
    (f : Spins n → ℂ) :
    (∑ t, spinMatrix .sign c k s t * RadialMotion.sign.scalar (f t)) =
      QG.Scalar.Binding.RowSign.weight s * f s := by
  simp [spinMatrix, RadialMotion.scalar, ite_mul]

private theorem spin_sum_mate {n : ℕ} (c : Constants) (k : Shell n) (s : Spins n)
    (f : Spins n → ℂ) :
    (∑ t, spinMatrix .mate c k s t * RadialMotion.mate.scalar (f t)) = conj (f s) := by
  simp [spinMatrix, RadialMotion.scalar, ite_mul]

/-- Scalar reflection fixes the tensor conversion on the one-leg mode-read relation. -/
theorem readTwo_sign {a : ℝ} (ha : 0 < a) (j : ℕ) {c : Constants} {u u' : Lp ℂ 2 (dm 1)}
    (h : ModeRead .sign c u u') :
    let M := RadialMotion.sign
    ∀ᵐ k : Shell 2 ∂volume, ∀ s : Spins 2,
      readTwo a j u' (M.shell 2 k, s) =
        ∑ t, spinMatrix M c (c.hbar • k) s t * M.scalar (readTwo a j u (k, t)) := by
  dsimp only
  filter_upwards [total_quasiMeasurePreserving.ae h] with k hk
  intro s
  let p := k 0 + k 1
  have hv (x y : Axis) : readOne u' p (tt x y) = readOne u p (tt x y) := by
    have hd := hk (fun _ => tt x y)
    change readOne u' p (tt x y) = _ at hd
    rw [spin_sum_sign] at hd
    simpa [readOne, p, QG.Scalar.Binding.RowSign.weight, tt, sc] using hd
  rw [spin_sum_sign]
  change profile a j p (k 0) (incident a j p (readOne u' p)) s =
    QG.Scalar.Binding.RowSign.weight s * profile a j p (k 0) (incident a j p (readOne u p)) s
  rw [incident_congr_tensor a j p hv]
  by_cases hn : profile a j p (k 0) (incident a j p (readOne u p)) s = 0
  · rw [hn, mul_zero]
  · have ht := profile_support ha j (incident a j p (readOne u p)) k s hn
    have hw : QG.Scalar.Binding.RowSign.weight s = 1 := by
      unfold QG.Scalar.Binding.RowSign.weight
      exact Finset.prod_eq_one fun i _ => ite_eq_right (ht i).1
    rw [hw, one_mul]

/-- The mate reverses both daughter momenta and conjugates their conversion amplitude. -/
theorem readTwo_mate (a : ℝ) (j : ℕ) {c : Constants} {u u' : Lp ℂ 2 (dm 1)}
    (h : ModeRead .mate c u u') :
    let M := RadialMotion.mate
    ∀ᵐ k : Shell 2 ∂volume, ∀ s : Spins 2,
      readTwo a j u' (M.shell 2 k, s) =
        ∑ t, spinMatrix M c (c.hbar • k) s t * M.scalar (readTwo a j u (k, t)) := by
  dsimp only
  filter_upwards [total_quasiMeasurePreserving.ae h] with k hk
  intro s
  have hv : readOne u' (-(k 0 + k 1)) = fun d => conj (readOne u (k 0 + k 1) d) := by
    funext d
    have hd := hk (fun _ => d)
    rw [spin_sum_mate] at hd
    exact hd
  rw [spin_sum_mate]
  change readTwo a j u' (-k, s) = conj (readTwo a j u (k, s))
  simp only [readTwo, outgoing, Pi.neg_apply, ← neg_add, hv, incident_mate, profile_mate]


end QG.Scalar.Integration.RegisteredTensor
