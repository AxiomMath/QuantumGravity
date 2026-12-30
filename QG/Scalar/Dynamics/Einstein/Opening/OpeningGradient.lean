import QG.Scalar.Dynamics.Einstein.Opening.BackgroundSlope
import QG.Scalar.Dynamics.Einstein.Opening.HighScalar
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSquare
import QG.Scalar.Dynamics.Einstein.Opening.OpeningRotation

/-! `sp:II:dy:small-high` and `sp:II:relative`. Integrate on the particle ray through the
actual endpoint. Only the quadratic gradient error is needed for the relative energy. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields QG.Geometry
open QG.Scalar.Geometry (x_smul xNorm_smul xNorm_add_le)
open QG.Scalar.Geometry.Dirichlet (x_sub amplitude_norm_of_X freeEnergy_eq_normAmp_sq)
open private compactDataBound from QG.Scalar.Dynamics.Einstein.Opening.OpeningFamily

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {L b : ℕ → ℝ} {u : ℕ → Label}
    {p : ℕ → Amp} {a : ℕ → ℝ → ℝ} {g : ℕ → ℝ → Amp}

/-- Fitted energy and high gradient on the segment from zero to p.
At a free centre the gradient equals the argument. -/
def OpeningGradient (b : ℕ → ℝ) (p : ℕ → Amp) (a : ℕ → ℝ → ℝ) (g : ℕ → ℝ → Amp) : Prop :=
  ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, a n 0 = 0 ∧ ∀ s ∈ Icc (0 : ℝ) 1,
    HasDerivAt (a n) (2 * (pairAmp (g n s) (p n)).re) s ∧
    X 2 (g n s) ∧ xNorm 2 (g n s - s • p n) ≤ C * (b n)^2

theorem OpeningGradient.size (h : OpeningGradient b p a g)
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0)) (hPos : ∀ n, 0 < b n)
    (hp : FittedCentre c L p) :
    (∀ᶠ n in atTop, X 2 (g n 1)) ∧ subpower atTop L (fun n => xNorm 2 (g n 1)) 0 := by
  obtain ⟨C,h₀,hC⟩ := h
  have hAt := hC.mono fun _ hn => (hn.2 1 ⟨zero_le_one,le_rfl⟩).2
  refine ⟨hAt.mono fun _ hn => hn.1,fun ε hε => ?_⟩
  have hε' := half_pos hε
  filter_upwards [hAt,hb.eventually_lt_const zero_lt_one,hp.size 2 (ε/2) hε',
    hL.eventually_ge_atTop 1,((tendsto_rpow_atTop hε').comp hL).eventually_ge_atTop (C+1)]
    with n ⟨hg,hn⟩ hb₁ hSize hLn hLarge
  have hDelta : xNorm 2 (g n 1 - p n) ≤ C := by
    rw [one_smul] at hn
    exact hn.trans (mul_le_of_le_one_right h₀ (pow_le_one₀ (hPos n).le hb₁.le))
  have hTri := xNorm_add_le (x_sub hg (hp.smooth n 2)) (hp.smooth n 2)
  rw [sub_add_cancel] at hTri
  rw [zero_add] at hSize
  have hP : xNorm 2 (p n) ≤ L n^(ε/2) :=
    (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans ((le_abs_self _).trans hSize)
  have hl₀ := zero_lt_one.trans_le hLn
  rw [abs_of_nonneg (show 0 ≤ xNorm 2 (g n 1) from Real.sqrt_nonneg _),zero_add]
  calc
    _ ≤ C + L n^(ε/2) := hTri.trans (add_le_add hDelta hP)
    _ ≤ (C+1) * L n^(ε/2) := by
      rw [add_mul, one_mul]
      exact add_le_add (le_mul_of_one_le_right h₀ (Real.one_le_rpow hLn hε'.le)) le_rfl
    _ ≤ L n^(ε/2) * L n^(ε/2) := mul_le_mul_of_nonneg_right hLarge (by positivity)
    _ = _ := by rw [← Real.rpow_add hl₀,add_halves]

private theorem gradient_pair {v : Amp} (hv : X 2 v) {s : ℝ} {w : Amp} (hw : X 2 w)
    {C : ℝ} (h : xNorm 2 (w - s • v) ≤ C) :
    Amplitude w ∧ normAmp (w - s • v) ≤ C :=
  ⟨(amplitude_norm_of_X hw).1,(amplitude_norm_of_X (x_sub hw (x_smul s hv))).2.trans h⟩

/-- The raw scalar is cubic-close to the ordinary energy of the
particle centre, even when the clock is active. -/
theorem OpeningGradient.scalar (h : OpeningGradient b p a g)
    (hPos : ∀ n, 0 < b n) (hp : ∀ n, SmoothEnergy (p n))
    (hNorm : ∀ᶠ n in atTop, normAmp (p n) ≤ 2*b n) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ n in atTop, |a n 1 - normAmp (p n)^2| ≤ K * (b n)^3 := by
  obtain ⟨C,hC,hs⟩ := h
  refine ⟨2*C*2,by positivity,?_⟩
  filter_upwards [hs,hNorm] with n ⟨h₀,hn⟩ hN
  exact opening_high_scalar (g := g n) (hPos n) hC (amplitude_norm_of_X (hp n 2)).1 hN h₀
    fun s hS => ⟨(hn s hS).1,gradient_pair (hp n 2) (hn s hS).2.1 (hn s hS).2.2⟩

/-- The physical function t ↦ F(t p / b) agrees with the fitted
energy at the endpoint. The derivative comparison is uniform
throughout the segment, including the origin. -/
theorem OpeningGradient.fit (h : OpeningGradient b p a g)
    (e : Canonical.Background x) {m : ℕ} (z : Fin m → Label)
    (hb : Tendsto b atTop (𝓝 0))
    (hu : ∀ n, u n ∈ Submodule.span ℝ (range z) ∧ freeEnergy (u n) = 1 ∧ 0 < b n)
    (hp : ∀ n, SmoothEnergy (p n))
    (hClose : ∀ δ > (0 : ℝ), ∀ᶠ n in atTop, xNorm 0 (p n - energyData c (b n • u n)) ≤ δ*b n) :
    ∀ δ > (0 : ℝ), ∀ᶠ n in atTop, a n 0 = 0 ∧ ∀ t ∈ Icc (0 : ℝ) (b n),
      ∃ d, HasDerivAt (fun r => a n (r / b n)) d t ∧
        |d - 2 * (pairAmp (e.grad (t • energyData c (u n))) (energyData c (u n))).re| ≤ δ*b n := by
  obtain ⟨C,hC,hHigh⟩ := h
  obtain ⟨hNorm,hSq⟩ := opening_norm_square (c := c)
    (fun n => (hu n).2.2) (fun n => (hu n).2.1) hp hClose
  obtain ⟨M,_,hM⟩ := compactDataBound (c := c) z _ (isCompact_freeEnergyUnitPlane c z)
    (fun _ h => h.1) 2
  have hB : 0 ≤ e.bound := zero_le_one.trans e.positive.2.2.2.1
  intro δ hδ
  let K := 4*C + 2*e.bound*M
  filter_upwards [hHigh,hNorm,hSq (δ/4) (by positivity),
    (hb.const_mul K).eventually_lt_const (show K*0 < δ/2 by simpa only [mul_zero] using half_pos hδ),
    (hb.mul_const M).eventually_lt_const (show 0*M < e.radius by simpa only [zero_mul] using e.positive.1)]
    with n ⟨h₀,hn⟩ hN hS hSmall hBall
  let v := energyData c (u n)
  have hv : X 2 v := Canonical.CarrierLabels.smoothLabels c (u n) 2
  have hvN : normAmp v = 1 := by
    apply (sq_eq_sq₀ (show 0 ≤ normAmp (energyData c (u n)) from Real.sqrt_nonneg _) zero_le_one).mp
    rw [one_pow, ← freeEnergy_eq_normAmp_sq c (u n)]
    exact (hu n).2.1
  have hvM : xNorm 2 v ≤ M := (hM _ ⟨(hu n).1,(hu n).2.1⟩).1
  have hPos := (hu n).2.2
  have hvBall : inBall e.radius (b n • v) := by
    refine ⟨x_smul _ hv,?_⟩
    rw [xNorm_smul _ hv,abs_of_pos hPos]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hvM hPos.le) hBall
  refine ⟨h₀,fun t ht => ?_⟩
  obtain ⟨d,hd,hErr⟩ := opening_particle_slope (a := a n) (g := g n) hPos hC
    (amplitude_norm_of_X (hp n 2)).1 hN hS
    (fun s hs => ⟨(hn s hs).1,gradient_pair (hp n 2) (hn s hs).2.1 (hn s hs).2.2⟩) ht
  have hE := opening_background_slope e hv hvN hPos hvBall ht
  rw [abs_sub_comm] at hE
  refine ⟨d,hd,(abs_sub_le _ (2*t) _).trans ((add_le_add hErr hE).trans ?_)⟩
  have hCoeff : 4*C + 2*e.bound*xNorm 2 v ≤ K :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hvM (by positivity))
  have hSmall' := (mul_le_mul_of_nonneg_right hCoeff hPos.le).trans hSmall.le
  linarith only [mul_le_mul_of_nonneg_right hSmall' hPos.le]

end QG.Scalar.Dynamics.Einstein
