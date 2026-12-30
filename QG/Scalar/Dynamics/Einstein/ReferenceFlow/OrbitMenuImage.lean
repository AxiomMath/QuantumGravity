import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitMenuCeilingList
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitMenuGerm
import QG.Scalar.Dynamics.Radiation.Shares.BroadReach

/-! `sp:II:dy:selected`. Fix the laboratory extension before the incoming menu and dates.
At a given scale every reached signed exit uses the Hamiltonian of its own incident list.
-/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Canonical Canonical.RadialDelay QG.Scalar.Laboratory Geometry.Dirichlet Radiation
open Canonical.CellRegion (scale)
open QG.Scalar.Geometry (lower_X)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private abbrev E := ↥freeSpace

/-- The same image applies when the incident masses approach zero.
Only the lower bound on the physical free energy is used. -/
theorem orbit_menu_image {c : Constants} {a r D : ℝ} (ha : 0 < a)
    {x₀ : Realized c} {M : UpperMesh} (d : Design c M)
    {m : ℕ} {A : CellRegion.Data x₀ d.windows a m}
    {b : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (P : EinsteinStages A (fun j => b j) ℓ C₀)
    (hr : 0 < r) (hUnit : r ≤ 1) (hD : 0 ≤ D) (hSmall : D*r ≤ 1/2)
    (hScale : r ≤ (orbit_menu_germ c ha).choose)
    (row : ∀ {L : ℝ}, 0 < L → ℕ → E → ℝ)
    (reading : ∀ {L : ℝ} (hL : 0 < L) {i : ℕ} (hi : m ≤ i),
      OrbitRowReading d P hL hi (row hL i)) (I : ℕ)
    (jets : ∀ {N : ℝ} (hN : 0 < N) (B : Finset ℕ), B.card ≤ 2 →
      (∀ i ∈ B, I ≤ i ∧ 1 ≤ N / scale i) →
      OrbitTrackingJets r D (fun p => ∑ i ∈ B, row hN i p)) :
    ∃ G : ℕ → Set RealFrameAmbient → Set RealFrameAmbient,
      (∀ n H, TotallyBounded H → TotallyBounded (G n H)) ∧
    ∀ {L s : ℕ → ℝ} {x p : ℕ → Amp} {T K : ℝ} {B : ℕ → Finset ℕ}
      {y : ℕ → ℝ → Amp} {grad : ℕ → Amp → Amp},
      Tendsto L atTop atTop → ∀ (hl : ∀ n, 0 < L n),
      (∀ n, Amplitude (x n)) → (∀ n k, Amplitude (weightAmp (labelWeight k) (x n))) →
      (∀ᶠ n in atTop, (B n).card ≤ 2 ∧ ∀ i ∈ B n, max m I ≤ i ∧ 1 ≤ L n / scale i) →
      (∀ᶠ n in atTop, y n 0 = toEnergy c (x n) ∧ (∀ t, SmoothEnergy (y n t)) ∧
        solves 2 (grad n) (toEnergy c (x n)) (y n) T) →
      (∀ᶠ n in atTop, ∀ t, |t| ≤ T →
        xNorm 6 (y n t) ≤ r/128 ∧ 1/2 ≤ L n*normAmp (y n t)^2 ∧
        SmoothEnergy (grad n (y n t)) ∧ xNorm 3 (grad n (y n t)) ≤ K ∧
        (∀ u ∈ Ioc (0:ℝ) 1, normAmp ((Metric.ball (0:Space3) u).indicator (grad n (y n t))) ≤
          K * Real.sqrt u) ∧
        newtonPoint (grad n (y n t)) = newtonPoint (y n t) +
          newtonGradient (fun z => ∑ i ∈ B n, row (hl n) i z) (newtonPoint (y n t))) →
      (∀ᶠ n in atTop, |s n| ≤ T ∧ p n = toAmp c (y n (s n))) → BroadLabImage G L x p := by
  obtain ⟨G,hG,enter⟩ := orbit_menu_ceiling_list c hr hUnit hD hSmall
    (fun {_} hN B z => ∑ i ∈ B, row hN i z)
  refine ⟨G,hG,?_⟩
  intro L s x p T K B y grad hL hl hx hw hList hPath hEst hExit
  filter_upwards [hL.eventually_ge_atTop 1,hL.eventually_ge_atTop K,hL.eventually_ge_atTop T,
    hList,hPath,hEst,hExit] with n hOne hPrice hT hB hy hBound hp H hStart
  let N := (⌈L n⌉₊ : ℝ)
  have hN : L n ≤ N := Nat.le_ceil _
  have hN₁ := hOne.trans hN
  have hN₀ := zero_lt_one.trans_le hN₁
  have hHalf : N/2 ≤ L n := by
    have hCeil : N < L n + 1 := Nat.ceil_lt_add_one (hl n).le
    linarith only [hCeil,hOne]
  have hs (i : ℕ) (hi : i ∈ B n) : scale i ≤ N := by
    have hi₀ : 0 < scale i := by unfold scale; positivity
    exact ((one_le_div hi₀).mp (hB.2 i hi).2).trans hN
  have hRows (i : ℕ) (hi : i ∈ B n) : I ≤ i ∧ 1 ≤ N / scale i :=
    ⟨(le_max_right _ _).trans (hB.2 i hi).1,
      (one_le_div (by unfold scale; positivity : 0 < scale i)).mpr (hs i hi)⟩
  let F (z : E) := ∑ i ∈ B n, row hN₀ i z
  let f (z : E) := ∑ i ∈ B n, row (hl n) i z
  have hJets := jets hN₀ (B n) hB.1 hRows
  have hK := hPrice.trans hN
  let hArc : OrbitMenuArc c r N F H := by
    refine ⟨L n,x n,T,s n,y n,grad n,f,hOne,⟨hHalf,hN⟩,hp.1,hT.trans hN,hx n,hw n,hStart,
      hy.1,hy.2.1,hy.2.2,?_,?_⟩
    · intro t ht
      obtain ⟨hSize,hFloor,hG,hThree,hLow,hEq⟩ := hBound t ht
      refine ⟨hSize,?_,hG,hThree.trans hK,fun u hu =>
        (hLow u hu).trans (mul_le_mul_of_nonneg_right hK (Real.sqrt_nonneg _)),hEq⟩
      have hY : normAmp (y n t) ≤ 1 := ((amplitude_norm_of_order (hy.2.1 t 6)).2.trans
        hSize).trans (by linarith only [hUnit])
      have hY₀ : 0 ≤ normAmp (y n t) := Real.sqrt_nonneg _
      have hSq : normAmp (y n t)^2 ≤ normAmp (y n t) := by
        rw [pow_two]
        exact mul_le_of_le_one_right hY₀ hY
      have hUpper := mul_le_mul hN hSq (sq_nonneg _) hN₀.le
      apply (div_le_iff₀ (by positivity : 0 < 2*N)).mpr
      linarith only [hFloor,hUpper]
    · intro t ht
      refine (orbit_menu_germ c ha).choose_spec.2 d P (hl n) hN₀ hHalf hN
        (B := B n) (f := row (hl n)) (g := row hN₀) ?_ (hy.2.1 t 6)
        ((hBound t ht).1.trans (by gcongr))
      intro i hi
      have hi' := (le_max_left _ _).trans (hB.2 i hi).1
      exact ⟨hi',reading _ hi',reading _ hi'⟩
  rw [hp.2]
  exact enter _ hN₁ (B n) hs hJets H hArc

end QG.Scalar.Dynamics.Einstein
