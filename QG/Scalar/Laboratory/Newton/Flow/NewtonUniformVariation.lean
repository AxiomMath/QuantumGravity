import QG.Scalar.Laboratory.Newton.Flow.NewtonRowVariation
import QG.Scalar.Laboratory.Newton.Flow.NewtonRowSupport
import QG.Scalar.Laboratory.Newton.Flow.NewtonDyadGradientLimit
import QG.Scalar.Laboratory.Newton.Flow.NewtonDyadGradientSum

/-! One weak gradient approximation on all dyads, including the
collar boundaries, over a compact reference family. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Fields Scattering Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open Geometry.Dirichlet
open private strongFree strongFree_hasFDerivAt
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace

/-- The scaling data needed for consistency on the reference compact.
Only the uncut, rescaled energies and their physical gradients occur. -/
def NewtonScaledReference (c : Constants) (a t H : ℝ) (Q : Set E) : Prop :=
  let G := (trialEinsteinPhysicalGradient c).gradient
  ∀ z ∈ Q, ContinuousAt G z ∧
    ∀ s : ℝ, ∀ hs : 0 < s, s * strongFree z ∈ Icc (5/8*(c.mass*a)) (7/4*(c.mass*a)) →
      let D := newtonPhaseDilation hs
      ‖D z‖ < t ∧ trialEinsteinPhysicalRemainder c (D z) = s * (H - strongFree z) ∧
        G (D z) = D (G z)

private theorem row_error_off {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh}
    {a C₀ : ℝ} {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)
    {L : ℝ} (hL : 0 < L) (i : ℕ) (z : E) (H : ℝ)
    (ho : L/scale i * strongFree z ∉ Icc (5/8*(c.mass*a)) (7/4*(c.mass*a))) :
    weakNorm (newtonGradient (newtonPhysicalRow d P hL i) z -
      newtonDyadGradient c a (L/scale i) (strongFree z) (H - strongFree z) z
        ((trialEinsteinPhysicalGradient c).gradient z)) = 0 := by
  have hz : HasFDerivAt (newtonPhysicalRow d P hL i) (trialWeakPhasePair 0) z := by
    rw [map_zero]
    exact (hasFDerivAt_const (0:ℝ) z).congr_of_eventuallyEq (newton_row_off d P hL i ho)
  rw [newton_gradient_eq hz,newton_dyad_gradient_off c A.a_pos ho]
  simp only [weakNorm,sub_zero,map_zero,norm_zero]

/-- The gradient error is small uniformly in all sufficiently late
indices and all scales in the chosen compact ratio interval. -/
theorem newton_uniform_variation (c : Constants) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧
      ∀ {x : Realized c} {U : RadialDelay.UpperMesh} {a C₀ : ℝ}
        {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c U)
        {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)
        {t : ℝ}, 0 < t → t ≤ r → K*t^7 ≤ P.b₀*a^3 →
      Tendsto b atTop atTop → Tendsto ℓ atTop atTop →
      ∀ {H : ℝ} {Q : Set E}, IsCompact Q → NewtonScaledReference c a t H Q →
      ∀ (S : ℝ) {ε : ℝ}, 0 < ε →
      ∀ᶠ i : ℕ in atTop, ∀ {L : ℝ} (hL : 0 < L), L/scale i ∈ Icc 1 S →
      ∀ z ∈ Q, weakNorm (newtonGradient (newtonPhysicalRow d P hL i) z -
        newtonDyadGradient c a (L/scale i) (strongFree z) (H - strongFree z) z
          ((trialEinsteinPhysicalGradient c).gradient z)) ≤ ε := by
  obtain ⟨r,K,hr,hK,limit⟩ := newton_row_variation c
  refine ⟨r,K,hr,hK,?_⟩
  intro x U a C₀ m b ℓ d A P t ht htr hS hb hℓ H Q hc ref S ε hε
  let G := (trialEinsteinPhysicalGradient c).gradient
  let g (s : ℝ) (z : E) := newtonDyadGradient c a s (strongFree z) (H - strongFree z) z (G z)
  have late : ∀ᶠ i in atTop, m ≤ i ∧ 1 ≤ ℓ (d.windows.stage (scale i)) :=
    (eventually_ge_atTop m).and ((hℓ.comp (d.windows.unbounded.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)))).eventually_ge_atTop 1)
  by_contra! bad
  have failures (n : ℕ) : ∃ i ≥ n, (m ≤ i ∧ 1 ≤ ℓ (d.windows.stage (scale i))) ∧
      ∃ L : ℝ, ∃ hL : 0 < L, L/scale i ∈ Icc 1 S ∧ ∃ z ∈ Q,
        ε < weakNorm (newtonGradient (newtonPhysicalRow d P hL i) z - g (L/scale i) z) :=
    frequently_atTop.mp (bad.and_eventually late |>.mono fun _ h => h.symm) n
  choose i hin hLate L hL hScale z hz hError using failures
  let s n := L n / scale (i n)
  have hit : Tendsto i atTop atTop := tendsto_atTop_mono hin tendsto_id
  have collar (n : ℕ) : s n * strongFree (z n) ∈ Icc (5/8*(c.mass*a)) (7/4*(c.mass*a)) := by
    by_contra ho
    exact hε.not_ge ((hError n).le.trans_eq (row_error_off d P (hL n) (i n) (z n) H ho))
  obtain ⟨⟨s₀,y⟩,⟨h₀,hy⟩,φ,hφ,hlim⟩ :=
    (isCompact_Icc.prod hc).tendsto_subseq (x := fun n => (s n,z n)) (fun n => ⟨hScale n,hz n⟩)
  have hs : 0 < s₀ := zero_lt_one.trans_le h₀.1
  have hs' : Tendsto (s ∘ φ) atTop (𝓝 s₀) := hlim.fst_nhds
  have hy' : Tendsto (z ∘ φ) atTop (𝓝 y) := hlim.snd_nhds
  have he := (strongFree_hasFDerivAt y).continuousAt.tendsto.comp hy'
  have hc₀ := isClosed_Icc.mem_of_tendsto (hs'.mul he) (Eventually.of_forall fun n => collar (φ n))
  obtain ⟨hcont,scaleAt⟩ := ref y hy
  obtain ⟨hsize,hR,hG⟩ := scaleAt s₀ hs hc₀
  have hPhys := limit d P ht htr hS hb hℓ (i := i ∘ φ) (L := L ∘ φ)
    (fun n => (hLate (φ n)).1) (hit.comp hφ.tendsto_atTop) (fun n => (hLate (φ n)).2)
    (fun n => hL (φ n)) hs hs' hy' hsize (H - strongFree y) hR hG
  have hModel := newton_dyad_gradient_limit c a hs' he ((tendsto_const_nhds (x := H)).sub he)
    hy' (hcont.tendsto.comp hy')
  have hDiff := (hPhys.sub ((weakHilbert.continuous.tendsto _).comp hModel)).norm
  rw [sub_self,norm_zero] at hDiff
  obtain ⟨n,hn⟩ := (hDiff.eventually_lt_const hε).exists
  apply (hError (φ n)).not_ge
  unfold weakNorm
  rw [map_sub]
  exact hn.le

end QG.Scalar.Laboratory
