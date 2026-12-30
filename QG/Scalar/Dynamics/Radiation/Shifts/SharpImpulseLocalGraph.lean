import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalFactor
import QG.Scalar.Fields.Probes.Moments.ResponseWeightedClockComparison

/-! Shifted energy graphs with no exterior energy in their weight. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private response_uniform_cuts_graph from QG.Scalar.Fields.Probes.Moments.ResponseWeightedClockComparison
open private impulse_adjoint_exterior_displacement from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocal

variable {H : Hilbert} {c : Constants}

private def impulseActiveWeight (hbar : ℝ) (V : Set Space3) : Space3 → ℝ :=
  V.indicator (fun k => hbar * ‖k‖)

private theorem impulseActiveWeight_measurable (hbar : ℝ) {V : Set Space3}
    (hV : MeasurableSet V) : Measurable (impulseActiveWeight hbar V) :=
  (measurable_const.mul continuous_norm.measurable).indicator hV

private def impulseActiveObservable (hbar : ℝ) {V : Set Space3} (hV : MeasurableSet V) :
    ShellObservable ℝ :=
  sharpAdditiveObservable (impulseActiveWeight hbar V) (impulseActiveWeight_measurable hbar hV)

/-- Physical free energy of the legs in the active region alone. -/
def impulseActiveEnergy (S : Sectors H) (hbar : ℝ) {V : Set Space3}
    (hV : MeasurableSet V) : Spectrum H :=
  (impulseActiveObservable hbar hV).spectral S

theorem impulseActiveEnergy_nonnegative (S : Sectors H) {hbar : ℝ} (hh : 0 ≤ hbar)
    {V : Set Space3} (hV : MeasurableSet V) : (impulseActiveEnergy S hbar hV).nonnegative := by
  ext v
  change (impulseActiveEnergy S hbar hV).P (Iio 0) v = 0
  apply S.ext
  intro n
  filter_upwards [(impulseActiveObservable hbar hV).spectral_event S (Iio 0) measurableSet_Iio n v,
    S.wave_smul n (0 : ℂ) v] with k hk hz
  rw [show (0 : H.E) = (0 : ℂ) • v by simp, hz, zero_smul]
  have hLabel : 0 ≤ (impulseActiveObservable hbar hV).value n k := by
    change 0 ≤ ∑ j, impulseActiveWeight hbar V (k j)
    apply Finset.sum_nonneg
    intro j _
    by_cases hj : k j ∈ V
    · rw [impulseActiveWeight, indicator_of_mem hj]
      exact mul_nonneg hh (norm_nonneg _)
    · simp [impulseActiveWeight, hj]
  exact hk.trans (ite_eq_right (not_lt.mpr hLabel))

private theorem impulse_active_graph_iff (S : Sectors H) (hbar : ℝ)
    {V : Set Space3} (hV : MeasurableSet V) {g : ℝ → ℂ} (hg : Measurable g)
    {v z : H.E} (hv : v ∈ sharpOffBand S Vᶜ) :
    Graph ((impulseActiveEnergy S hbar hV).mult g) v z ↔
      Graph ((S.fock hbar).energy.mult g) v z := by
  rw [impulseActiveEnergy, (impulseActiveObservable hbar hV).spectral_graph S hg, S.energy_graph hg]
  have hEq (n : ℕ) : ∀ᵐ k ∂volume,
      g ((impulseActiveObservable hbar hV).value n k) • S.wave n v k =
        g (freeTotal hbar k).1 • S.wave n v k := by
    filter_upwards [impulse_active_wave S hV hv n] with k hk
    funext σ
    by_cases hσ : S.wave n v k σ = 0
    · simp [hσ]
    · have hLabel : (impulseActiveObservable hbar hV).value n k = (freeTotal hbar k).1 := by
        rw [freeTotal_time]
        change (∑ j, impulseActiveWeight hbar V (k j)) = _
        simp [impulseActiveWeight, hk σ hσ]
      rw [hLabel]
  constructor
  · intro h n
    exact EventuallyEq.trans (h n) (hEq n)
  · intro h n
    exact EventuallyEq.trans (h n) (EventuallyEq.symm (hEq n))

private theorem impulse_active_bounded_preserves (S : Sectors H) (hbar : ℝ)
    {V : Set Space3} (hV : MeasurableSet V) {g : ℝ → ℂ} (hg : IsBoundedBorel g)
    {v : H.E} (hv : v ∈ sharpOffBand S Vᶜ) :
    (impulseActiveEnergy S hbar hV).bounded g v ∈ sharpOffBand S Vᶜ := by
  apply sharpOffBand_mem_of_wave S hV.compl
  intro n
  filter_upwards [(impulseActiveObservable hbar hV).spectral_bounded S hg n v,
    impulse_active_wave S hV hv n] with k hk hvk σ hσ j
  have hn : S.wave n v k σ ≠ 0 := fun he => hσ (by rw [impulseActiveEnergy, hk]; simp [he])
  exact notMem_compl_iff.mpr (hvk σ hn j)

private theorem impulse_active_bounded_commutes (S : Sectors H) (hbar : ℝ)
    {V : Set Space3} (hV : MeasurableSet V) {g : ℝ → ℂ} (hg : IsBoundedBorel g)
    {f : Amp} (hf : Amplitude f) (hfV : ∀ᵐ k ∂volume, k ∈ V → f k = 0) (v : H.E) :
    (impulseActiveEnergy S hbar hV).bounded g (S.displacement f v) =
      S.displacement f ((impulseActiveEnergy S hbar hV).bounded g v) := by
  apply impulse_bounded_of_law _ _ _ hg v
  exact sharpAdditiveObservable_displacement_law S (impulseActiveWeight_measurable hbar hV) hf
    (hfV.mono fun k hk hn => hk (by
      by_contra hv
      exact hn (indicator_of_notMem hv _)))

/-- A graph bound on the physical energy yields the same bound on the active
energy for a unitary commuting with all exterior Weyl displacements. -/
theorem impulse_active_graph_of_physical (S : Sectors H) (hbar : ℝ)
    {V : Set Space3} (hV : MeasurableSet V) (U : Unitary H H)
    (hU : ∀ f : Amp, Amplitude f → (∀ᵐ k ∂volume, k ∈ V → f k = 0) → ∀ v,
      U (S.displacement f v) = S.displacement f (U v))
    {g : ℝ → ℂ} (hg : Measurable g) (hg₁ : ∀ e, 1 ≤ ‖g e‖)
    {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ {v z}, Graph ((S.fock hbar).energy.mult g) v z →
      ∃ y, Graph ((S.fock hbar).energy.mult g) (U v) y ∧ ‖y‖ ≤ C*‖z‖)
    {v z : H.E} (hz : Graph ((impulseActiveEnergy S hbar hV).mult g) v z) :
    ∃ y, Graph ((impulseActiveEnergy S hbar hV).mult g) (U v) y ∧ ‖y‖ ≤ C*‖z‖ := by
  let E := impulseActiveEnergy S hbar hV
  let i : ℝ → ℂ := fun e => (g e)⁻¹
  have hi : IsBoundedBorel i := ⟨hg.inv, 1, fun e => by
    change ‖(g e)⁻¹‖ ≤ 1
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (hg₁ e)⟩
  have hinv (e : ℝ) : g e * i e = 1 := mul_inv_cancel₀ (by
    intro he
    exact (by norm_num : ¬ (1 : ℝ) ≤ 0) (by simpa [he] using hg₁ e))
  have hInv (x : H.E) : Graph (E.mult g) (E.bounded i x) x := by
    rw [graphProduct hi.1 hg (graphBounded E hi x), show g * i = 1 from funext hinv]
    exact graphOne E x
  have hv : E.bounded i z = v := by
    have h := (graphProduct hg hi.1 hz).mpr (show Graph (E.mult (i*g)) v v by
      rw [mul_comm, show g * i = 1 from funext hinv]
      exact graphOne E v)
    exact graphUnique (graphBounded E hi z) h
  apply response_uniform_cuts_graph E hg _ (mul_nonneg hC (norm_nonneg _))
  intro n
  let P := E.bounded (cut g n)
  let T := P.comp ((unitaryOp U).comp (E.bounded i))
  have hTN : ‖T‖ ≤ C := by
    refine impulse_local_norm S hV T ?_ ?_ hC ?_
    · intro f hf hfV x
      change P (U (E.bounded i (S.displacement f x))) = S.displacement f (P (U (E.bounded i x)))
      rw [impulse_active_bounded_commutes S hbar hV hi hf hfV, hU f hf hfV,
        impulse_active_bounded_commutes S hbar hV (cutBB hg n) hf hfV]
    · intro x hx
      exact impulse_active_bounded_preserves S hbar hV (cutBB hg n)
        (impulse_local_preserves_active S hV U hU (impulse_active_bounded_preserves S hbar hV hi hx))
    · intro x hx
      have hx₁ := impulse_active_bounded_preserves S hbar hV hi hx
      have hx₂ := impulse_local_preserves_active S hV U hU hx₁
      obtain ⟨y, hy, hyN⟩ := hBound ((impulse_active_graph_iff S hbar hV hg hx₁).mp (hInv x))
      have hy' := (impulse_active_graph_iff S hbar hV hg hx₂).mpr hy
      change ‖P (U (E.bounded i x))‖ ≤ C*‖x‖
      rw [(graphBandIff E hg).mp hy' n, ← boundedInd E (bandMeas hg n)]
      exact ((E.bounded (ind (band g n))).le_of_opNorm_le
        (boundedNorm E (indBB (bandMeas hg n)) zero_le_one
          (fun e => by by_cases he : e ∈ band g n <;> simp [ind, he])) y).trans (by simpa using hyN)
  have h := T.le_of_opNorm_le hTN z
  change ‖P (U (E.bounded i z))‖ ≤ C*‖z‖ at h
  rwa [hv] at h

end QG.Scalar.Dynamics.Radiation
