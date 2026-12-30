import QG.Scalar.Measurements.Stations.Pulses.StationMomentFirst
import QG.Scalar.Measurements.Stations.Pulses.StationPulseDates
import QG.Scalar.Measurements.Stations.Pulses.StationWaitedAxes

/-! The moving cut on a bare input space after a physical sharp prefix. -/

noncomputable section
open MeasureTheory Set
open scoped Classical InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Canonical.StationFlags
open QG.Boson QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 2600000

/-- The constants precede the chart, the number of modes, the idle,
and the bare inputs. Only the error in the level drop is charged.
For a matched writer both bare flag spaces are admissible tests. -/
theorem stationPulseBare {n : ℕ} (hn : 14 ≤ n) {M : ℝ} (hM : 1 ≤ M) :
    ∃ L ≥ M, ∃ K ≥ (1:ℝ), ∀ {c : Constants} {x : Realized c} {w : Field x}
      {ι Key : Type} [Fintype ι] {lab : Apparatus x} {T : OscFrame w ι}
      {R : Columns lab.equipment (StationNumberLabel ι Key)}
      {I : Finset ι} {key : Key} {F : Unitary lab.H lab.H} {O : Op lab.H} {cap : ℕ}
      {g : ℝ → AxisIndex ↥I → Amp} {l : ℝ} {H D H' Y : Hilbert}
      (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis),
      x.θ.boundary = sh.boundary sectors basis →
    StationPulseRow (lab := lab) T R I key F O cap → StationPulseWait lab R l →
    ∀ (J : Split lab.H H Y) (Q : Split x.H H' Y) (B : Split lab.equipment D Y),
      (∀ A, Q.left.pull A = J.left.pull (lab.split.left.pull A)) →
      (∀ A, B.left.pull A = J.left.pull (lab.split.right.pull A)) →
    ∀ (a t : ℝ) (U : Return lab T I g) (U' : ∀ s, Return lab T I (fun _ => g s))
      (dates : Finset ℝ), 0 ∈ dates →
    ∀ {d σ ω ε : ℝ}, 1 ≤ d → 0 < σ → 0 ≤ ω → 0 ≤ ε → ε ≤ 1 → 1 ≤ d*ε^2 →
      σ*ω*d ≤ M → L*(ω*σ) ≤ 1 → 8*L^3*(L*(ω*σ)) ≤ 1/2 →
      (I.card:ℝ) ≤ M*d → L*d ≤ (cap:ℝ) →
    ∀ (C : Central (w := w) lab g)
      (E : Matrix (AxisIndex (Fin C.modes)) (AxisIndex ↥I) ℝ),
      let A := C.position
      let D₁ := C.velocity
      (∀ i, C.ambient (i,true) = Complex.I • C.ambient (i,false)) →
      (∀ s, Shift (fun i => g s (i,false)) (fun i => g s (i,true))) →
      symplecticAdjoint A * D₁ + symplecticAdjoint D₁ * A = 0 →
      symplecticAdjoint A * E + symplecticAdjoint E * A + symplecticAdjoint D₁ * D₁ = 0 →
      ‖A‖ ≤ M → ‖D₁‖ ≤ M*ω → ‖E‖ ≤ M*ω^2 →
      (∀ s ∈ dates, let ρ := ω * |s|
        |s| ≤ σ ∧ ∃ X : Matrix (AxisIndex (Fin C.modes)) (AxisIndex ↥I) ℝ,
          (∀ j, g s j =ᵐ[volume] ∑ i, X i j • C.ambient i) ∧ ‖X‖ ≤ M ∧
          ‖X-A‖ ≤ M*ρ ∧ ‖X-A-s • D₁‖ ≤ M*ρ^2 ∧ ‖X-A-(s • D₁+s^2 • E)‖ ≤ M*ρ^3) →
    ∀ {α τ : Type} [Fintype α] [Fintype τ] {Z K' : Hilbert}
      (T₀ : (α → ℕ) → Iso K' Z) (q : α → Option Bit) (b : τ → α → Option Bit),
      (∀ m p, m ≠ p → ∀ v z, ⟪T₀ m v,T₀ p z⟫_ℂ = 0) →
      Function.Injective b → (∀ j i, (q i).isSome = (b j i).isSome) →
    ∀ (V : Unitary Z Y) (P : Matrix (AxisIndex α) (AxisIndex (Fin C.modes)) ℝ)
      (N : Matrix (AxisIndex α) (AxisIndex ↥I) ℝ) (e₀ e₁ : ℝ) (inputs tests : Set Y.E),
      let E₀ := stationMomentCore (fun m => T₀ m)
      let W := stationMomentWeight n q
      let F₀ := stationWaitedExchange J U F l a t
      let O' := fun s => stationWaitedCut J (U' s) O l a (t+s)
      let V' := V.trans F₀
      let P' := P + (N-P*A)*symplecticAdjoint A
      let gap := (P*C.coefficient*Pᵀ*W).trace - (P'*C.coefficient*(P')ᵀ*W).trace
      ‖P‖ ≤ M → ‖N‖ ≤ M →
      (∀ r : AxisIndex α → Module.End ℂ Z.E, StationMomentLadder (fun m => T₀ m) r →
        StationFieldAxes (x := x) Q C.ambient E₀ r V P ∧ StationPortAxes R B I E₀ r V N) →
      (∀ v ∈ E₀,
        (∀ s, J.left.pull (unitaryOp (stationCopyBattery lab l 0 s)) (V v) = cis (-s*e₀) • V v) ∧
        (∀ s, J.left.pull (unitaryOp (stationCopyBattery lab l 0 s)) (V' v) = cis (-s*e₁) • V' v) ∧
        ∀ u ∈ E₀, ⟪V' v,V u⟫_ℂ = 0) →
      |gap - (e₀-e₁)| ≤ M*d*ω*ε →
      (∀ u ∈ inputs, ‖u‖ ≤ 1 ∧ ∃ v, u = V (stationMomentBare (fun m => T₀ m) n b v)) →
      (∀ u ∈ tests, gap = e₀-e₁ ∧ u ∈ inputs ∪ F₀ '' inputs) →
      ∃ m : ℝ, σ^2 * |m| ≤ K*ε^2 ∧ ∀ v ∈ inputs, ∃ x y z : Y.E,
        σ*‖x‖ ≤ K*ε ∧ σ^2*‖y‖ ≤ K*ε^2 ∧ σ^2*‖z‖ ≤ K*ε^2 ∧
        σ^2*‖y - (m:ℂ) • v‖ ≤ K*ε^3 ∧ (∀ u ∈ tests, ⟪u,x⟫_ℂ = 0) ∧
        ∀ s ∈ dates, StationPulseVariation F₀ (O' s) v x y z σ s (K*ε^3) := by
  obtain ⟨C₀,hC₀,hControl⟩ := stationMomentControl hn
  let M₀ := max (max C₀ (2*(n:ℝ)+1)) (M+(M+M*M)*M)
  have hM₀ := zero_le_one.trans hM
  have hCM : C₀ ≤ M₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hWM : 2*(n:ℝ)+1 ≤ M₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hPM : M+(M+M*M)*M ≤ M₀ := le_max_right _ _
  have hMM : M ≤ M₀ := (le_add_of_nonneg_right (by positivity)).trans hPM
  have hNM : M*M ≤ M₀ := by
    calc
      _ ≤ (M+M*M)*M := by gcongr; exact le_add_of_nonneg_right (by positivity)
      _ ≤ M+(M+M*M)*M := le_add_of_nonneg_left hM₀
      _ ≤ _ := hPM
  obtain ⟨L,hL,K,hK,hDates⟩ := stationPulseDates (hM.trans hMM)
  refine ⟨L,hMM.trans hL,K,hK,?_⟩
  intro c x w ι Key _ lab T R I key F O cap g l H D H' Y sh sectors basis hx row wait
    J Q B hQ hB a t U U' dates hzero d σ ω ε hd hσ hω hε hsmall hsize hscale hρ hClose hI hcap
    C E A D₁ hComplex hg h₁ h₂ hA hD hE hTaylor α τ _ _ Z K' T₀ q b ho hb hq
    V P N e₀ e₁ inputs tests E₀ W F₀ O' V' P' gap hP hN hAxes hLevels hgap hInputs hTests
  obtain ⟨r,hr,hcore,hBare⟩ := hControl T₀ ho
  have hW : ‖W‖ ≤ M₀ :=
    (stationMomentTrace hn q r 0 Matrix.transpose_zero).2.1.trans hWM
  have hs : x.F = sectors.fock c.hbar := by unfold Realized.F; rw [hx]; rfl
  obtain ⟨hField,hPort⟩ := hAxes r hr
  obtain ⟨hField',hCount,hCount'⟩ := hField.waited sectors hs C.symplectic row wait J
    hQ hB U (hg 0) A C.central hPort a t
  have hPA : ‖P*A‖ ≤ M*M := (Matrix.l2_opNorm_mul _ _).trans (by gcongr)
  have hP' : ‖P'‖ ≤ M₀ := by
    calc
      _ ≤ ‖P‖ + ‖(N-P*A)*symplecticAdjoint A‖ := norm_add_le _ _
      _ ≤ ‖P‖ + ‖N-P*A‖*‖symplecticAdjoint A‖ :=
        add_le_add le_rfl (Matrix.l2_opNorm_mul _ _)
      _ ≤ M+(M+M*M)*M := add_le_add hP (mul_le_mul
        ((norm_sub_le _ _).trans (add_le_add hN hPA)) ((stationPulseSharpNorm A).trans_le hA)
        (norm_nonneg _) (by positivity))
      _ ≤ _ := hPM
  let V₂ (i : Bool) := if i then V' else V
  let P₂ (i : Bool) := if i then P' else P
  let N₂ (i : Bool) := if i then P*A else N
  let e (i : Bool) := if i then e₁ else e₀
  let H₀ (i : Bool) := P₂ i * C.coefficient * (P₂ i)ᵀ
  let δ := (H₀ false * W).trace - e₀
  let μ (i : Bool) := e i + δ
  have hdiff : (H₀ false*W).trace - μ false - ((H₀ true*W).trace - μ true) =
      gap - (e₀-e₁) := by
    change _ = (H₀ false*W).trace - (H₀ true*W).trace - (e₀-e₁)
    change (H₀ false*W).trace - (e₀+δ) - ((H₀ true*W).trace - (e₁+δ)) = _
    ring
  have hzeroMean : (H₀ false*W).trace - μ false = 0 := by
    change (H₀ false*W).trace - (e₀+((H₀ false*W).trace-e₀)) = 0
    ring
  have hd₀ := zero_le_one.trans hd
  have hMean (i : Bool) : |(H₀ i * W).trace - μ i| ≤ M₀*d*ω*ε := by
    have h : |gap - (e₀-e₁)| ≤ M₀*d*ω*ε := hgap.trans (by gcongr)
    rw [← hdiff, hzeroMean, zero_sub, abs_neg] at h
    cases i
    · rw [hzeroMean, abs_zero]
      exact (abs_nonneg _).trans h
    · exact h
  have hFlip (i : Bool) (v : Z.E) : F₀ (V₂ i v) = V₂ (!i) v := by
    cases i
    · rfl
    · exact (row.cut U J wait a t).1 _
  have hM₁ := hM₀.trans hMM
  have hL₀ := hM₁.trans hL
  have hTaylor' (s : ℝ) (h : s ∈ dates) :
      let ρ := ω * |s|
      |s| ≤ σ ∧ ∃ X : Matrix (AxisIndex (Fin C.modes)) (AxisIndex ↥I) ℝ,
        (∀ j, g s j =ᵐ[volume] ∑ i, X i j • C.ambient i) ∧ ‖X‖ ≤ M₀ ∧
        ‖X-A‖ ≤ M₀*ρ ∧ ‖X-A-s • D₁‖ ≤ M₀*ρ^2 ∧ ‖X-A-(s • D₁+s^2 • E)‖ ≤ M₀*ρ^3 := by
    obtain ⟨hs,X,hX,hn,h₁,h₂,h₃⟩ := hTaylor s h
    exact ⟨hs,X,hX,hn.trans hMM,h₁.trans (by gcongr),h₂.trans (by gcongr),h₃.trans (by gcongr)⟩
  obtain ⟨hSym,m,hm,hAt⟩ := hDates sh sectors basis hx row wait J Q B hQ hB a t U U'
    dates hzero hd hσ hω hε hsmall hsize (hscale.trans hMM)
    (le_trans (by gcongr) hρ) (le_trans (by gcongr) hClose) (hI.trans (by gcongr)) hcap
    C E hComplex hg h₁ h₂ (hA.trans hMM) (hD.trans (by gcongr)) (hE.trans (by gcongr))
    hTaylor' (fun j => T₀ j) r hr (fun i v h => (hcore i v h).1) W V₂ P₂ N₂ e δ hW
    (by intro i; cases i; exact hP.trans hMM; exact hP')
    (by intro i; cases i; exact hN.trans hMM; exact hPA.trans hNM) hFlip
    (by intro i; cases i; exact hField; exact hField')
    (by intro i; cases i; exact hCount; exact hCount')
    (by intro i v hv; cases i; exact (hLevels v hv).1; exact (hLevels v hv).2.1) hMean
  have hH (i : Bool) : (H₀ i)ᵀ = H₀ i := by
    simp only [H₀, Matrix.transpose_mul, Matrix.transpose_transpose, hSym, Matrix.mul_assoc]
  refine ⟨m,hm,?_⟩
  intro v hv
  obtain ⟨hu,z,rfl⟩ := hInputs v hv
  let w₀ := stationMomentBare (fun j => T₀ j) n b z
  have hw₀ : ‖w₀‖ ≤ 1 := (V.norm_map w₀).symm.trans_le hu
  have hctrl : StationMomentControl E₀ r W 3 w₀ M₀ :=
    (hBare q b hb hq z).mono ((mul_le_of_le_one_right (zero_le_one.trans hC₀) hw₀).trans hCM)
  obtain ⟨y,p,hx₁,hy,hp,hcenter,hvar⟩ := hAt w₀ hctrl
  let X := (2:ℂ)⁻¹ • (stationMomentShift r (H₀ false) (μ false) -
    stationMomentShift r (H₀ true) (μ true))
  refine ⟨V (X w₀),y,p,hx₁,hy,hp,hcenter,?_,hvar⟩
  intro u hu'
  obtain ⟨heq,htest⟩ := hTests u hu'
  have hμ := sub_eq_zero.mp (hdiff.trans (sub_eq_zero.mpr heq))
  have horth (u : Y.E) (hu : u ∈ inputs) :
      ⟪u,V (X w₀)⟫_ℂ = 0 ∧ ⟪F₀ u,V (X w₀)⟫_ℂ = 0 := by
    obtain ⟨v,rfl⟩ := (hInputs u hu).2
    exact stationMomentFirst hn T₀ ho r hr q b hq H₀ hH μ V F₀ v z hμ
      (fun v hv => (hLevels v hv).2.2) hctrl
  rcases htest with hu | ⟨u,hu,rfl⟩
  · exact (horth u hu).1
  · exact (horth u hu).2

end QG.Scalar.Measurements.Stations
