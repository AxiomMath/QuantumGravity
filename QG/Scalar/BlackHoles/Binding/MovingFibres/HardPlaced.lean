import QG.Scalar.BlackHoles.Binding.MovingFibres.HardLargeJoint
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonRead

/-! Transfer of the high-branch exclusion to the actual inserted coefficients. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open MeasureTheory.Measure (QuasiMeasurePreserving)
open QG.Canonical QG.Canonical.PolygonView QG.Canonical.EmissionSpace
open QG.Scalar.Integration
open scoped Classical Topology

namespace QG.Scalar.Binding.HardLarge

variable {c : Constants} {x : Realized c} {b : Radius}
variable {s : IdleLaw.Setting} {μ : Measure Mat3} {shape : Shape41 → Order}
variable {A : Chart s μ shape} {p : Packed s} {price : Body.Calibration b}
variable {initial : ℕ} {e τ C : ℝ}
variable {F : Mat3 × Space3 → x.H.E} {f : ℝ → Shape41 → ℂ} {v : x.H.E}

private theorem rowBase_qmp (μ : Measure Mat3) (odd : Bool) :
    QuasiMeasurePreserving (fun a : Row => (a.frame, a.momentum)) (rows μ odd)
      (μ.prod (volume : Measure Space3)) := by
  let ν := (volume : Measure ℝ).prod ((volume : Measure Shape41).prod (scalarMeasure odd))
  let : SFinite (scalarMeasure odd) := by
    cases odd <;> unfold scalarMeasure <;> dsimp <;> infer_instance
  let h := (measurePreserving_prodAssoc μ (volume : Measure Space3) ν).symm MeasurableEquiv.prodAssoc
  exact (Measure.quasiMeasurePreserving_fst (μ := μ.prod (volume : Measure Space3)) (ν := ν)).comp
    h.quasiMeasurePreserving

/-- A nonzero inserted coefficient retains the actual residual support and
a nonzero radial-shape coefficient in the same chart row. -/
theorem placed_wave_support
    (hF : Residual x price s μ initial e τ C F) (hV : Placed x A f F v) (odd : Bool) :
    ∀ᵐ a ∂rows μ odd, a ∈ A.domain odd →
      ∀ n, ∀ᵐ k : Shell n ∂volume, ∀ σ t,
        x.F.wave (16 + scalarCount odd + n) v (insertMomenta c odd (A.momenta a) k)
          (insertSpins odd t σ) ≠ 0 →
        f a.energy a.shape ≠ 0 ∧ EmissionRest.Allowed c price s initial e τ C k σ := by
  filter_upwards [hV.2 odd, (rowBase_qmp μ odd).ae hF.2] with a hco hres
  intro ha n
  have hfac := (QG.Scalar.Microscopic.PhysicalPolygonRead.chart_factor_pos (c := c) A ha n).ne'
  filter_upwards [hco ha n, hres n] with k he hk σ t hn
  have hne : A.profile odd a t • (f a.energy a.shape * x.F.wave n (F (a.frame, a.momentum)) k σ) ≠ 0 := by
    rw [← he σ t]
    exact smul_ne_zero hfac hn
  have hf : f a.energy a.shape ≠ 0 := by
    intro h
    exact hne (by rw [h, zero_mul, smul_zero])
  have hw : x.F.wave n (F (a.frame, a.momentum)) k σ ≠ 0 := by
    intro h
    exact hne (by rw [h, mul_zero, smul_zero])
  exact ⟨hf, (hk σ hw).2.2⟩

/-- The sector statement is on the chart used by the placed coefficient.
The conclusion identifies the residual branch and bounds the full tuple. -/
def LowOnJoint (x : Realized c) (A : Chart s μ shape) (price : Body.Calibration b)
    (m ε δ : ℝ) (v : x.H.E) : Prop :=
  ∀ odd, ∀ᵐ a ∂rows μ odd, a ∈ A.domain odd →
    ∀ n, ∀ᵐ k : Shell n ∂volume, ∀ σ t,
      let w := insertMomenta c odd (A.momenta a) k
      x.F.wave (16 + scalarCount odd + n) v w (insertSpins odd t σ) ≠ 0 →
      w ∈ hardShellEvent c price m ε δ (16 + scalarCount odd + n) →
      EmissionRest.Low c s k ∧ Body.energy c w ≤ 11 * r s.1

/-- For the actual placed wave, a common hard window excludes every high
residual level. The low branch then has radius-sized total energy. -/
theorem eventually_placed_low (price : Body.Calibration b) {ε K : ℝ}
    (hε : 0 < ε) (hK : 0 ≤ K) :
    ∃ δ₀ > (0 : ℝ), δ₀ < 1 ∧ ∀ᶠ m : ℝ in atTop, ∀ δ ≤ δ₀,
      ∀ {s : IdleLaw.Setting} {μ : Measure Mat3} {shape : Shape41 → Order} {A : Chart s μ shape}
        {F : Mat3 × Space3 → x.H.E} {f : ℝ → Shape41 → ℂ} {v : x.H.E}
        {initial : ℕ} {e τ C : ℝ},
        9 ≤ r s.1 → s.2.1 ∈ Icc (0.45 * r s.1) (2.1 * r s.1) →
        C ≤ K * r s.1 ^ (1 / 10 : ℝ) → τ ≤ 1 / 2048 →
        Residual x price s μ initial e τ C F → Placed x A f F v →
        LowOnJoint x A price m ε δ v := by
  obtain ⟨δ₀, hδ₀, hδ₀', h⟩ := eventually_inserted_high_not_mem (c := c) price hε hK
    (by norm_num : (0 : ℝ) ≤ 5)
  refine ⟨δ₀, hδ₀, hδ₀', ?_⟩
  filter_upwards [h] with m hm
  intro δ hδ s μ shape A F f v initial e τ C hR hMass hC hτ hF hV odd
  filter_upwards [placed_wave_support hF hV odd] with a ha
  intro hDom n
  have hA := chart_energy_le hDom hR hMass
  filter_upwards [ha hDom n] with k hk σ t w hw he
  obtain ⟨_, hAllowed⟩ := hk σ t hw
  rcases hAllowed with hLow | ⟨j, _, hs, hHigh⟩
  · refine ⟨hLow, ?_⟩
    rw [insert_energy hDom]
    have hE := hLow.2.1.2
    linarith only [hE, hA]
  · have hOff := hm δ hδ hDom hA hs hC hτ hHigh (Equiv.refl _)
    exact (hOff (by simpa only [Equiv.coe_refl, Function.comp_id] using he)).elim

/-- Every generator of every copy has the same hard window and low-branch
energy bound in its original inserted coordinates. -/
theorem eventually_generators_low (price : Body.Calibration b) {ε K : ℝ}
    (hε : 0 < ε) (hK : 0 ≤ K) :
    ∃ δ₀ > (0 : ℝ), δ₀ < 1 ∧ ∀ᶠ m : ℝ in atTop, ∀ δ ≤ δ₀,
      ∀ {s : IdleLaw.Setting} {μ : Measure Mat3} {shape : Shape41 → Order} {A : Chart s μ shape}
        {p : Packed s} {d : Mesh s} {M : Shapes A p} {IZ : Iso x.H x.H} {initial : ℕ} {τ C : ℝ}
        (D : Copies price initial τ C d M IZ),
        9 ≤ r s.1 → s.2.1 ∈ Icc (0.45 * r s.1) (2.1 * r s.1) →
        C ≤ K * r s.1 ^ (1 / 10 : ℝ) → τ ≤ 1 / 2048 →
        ∀ (j : ℕ) ⦃v : x.H.E⦄, v ∈ D.generators j → LowOnJoint x A price m ε δ v := by
  obtain ⟨δ₀, hδ₀, hδ₀', h⟩ := eventually_placed_low (x := x) price hε hK
  refine ⟨δ₀, hδ₀, hδ₀', ?_⟩
  filter_upwards [h] with m hm
  intro δ hδ s μ shape A p d M IZ initial τ C D hR hMass hC hτ j v hv
  obtain ⟨F, hF, z, f, _, hV⟩ := hv
  exact hm δ hδ hR hMass hC hτ hF hV

end QG.Scalar.Binding.HardLarge
