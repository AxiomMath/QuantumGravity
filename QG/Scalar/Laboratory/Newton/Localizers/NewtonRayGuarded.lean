import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayVisible
import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayVacuum
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourProjection

/-! At each tested dyad the same two guards pass the input, the
generator output and the common subtraction. The count used to
evaluate each operator can be larger than the support of the input. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredSubtraction (middle)
open Scattering.RadialRegistration (base)
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- Both placements on the local orbit use a common quadratic
count and the square gap of the current colour. -/
theorem newton_ray_guarded_rows {c : Constants} {visible : ℕ} {stage : ℕ → ℕ}
    {K : Bool → ℕ → ℕ → Op completedHilbert}
    {C B : ℝ} {N q j₀ : ℕ} {ε : ℝ} {W : Canonical.RadialDelay.Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube q ε j₀ W}
    {D : Bool → NewtonLocalGroup c}
    (rotation : NewtonLocalRotation Z D)
    (spectators : ∀ i, NewtonRaySpectators c visible (K i))
    (hC : 0 ≤ C) (hidden : ∀ i, Hidden c visible (K i) C)
    (growth : Tendsto stage atTop atTop) (hB : 0 < B) :
    ∀ᶠ d : ℝ in atTop, ∀ i : Bool, ∀ j : ℕ, d/8 ≤ c.mass * r j ∧ c.mass * r j ≤ 8*d →
      ∀ {k : ℕ}, k % 2 = (if i then 1 else 0) →
        c.length * (6/(2:ℝ)^(k*k)) ≤ (Real.sqrt (8*d/c.mass))⁻¹ →
      ∀ {n m : ℕ}, n ≤ m → (n:ℝ) + 1 ≤ B*d^2 →
      ∀ {w : completedHilbert.E}, finiteCount (base c) n w →
        (base c).F.energy.P (newtonColourBand d 3) w = w → newtonLocalVacuum k w = w →
        let F := (D i).row m
        let T := newtonColourVisible c visible stage (K i) d m
        let P := outerSubtractionProjection completedSectors c visible (r j) ((stage j : ℝ)^(-(3/4) : ℝ))
        let M := middle c visible stage j
        P w = w ∧ M w = w ∧ P (F w) = F w ∧ M (F w) = F w ∧
          P (T w) = T w ∧ M (T w) = T w ∧
          NewtonHitSupport c j w ∧ NewtonHitSupport c j (F w) ∧ NewtonHitSupport c j (T w) := by
  have common := eventually_all.mpr fun i =>
    newton_ray_visible_rows c visible (K i) (spectators i) hC (hidden i) growth hB
  have transfers := eventually_all.mpr fun i => (D i).transfer
  filter_upwards [eventually_gt_atTop (0:ℝ),newton_ray_guard c visible growth hB,
    newton_hit_support c visible growth hB,common,transfers] with d hd guard hit visibleStep transfer
  simp only [neg_div] at guard visibleStep
  intro i j hj k hk hCap n m hnm hCount w hw hBand hVac F T P M
  let E : Spectrum completedHilbert := (base c).F.energy
  have soft {v : completedHilbert.E} (hv : newtonLocalVacuum k v = v) :
      ∀ l, ∀ᵐ u ∂volume, completedSectors.wave l v u ≠ 0 →
        ∀ a, frequency c (u a) ≤ (Real.sqrt (8*d/c.mass))⁻¹ := by
    intro l
    filter_upwards [(newton_ray_vacuum_iff _ _).mp hv l] with u hu hne a
    exact (mul_le_mul_of_nonneg_left (hu hne a) (show 0 ≤ c.length from Real.sqrt_nonneg _)).trans hCap
  have widen {v : completedHilbert.E} {a : ℝ} (ha : a ≤ 10)
      (hv : E.P (newtonColourBand d a) v = v) : E.P (newtonColourBand d 10) v = v :=
    (congrArg (E.P (newtonColourBand d 10)) hv.symm).trans
      ((outer_projection_of_subset E measurableSet_Icc measurableSet_Icc
        (newton_colour_mono hd ha) v).trans hv)
  have hn := (le_add_of_nonneg_right zero_le_one).trans hCount
  obtain ⟨hP,hM⟩ := guard j hj hn hw (widen (by norm_num : (3:ℝ) ≤ 10) hBand) (soft hVac)
  have hm := finiteCount_mono hnm hw
  have hEq : F w = (D i).row n w :=
    graphUnique ((D i).step m w hm).1 ((D i).step n w hw).1
  have hRise : finiteCount (base c) (n+1) (F w) := hEq.symm ▸ (D i).raises n w hw
  have hF : E.P (newtonColourBand d 4) (F w) = F w := transfer i hm hBand
  have hSoft := soft (newton_ray_vacuum_row rotation i hk hm hVac)
  have hNext : ((n+1:ℕ):ℝ) ≤ B*d^2 := by simpa only [Nat.cast_add,Nat.cast_one] using hCount
  obtain ⟨hPF,hMF⟩ := guard j hj hNext hRise (widen (by norm_num : (4:ℝ) ≤ 10) hF) hSoft
  obtain ⟨hPT,hMT,hT⟩ := visibleStep i j hj hnm hn hw hBand (soft hVac)
  exact ⟨hP,hM,hPF,hMF,hPT,hMT,
    hit j hj hn hw (widen (by norm_num : (3:ℝ) ≤ 10) hBand) (soft hVac),
    hit j hj hNext hRise (widen (by norm_num : (4:ℝ) ≤ 10) hF) hSoft,hT⟩

/-- Specialization to a literal band lift. -/
theorem newton_ray_guarded {c : Constants} {visible : ℕ} {stage : ℕ → ℕ}
    {K : Bool → ℕ → ∀ i : ℕ, Op (bandSpace c {p | frequency c p < (r i ^ 4)⁻¹})}
    {C B : ℝ} {N q j₀ : ℕ} {ε : ℝ} {W : Canonical.RadialDelay.Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube q ε j₀ W}
    {D : Bool → NewtonLocalGroup c}
    (rotation : NewtonLocalRotation Z D)
    (hC : 0 ≤ C) (hidden : ∀ i, Hidden c visible (hiddenLift c (K i)) C)
    (growth : Tendsto stage atTop atTop) (hB : 0 < B) :
    ∀ᶠ d : ℝ in atTop, ∀ i : Bool, ∀ j : ℕ, d/8 ≤ c.mass * r j ∧ c.mass * r j ≤ 8*d →
      ∀ {k : ℕ}, k % 2 = (if i then 1 else 0) →
        c.length * (6/(2:ℝ)^(k*k)) ≤ (Real.sqrt (8*d/c.mass))⁻¹ →
      ∀ {n m : ℕ}, n ≤ m → (n:ℝ) + 1 ≤ B*d^2 →
      ∀ {w : completedHilbert.E}, finiteCount (base c) n w →
        (base c).F.energy.P (newtonColourBand d 3) w = w → newtonLocalVacuum k w = w →
        let F := (D i).row m
        let T := newtonColourVisible c visible stage (hiddenLift c (K i)) d m
        let P := outerSubtractionProjection completedSectors c visible (r j) ((stage j : ℝ)^(-(3/4) : ℝ))
        let M := middle c visible stage j
        P w = w ∧ M w = w ∧ P (F w) = F w ∧ M (F w) = F w ∧
          P (T w) = T w ∧ M (T w) = T w := by
  filter_upwards [newton_ray_guarded_rows rotation
    (fun i => newton_ray_spectators_lift c visible (K i)) hC hidden growth hB] with d guard
  intro i j hj k hk hCap n m hnm hCount w hw hBand hVac
  obtain ⟨a,b,c,d,e,f,_⟩ := guard i j hj hk hCap hnm hCount hw hBand hVac
  exact ⟨a,b,c,d,e,f⟩

end QG.Scalar.Laboratory
