import QG.Scalar.Dynamics.Radiation.Counting.LargeFittedMoments
import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalInsertion
import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalRMS

/-! One-order fitted time and spatial insertions on individual columns. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral Fields QG.Scalar.Laboratory
open private amp_of_labelWeight_one from QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalRMS
open private xWeight_zero from QG.Scalar.Geometry.Dirichlet.FluxLaw

variable {c : Constants} {x : Realized c}

/-- The upper raw particle expansion, or the free endpoint's particle
minus free-energy comparison, on the given comoving column. -/
def ClockRawTimeComparison (F : Factors x) (S : Sectors x.H) (L b : ℝ)
    (y grad : Amp) (fitted : ℝ) (v : x.H.E) (m : ℕ) (raw : ℝ) : Prop :=
  let U := fittedDisplacement (x := x) S L b y
  let C : Four := L • (fitted, flux y)
  let E := (S.fock c.hbar).energy
  (∃ Araw : OneDateLadder S (toEnergy c grad),
    ∀ {q : x.H.E}, Graph Araw.Y.operator v q → ∃ err,
      Graph x.F.energy.operator (F.radial (U v)) (F.radial (U (C.1 • v + q + err))) ∧
        E.graphBound m err raw) ∨
  (grad = y ∧ fitted = (normAmp y)^2 ∧
    ∀ {e : x.H.E}, Graph x.F.energy.operator (U v) (U e) → ∃ err,
      Graph x.F.energy.operator (F.radial (U v)) (F.radial (U (e + err))) ∧
        E.graphBound m err raw)

/-- The free endpoint uses the same four labels in both clock ranges. -/
theorem tangentChargeLabel_free (c : Constants) (b : ℝ) (y : Amp) :
    tangentChargeLabel c b y y = freeChargeLabel c b y := by
  funext i
  refine Fin.cases ?_ (fun _ => rfl) i
  exact (fittedTimeInsertion_free_gradient_label c b y).symm

private theorem clockVertical_as_ladder {H : Hilbert} (S : Sectors H) {f : Amp}
    (hf : Amplitude f) : ∃ A : OneDateLadder S f, A.Y = clockVertical S f := by
  let A := (oneDateLadder_exists S (clockLabel f).property).some
  have hEq := clockLabel_valid hf
  have hCast {g₁ g₂ : Amp} (h : g₁ = g₂) (B : OneDateLadder S g₁) :
      (h ▸ B : OneDateLadder S g₂).Y = B.Y := by
    subst g₂
    rfl
  exact ⟨hEq ▸ A, hCast hEq A⟩

/-- Every fitted vertical field spends one ordinary energy order, on the
entire maximal input graph. -/
theorem fittedClock_vertical_price (S : Sectors x.H) (m : ℕ) :
    ∃ K > (0 : ℝ), ∀ (b : ℝ) (y grad : Amp) {M : ℝ},
      X (m+2) ((b ^ 2)⁻¹ • grad) → xNorm (m+2) ((b ^ 2)⁻¹ • grad) ≤ M →
      (∀ i, Amplitude (weightAmp (labelWeight 1) (freeChargeLabel c b y i))) →
      (∀ i, Amplitude (weightAmp (labelWeight (m+1)) (freeChargeLabel c b y i)) ∧
        normAmp (weightAmp (labelWeight (m+1)) (freeChargeLabel c b y i)) ≤ M) →
      ∀ i {v z : x.H.E},
        let E := (S.fock c.hbar).energy
        Graph (E.power ((m+1 : ℕ) : ℝ)) v z →
        ∃ f w, Graph (clockVertical S (tangentChargeLabel c b y grad i)).operator v f ∧
          Graph (E.power m) f w ∧ ‖w‖ ≤ K * M * ‖z‖ := by
  obtain ⟨B₀,hB₀,hTime⟩ := free_vertical_gradient_graph_price S c m
  obtain ⟨B₁,hB₁,hSpace⟩ := free_vertical_graph_price S c.quantum m
  let K := max B₀ B₁
  have hK : 0 < K := hB₀.trans_le (le_max_left _ _)
  refine ⟨K,hK,?_⟩
  intro b y grad M hGrad hGradN hLabel₁ hLabelM i v z E hz
  refine Fin.cases ?_ (fun j => ?_) i
  · obtain ⟨hv,_,_⟩ := normalized_time_gradient_removal c m b hGrad
    obtain ⟨A,hA⟩ := clockVertical_as_ladder S hv
    obtain ⟨f,w,hf,hw,hwN⟩ := hTime b hGrad A hz
    rw [hA] at hf
    exact ⟨f,w,hf,hw,hwN.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_left _ _) hGradN (Real.sqrt_nonneg _) hK.le) (norm_nonneg _))⟩
  · have hv := amp_of_labelWeight_one (hLabel₁ j.succ)
    obtain ⟨A,hA⟩ := clockVertical_as_ladder S hv
    obtain ⟨f,w,hf,hw,hwN⟩ := hSpace hv (hLabelM j.succ).1 A hz
    rw [hA] at hf
    exact ⟨f,w,hf,hw,hwN.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_right _ _) (hLabelM j.succ).2 (Real.sqrt_nonneg _) hK.le)
      (norm_nonneg _))⟩

/-- One normalized physical insertion on a column with the raw time
comparison. The first vertical field is the same field used on the entire
ordinary graph. -/
theorem fittedClock_pointwise_step (F : Factors x) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (m : ℕ) {L b : ℝ} (hL : 0 < L) (hb : b ≠ 0)
    (y grad : Amp) (fitted : ℝ) (hy : SmoothEnergy y)
    (hg : Amplitude (toAmp c ((b ^ 2)⁻¹ • y)))
    (hGrad : X (m+2) ((b ^ 2)⁻¹ • grad))
    (hLabel₁ : ∀ i, Amplitude (weightAmp (labelWeight 1) (freeChargeLabel c b y i)))
    (hLabelM : ∀ i, Amplitude (weightAmp (labelWeight (m+1)) (freeChargeLabel c b y i)))
    {v z : x.H.E} {raw : ℝ} (hRaw : 0 ≤ raw)
    (hz : Graph ((S.fock c.hbar).energy.power ((m+1 : ℕ) : ℝ)) v z)
    (hCompare : ClockRawTimeComparison F S L b y grad fitted v m raw) (i : Index) :
    let E := (S.fock c.hbar).energy
    let J := fittedFrame F S L b y
    let C : Four := L • (fitted, flux y)
    let T (p : Four) := (b ^ 2)⁻¹ • (p - C)
    ∃ a f, Graph (chargeCoordinateSpectrum x.C.charge (T := T) (by dsimp [T]; fun_prop) i).operator
      (J v) (J a) ∧ Graph (clockVertical S (tangentChargeLabel c b y grad i)).operator v f ∧
      E.graphBound m (a-f) ((L*b^2)⁻¹ * ‖z‖ + (b ^ 2)⁻¹ * raw) := by
  intro E J C T
  let g := toAmp c ((b ^ 2)⁻¹ • y)
  let p (i : Index) (k : Space3) := at4 (quantum c k) i
  have hyS : SmoothEnergy ((b ^ 2)⁻¹ • y) := fun k => QG.Scalar.Geometry.x_smul _ (hy k)
  have hy₀ : Amplitude y := by simpa only [X,xWeight_zero] using hy 0
  have hFree (j : Index) : Amplitude (freeChargeLabel c b y j) :=
    amp_of_labelWeight_one (hLabel₁ j)
  have hgω : Amplitude (weightAmp (fun k => c.hbar * ‖k‖) g) := hFree 0
  have hgq₁ (j : Index) : Amplitude (weightAmp (p j) (weightAmp (labelWeight 1) g)) := by
    convert hLabel₁ j using 1
    funext k
    exact smul_comm (↑(p j k) : ℂ) (↑(labelWeight 1 k) : ℂ) (g k)
  have hCount : 0 ≤ (L*b^2)⁻¹ * ‖z‖ := by positivity
  have hRes : 0 ≤ (b ^ 2)⁻¹ * raw := by positivity
  refine Fin.cases ?_ (fun j => ?_) i
  · rcases hCompare with ⟨Araw,hUpper⟩ | ⟨hFreeGrad,hFreeCentre,hLower⟩
    · obtain ⟨_,_,hTime⟩ := fittedTimeInsertion_upper_installed_price F S m
      obtain ⟨hv,_,_⟩ := normalized_time_gradient_removal c m b hGrad
      obtain ⟨A,hA⟩ := clockVertical_as_ladder S hv
      obtain ⟨a,f,_,_,zd,ha,hf,_,_,_,_,hzd,hzdN⟩ := hTime hb y grad fitted hGrad A Araw hz
        (fun h => hUpper h)
      rw [hA] at hf
      exact ⟨a,f,ha,hf,zd,hzd,hzdN.trans (le_add_of_nonneg_left hCount)⟩
    · subst grad
      subst fitted
      obtain ⟨_,_,hTime⟩ := fittedTimeInsertion_lower_installed_price F S hF m
      obtain ⟨A,hA⟩ := clockVertical_as_ladder S (hFree 0)
      obtain ⟨a,f,_,_,zd,ha,hf,_,_,_,_,hzd,hzdN⟩ := hTime hL hb y hy₀ hyS
        hg hgω (hFree 0) (hgq₁ 0) (hLabelM 0) A hz (fun h => hLower h)
      rw [hA, ← tangentChargeLabel_free c b y] at hf
      exact ⟨a,f,ha,hf,zd,hzd,hzdN⟩
  · obtain ⟨_,_,hSpace⟩ := fittedEndpoint_spatial_installed_price F S hF m
    obtain ⟨A,hA⟩ := clockVertical_as_ladder S (hFree j.succ)
    obtain ⟨a,f,_,_,zd,ha,hf,_,_,_,_,hzd,hzdN⟩ := hSpace j hL hb y fitted hyS
      hg hgω (hFree j.succ) (hgq₁ j.succ) (hLabelM j.succ) A hz
    rw [hA] at hf
    exact ⟨a,f,ha,hf,zd,hzd,hzdN.trans (le_add_of_nonneg_right hRes)⟩

end QG.Scalar.Dynamics.Radiation
