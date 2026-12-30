import QG.Scalar.Measurements.Survey.Launches.PilotGrazingSymbolAction
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingSymbolSchwartz
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingModulatedSpectrum

/-! The physical left Fourier action of a matrix row on a finite moving series. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open private complexFourierCLM from QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredEnvelope
open private grazingIntegrated_temperate from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeriesIntegrated
open scoped SchwartzMap

set_option autoImplicit false
set_option maxHeartbeats 1700000

local notation "Phase" => Space3 × Space3
local notation "Env" => 𝓢(Space3, ℂ)

/-- One Cartesian component, before projection onto the physical screen.
The symbol is expressed relative to the moving position and normalized momentum. -/
def pilotGrazingLeftRow (l : ℝ) (y p : Space3) (R : Component → Phase → ℂ)
    (f : Component → Env) (x : Space3) : ℂ :=
  ∑ b, faceFlatComplexFourier (SchwartzMap.smulLeftCLM ℂ
    (fun z : Space3 => R b (x-y,(l^2)⁻¹ • z-p)) (faceFlatComplexFourier (f b))) (-x)

/-- After removing the carrier and its density, the output is uniformly
Schwartz. The component symbols may depend on the scale. -/
theorem pilotGrazingLeftRow_envelope (j k : ℕ) {c : ℝ} (hc : 0 < c)
    (m : ℕ → ℕ) (T : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n)
    (S : ℕ × ℕ → ℝ) (hS : ∀ i, 0 ≤ S i) :
    ∃ U : ℕ × ℕ → ℝ, (∀ i, 0 ≤ U i) ∧
    ∀ {l : ℝ}, 1 ≤ l → ∀ y p : Space3,
    ∀ (g : ℕ → Component → Env) (f : Component → Env),
    (∀ e ≤ j, ∀ a i, schwartzSeminormFamily ℝ Space3 ℂ i (g e a) ≤ S i) →
    (∀ a z, faceFlatComplexFourier (f a) z =
      (((l * Real.sqrt l)⁻¹ : ℝ) : ℂ) * grazingCarrierPhase (-z) y *
        ∑ i ∈ Finset.range (j+1), ((l⁻¹:ℝ):ℂ)^i * faceFlatComplexFourier (g i a) (l⁻¹ • (z-l^2 • p))) →
    ∀ (R : Component → Phase → ℂ), (∀ a, PilotGrazingSymbolBounds l c k 0 m T (R a)) →
    ∃ H : Env, (∀ i, schwartzSeminormFamily ℝ Space3 ℂ i H ≤ U i) ∧
      ∀ x, pilotGrazingLeftRow l y p R f x =
        ((l * Real.sqrt l : ℝ) : ℂ) * pilotGrazingModulate l y p H x := by
  let W (i : ℕ × ℕ) := ((j:ℝ)+1)*S i
  have hW (i) : 0 ≤ W i := mul_nonneg (by positivity) (hS i)
  obtain ⟨U,hU,action⟩ := pilotGrazingSymbolSchwartz k hc m T hT W hW
  refine ⟨fun i => (Fintype.card Component : ℝ)*U i, fun i => mul_nonneg (by positivity) (hU i),?_⟩
  intro l hl y p g f hg hf R hR
  have hl₀ := zero_lt_one.trans_le hl
  let h (a : Component) := ∑ e ∈ Finset.range (j+1), (l⁻¹)^e • g e a
  have hSem (a : Component) (i) : schwartzSeminormFamily ℝ Space3 ℂ i (h a) ≤ W i := by
    let v := schwartzSeminormFamily ℝ Space3 ℂ i
    calc
      _ ≤ ∑ e ∈ Finset.range (j+1), v ((l⁻¹)^e • g e a) :=
        Finset.le_sum_of_subadditive v (map_zero v).le (map_add_le_add v) _ _
      _ ≤ ∑ _e ∈ Finset.range (j+1), S i := by
        refine Finset.sum_le_sum fun e he => ?_
        rw [map_smul_eq_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (l⁻¹)^e)]
        exact (mul_le_of_le_one_left (apply_nonneg v _)
          (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hl))).trans
            (hg e (Nat.le_of_lt_succ (Finset.mem_range.mp he)) a i)
      _ = _ := by simp [W]
  have hProfile (a : Component) (z : Space3) : faceFlatComplexFourier (f a) z =
      (((l * Real.sqrt l)⁻¹ : ℝ) : ℂ) * grazingCarrierPhase (-z) y *
        faceFlatComplexFourier (h a) (l⁻¹ • (z-l^2 • p)) := by
    rw [hf]
    congr 1
    let x := l⁻¹ • (z-l^2 • p)
    change (∑ e ∈ Finset.range (j+1), ((l⁻¹:ℝ):ℂ)^e * complexFourierCLM (g e a) x) =
      complexFourierCLM (∑ e ∈ Finset.range (j+1), (l⁻¹)^e • g e a) x
    simp only [map_sum, map_smul, sum_apply, smul_apply, Complex.real_smul, Complex.ofReal_pow]
  choose H hBound hAction using fun a => action hl (R a) (hR a) (h a) (hSem a)
  refine ⟨∑ a, H a, fun i => ?_, fun x => ?_⟩
  · let v := schwartzSeminormFamily ℝ Space3 ℂ i
    refine (Finset.le_sum_of_subadditive v (map_zero v).le (map_add_le_add v) _ _).trans ?_
    simpa only [Finset.sum_const, Finset.card_univ,nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) fun a _ => hBound a i)
  · simp only [pilotGrazingLeftRow,pilotGrazingModulate,sum_apply,
      ← mul_assoc,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hAction]
    exact pilotGrazingSymbolScale hl₀ y p (h a) (f a) (hProfile a) (R a)
      (grazingIntegrated_temperate hl hT (R a) (hR a)) x

/-- Each tensor component of an order-zero inverse symbol gives a physical
Schwartz representative with the exact order-four bank normalization. -/
theorem pilotGrazingLeftRow_spectrum (j k : ℕ) {c : ℝ} (hc : 0 < c)
    (m : ℕ → ℕ) (T : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n)
    (S : ℕ × ℕ → ℝ) (hS : ∀ i, 0 ≤ S i) :
    ∃ V : ℕ × ℕ → ℝ, (∀ i, 0 ≤ V i) ∧
    ∀ (N : ℕ) (l : ℝ), 1 ≤ l → l ≤ (N:ℝ)^2 → ∀ y p : Space3,
    ∀ (g : ℕ → Component → Env) (f : Component → Env),
    (∀ e ≤ j, ∀ a i, schwartzSeminormFamily ℝ Space3 ℂ i (g e a) ≤ S i) →
    (∀ a z, faceFlatComplexFourier (f a) z =
      (((l * Real.sqrt l)⁻¹ : ℝ) : ℂ) * grazingCarrierPhase (-z) y *
        ∑ i ∈ Finset.range (j+1), ((l⁻¹:ℝ):ℂ)^i * faceFlatComplexFourier (g i a) (l⁻¹ • (z-l^2 • p))) →
    ∀ R : Axis → Axis → Component → Phase → ℂ,
    (∀ i j a, PilotGrazingSymbolBounds l c k 0 m T (R i j a)) →
    ∃ D H : Axis → Axis → Env, (∀ i j a, schwartzSeminormFamily ℝ Space3 ℂ a (H i j) ≤ V a) ∧
      (∀ i j x, D i j x = pilotGrazingLeftRow l y p (R i j) f x) ∧
      ∀ z i j, faceFlatComplexFourier (D i j) z = pilotGrazingSpectrum N 4 (l^2) y p H z (tt i j) := by
  obtain ⟨U,_,applyRow⟩ := pilotGrazingLeftRow_envelope j k hc m T hT S hS
  obtain ⟨V,hV,spectrum⟩ := pilotGrazingModulatedSpectrum U
  refine ⟨V,hV,?_⟩
  intro N l hl hN y p g f hg hf R hR
  choose A hA eq using fun i j => applyRow hl y p g f hg hf (R i j) (hR i j)
  obtain ⟨D,H,hH,hD,hFourier⟩ := spectrum N l hl hN y p A hA
  exact ⟨D,H,hH,fun i j x => (hD i j x).trans (eq i j x).symm,hFourier⟩

end QG.Scalar.Measurements.Stations
