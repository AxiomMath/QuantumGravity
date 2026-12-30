import QG.Scalar.Fields.Newton.Angular.HighDirectionalGate
import QG.Scalar.Fields.Newton.Activation.NewtonCopyColumn

/-! Height cancellation for the actual scalar ordered copy on a parameter chart. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open QG.Scalar.Laboratory Geometry.Dirichlet
open private directional_const from QG.Scalar.Fields.Newton.Angular.HighDirectionalHeight

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

private abbrev E := ↥freeSpace

private local instance {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (E →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup

private local instance {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (E →L[ℝ] F) := ContinuousLinearMap.toNormedSpace

/-- At a fixed centre the directional prices depend only on the germ.
The replacement must also be globally smooth. -/
theorem HighDirectionalJets.congr_of_eventuallyEq
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {k : ℕ} {u : P} {T : P →L[ℝ] ↥freeSpace} {d C : ℝ} {f g : ↥freeSpace → ℝ}
    (hf : HighDirectionalJets k u T d f C) (he : f =ᶠ[𝓝 (T u)] g)
    (hg : ContDiff ℝ ∞ g) : HighDirectionalJets k u T d g C := by
  have transfer {F G : P → ℝ} (hF : NewtonJets k u F C)
      (hE : F =ᶠ[𝓝 u] G) (hG : ContDiff ℝ ∞ G) : NewtonJets k u G C := by
    refine ⟨hG, fun i hi => ?_⟩
    rw [← (hE.iteratedFDeriv ℝ i).eq_of_nhds]
    exact hF.bound i hi
  have hT : Tendsto T (𝓝 u) (𝓝 (T u)) := T.continuous.continuousAt
  have hg₁ : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have hg₂ : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ g)) := hg₁.fderiv_right (by simp)
  have he₁ := he.fderiv (𝕜 := ℝ)
  have he₂ := he₁.fderiv (𝕜 := ℝ)
  refine ⟨hg, transfer hf.value (he.comp_tendsto hT) (hg.comp T.contDiff), ?_, ?_⟩
  · intro v hv
    exact transfer (hf.first v hv)
      ((he₁.comp_tendsto hT).mono fun _ hz => DFunLike.congr_fun hz v)
      ((hg₁.comp T.contDiff).clm_apply contDiff_const)
  · intro v w hv hw
    exact transfer (hf.second v w hv hw)
      ((he₂.comp_tendsto hT).mono fun _ hz => DFunLike.congr_fun (DFunLike.congr_fun hz v) w)
      (((hg₂.comp T.contDiff).clm_apply contDiff_const).clm_apply contDiff_const)

private theorem square_jets {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {k : ℕ} {u : P} {T : P →L[ℝ] E} {d A : ℝ} {f : E → ℝ}
    (hf : HighDirectionalJets k u T d f A) :
    HighDirectionalJets k u T d (fun z => f z ^ 2) (4 * (2 : ℝ)^k * A * A) := by
  simpa only [pow_two] using hf.mul hf

/-- Each of the squared gate factors costs two powers of the height.
The stage coefficients and reserve bound absorb those powers, including
the case where the reserve filter has zero germ at the centre. -/
theorem high_directional_copy_error (k : ℕ) {B : ℝ} (hB : 0 < B) :
    ∃ C > (0 : ℝ), ∀ {h b t : ℝ}, 1 ≤ h → 1 ≤ b → t ∈ Icc 0 1 →
      ∀ (N : ℕ) {bias gamma beta : ℝ},
      |bias| * h^(2*N) ≤ B*t → |gamma| * h^(2*N) ≤ B*t → |beta| * h^(2*N) ≤ B*t →
      ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
        {u : P} {T : P →L[ℝ] ↥freeSpace} {d : ℝ} {m w a e₀ eν : ↥freeSpace → ℝ},
      HighDirectionalJets k u T d m B → HighDirectionalJets k u T d w (B*h^N) →
      HighDirectionalJets k u T d a B → HighDirectionalJets k u T d e₀ B →
      HighDirectionalJets k u T d eν (B/b) →
      (h^(2*N) * b⁻¹ ≤ B*t ∨ a =ᶠ[𝓝 (T u)] fun _ => 0) →
      HighDirectionalJets k u T d
        (fun y => newtonCopyValue bias gamma beta (m y) (w y) (a y) (e₀ y) (eν y) - m y) (C*t) := by
  let Q := 4 * (2 : ℝ)^k
  let KW := Q*B*B
  let KG := Q*(1 + B)*(1 + B)
  let KR := Q*KW*(Q*KW*B)
  let C := Q*(KG*B)*B + Q*(KW*B)*B + Q*(KW*B)*B + KR*B
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hKW : 0 < KW := by dsimp [KW]; positivity
  have hKG : 0 < KG := by dsimp [KG]; positivity
  have hKR : 0 < KR := by dsimp [KR]; positivity
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro h b t hh _ ht N bias gamma beta hBias hGamma hBeta P _ _ u T d m w a e₀ eν
    hm hw ha he₀ heν hCancel
  let H := h^(2*N)
  have hPow : (h^N)^2 = H := by dsimp only [H]; rw [← pow_mul, Nat.mul_comm]
  have hComplement : HighDirectionalJets k u T d (fun y => 1 - w y) ((1+B)*h^N) := by
    have hOne : HighDirectionalJets k u T d (fun _ => 1) 1 := by
      simpa only [abs_one] using directional_const (k := k) (u := u) (T := T) (d := d) 1
    apply (hOne.sub hw).mono
    rw [add_mul, one_mul]
    exact add_le_add (one_le_pow₀ hh) le_rfl
  have hWSq : HighDirectionalJets k u T d (fun y => w y ^ 2) (KW*H) := by
    rw [← hPow]
    exact (square_jets hw).mono (by dsimp only [KW, Q]; ring_nf; exact le_rfl)
  have hGSq : HighDirectionalJets k u T d (fun y => (1 - w y)^2) (KG*H) := by
    rw [← hPow]
    exact (square_jets hComplement).mono (by dsimp only [KG, Q]; ring_nf; exact le_rfl)
  have weighted {c A : ℝ} {g : E → ℝ} (hA : 0 ≤ A)
      (hg : HighDirectionalJets k u T d g (A*H)) (hc : |c| * H ≤ B*t) :
      HighDirectionalJets k u T d (fun y => c * g y) (A*B*t) := by
    apply (hg.const_mul c).mono
    calc
      _ = A * (|c| * H) := by ring
      _ ≤ A * (B*t) := mul_le_mul_of_nonneg_left hc hA
      _ = _ := by ring
  have hDamping := (weighted hKG.le hGSq hGamma).mul hm
  have hBiasTerm := (weighted hKW.le hWSq hBias).mul hm
  have hGuard := (weighted hKW.le hWSq hBeta).mul he₀
  have hReserve : HighDirectionalJets k u T d (fun y => w y ^ 2 * (a y ^ 2 * eν y)) (KR*B*t) := by
    rcases hCancel with hSmall | hZero
    · apply (hWSq.mul ((square_jets ha).mul heν)).mono
      calc
        _ = KR * (H * b⁻¹) := by dsimp only [KR, KW, Q]; rw [div_eq_mul_inv]; ring
        _ ≤ KR * (B*t) := mul_le_mul_of_nonneg_left hSmall hKR.le
        _ = _ := by ring
    · have hConst : HighDirectionalJets k u T d (fun _ => 0) 0 := by
        simpa only [abs_zero] using directional_const (k := k) (u := u) (T := T) (d := d) 0
      have hAZero := hConst.congr_of_eventuallyEq hZero.symm ha.smooth
      apply (hWSq.mul ((square_jets hAZero).mul heν)).mono
      simpa only [mul_zero, zero_mul] using
        (show 0 ≤ KR*B*t from mul_nonneg (mul_nonneg hKR.le hB.le) ht.1)
  have hCopy : (fun y => newtonCopyValue bias gamma beta (m y) (w y) (a y) (e₀ y) (eν y) - m y) =
      fun y => (bias * w y^2) * m y - (gamma * (1 - w y)^2) * m y -
        (beta * w y^2) * e₀ y - w y^2 * (a y^2 * eν y) := by
    funext y
    unfold newtonCopyValue
    ring
  rw [hCopy]
  apply (((hBiasTerm.sub hDamping).sub hGuard).sub hReserve).mono
  dsimp only [C, Q]
  ring_nf
  exact le_rfl

end QG.Scalar.Fields
