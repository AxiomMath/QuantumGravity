import QG.Scalar.Fields.Newton.Spin.HighSpinScale
import QG.Scalar.Fields.Newton.Spin.HighSpinLinear
import QG.Scalar.Fields.Newton.Spin.NewtonInputWindow
import QG.Scalar.Fields.Newton.Spin.NewtonSpinLift
import QG.Scalar.Fields.Newton.Spin.NewtonSpinStone

/-! The two orientations of one Cartesian coefficient at a moving
incident centre. Free and joint energy have the same half-degree
price. Only the active legs contribute to the cost. -/

noncomputable section

open Set
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering
open private newton_spin_product_zero from QG.Scalar.Fields.Newton.Spin.NewtonInputWindow
open private spinStone_eq_of_annular_tests from QG.Scalar.Fields.Newton.Spin.NewtonSpinStone

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

variable {H : Hilbert} (S : Sectors H) (c : Constants) (j : ℕ)

local notation "J" => S.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "E" => (S.fock c.hbar).energy
local notation "hV" => trialPhysicalAnnulus_measurable c j 1
local notation "Core" => movingEnergyCore J

private theorem high_spin_polar_cap (l k : ℕ) {M : ℝ} (hM : 1 ≤ M) :
    ∃ d ≥ (1:ℝ), ∃ K ≥ (0:ℝ), ∀ {u : ℝ} (hu : 0 < u), u ≤ M → 1 ≤ u*M →
      ∀ B : NewtonSpin k →L[ℂ] NewtonSpin l,
      let Z := (u:ℂ)^(l+k) • (newtonSpinScaled S hu c.quantum hV B +
        newtonSpinScaled S hu c.quantum hV B.adjoint)
      ∀ G : Spectrum H, G = J ∨ G = E →
        ∀ b : ℝ, 0 ≤ b → ∀ v : Core, G.P (Iic b) v.val = v.val →
          G.P (Iic (b+d)) (Z v) = Z v ∧
            ‖Z v‖ ≤ K*‖B‖*Real.sqrt ((1+b)^(l+k))*‖v.val‖ := by
  obtain ⟨d,hd,K,hK,cap⟩ := high_spin_scaled_cap S c j l k hM
  obtain ⟨d',_,K',hK',cap'⟩ := high_spin_scaled_cap S c j k l hM
  have hM₀ := zero_le_one.trans hM
  refine ⟨max d d',hd.trans (le_max_left ..),M^(l+k)*(K+K'),by positivity,?_⟩
  intro u hu huM hMu B Z G hG b hb v hv
  obtain ⟨hP,hN⟩ := cap hu huM hMu B G hG b hb v hv
  obtain ⟨hP',hN'⟩ := cap' hu huM hMu B.adjoint G hG b hb v hv
  have h₁ := high_cap_mono (add_le_add_right (le_max_left d d') b) hP
  have h₂ := high_cap_mono (add_le_add_right (le_max_right d d') b) hP'
  simp only [Z,LinearMap.smul_apply,LinearMap.add_apply]
  refine ⟨by rw [map_smul,map_add,h₁,h₂],?_⟩
  rw [ContinuousLinearMap.adjoint.norm_map, Nat.add_comm k l] at hN'
  rw [norm_smul,norm_pow,Complex.norm_of_nonneg hu.le]
  exact (mul_le_mul (pow_le_pow_left₀ hu.le huM (l+k))
    ((norm_add_le _ _).trans (add_le_add hN hN')) (norm_nonneg _)
    (pow_nonneg hM₀ _)).trans_eq (by ring)

private theorem high_spin_constant (T : Module.End ℂ Core)
    (hSym : ∀ v w, ⟪(T v).val,w.val⟫_ℂ = ⟪v.val,(T w).val⟫_ℂ)
    (a : ℝ) (hExp : ∀ {g h : Amp}, Amplitude g → Amplitude h →
      ∀ v : Core, v.val = S.expVec h →
        ⟪S.expVec g,(T v).val⟫_ℂ = (a:ℂ) * Complex.exp (pairAmp g h)) :
    T = (a:ℂ) • 1 := by
  have hExp' {h : Amp} (hh : Amplitude h) (v : Core) (hv : v.val = S.expVec h) :
      (T v).val = (a:ℂ) • v.val := by
    apply spinStone_eq_of_annular_tests S c.quantum
    intro z _
    have hg := amplitude_valid c.quantum z
    rw [hExp hg hh v hv,inner_smul_right,hv,S.coherent_pair hg hh]
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  apply spinStone_eq_of_annular_tests S c.quantum
  intro z hz
  let w : Core := ⟨_,newton_spin_bounded_mem S c.quantum z hz⟩
  change ⟪w.val,(T v).val⟫_ℂ = ⟪w.val,(a:ℂ) • v.val⟫_ℂ
  rw [← hSym,hExp' (amplitude_valid c.quantum z) w rfl,inner_smul_left,
    Complex.conj_ofReal,inner_smul_right]

/-- A single family of operators realizes the coherent polynomial and
has a uniform transfer width in both energy variables. The price and
width precede the scale ratio, the coefficient curve and the time. -/
theorem high_spin_coefficient (l k : ℕ) {M : ℝ} (hM : 1 ≤ M) :
    ∃ d ≥ (1:ℝ), ∃ K ≥ (0:ℝ), ∀ {u : ℝ} (hu : 0 < u), u ≤ M → 1 ≤ u*M →
      ∀ B : ℝ → NewtonSpin k →L[ℂ] NewtonSpin l, Continuous B →
        let X := fun (i : ℕ) {g : Amp} (hg : Amplitude g) =>
          newtonSpinProduct i (newton_indicator_amp hV (dilate_valid hu hg))
        let F := fun t {g h : Amp} (hg : Amplitude g) (hh : Amplitude h) => ⟪X l hg,B t (X k hh)⟫_ℂ
        ∃ T : ℝ → Module.End ℂ Core,
          (∀ v : Core, Continuous (fun t => (T t v).val)) ∧ ∀ t,
          (∀ v w, ⟪(T t v).val,w.val⟫_ℂ = ⟪v.val,(T t w).val⟫_ℂ) ∧
          (∀ G : Spectrum H, G = J ∨ G = E →
            ∀ b : ℝ, 0 ≤ b → ∀ v : Core, G.P (Iic b) v.val = v.val →
              G.P (Iic (b+d)) (T t v).val = (T t v).val ∧
                ‖(T t v).val‖ ≤ K*‖B t‖*Real.sqrt ((1+b)^(l+k))*‖v.val‖) ∧
          (∀ {g h : Amp} (hg : Amplitude g) (hh : Amplitude h) (v : Core),
            v.val = S.expVec h → ⟪S.expVec g,(T t v).val⟫_ℂ =
              (u:ℂ)^(l+k) * (F t hg hh + conj (F t hh hg)) * Complex.exp (pairAmp g h)) ∧
          (l+k = 0 → ∀ {g : Amp} (hg : Amplitude g),
            T t = ((2 * (F t hg hg).re : ℝ) : ℂ) • 1) := by
  let n := (l+k+1)/2
  obtain ⟨d,hd,K,hK,cap⟩ := high_spin_polar_cap S c j l k hM
  obtain ⟨_,_,lift⟩ := newton_spin_lift n d hd
  refine ⟨d,hd,K,hK,?_⟩
  intro u hu huM hMu B hB X F
  let Z := fun t => (u:ℂ)^(l+k) • (newtonSpinScaled S hu c.quantum hV (B t) +
    newtonSpinScaled S hu c.quantum hV (B t).adjoint)
  have symm (t : ℝ) (v w : Core) : ⟪Z t v,w.val⟫_ℂ = ⟪v.val,Z t w⟫_ℂ := by
    simp only [Z,LinearMap.smul_apply,LinearMap.add_apply,inner_smul_left,inner_smul_right,
      map_pow,Complex.conj_ofReal,inner_add_left,inner_add_right,newtonSpinScaled_adjoint,
      ContinuousLinearMap.adjoint_adjoint]
    exact congrArg ((u:ℂ)^(l+k) * ·) (add_comm _ _)
  have hJ := S.joint_nonnegative c.quantum zero_le_one
  have hT (t : ℝ) := lift J hJ (Z t) (symm t) (mul_nonneg hK (norm_nonneg (B t))) (by
    intro b hb v hv
    obtain ⟨hs,hn⟩ := cap hu huM hMu (B t) J (Or.inl rfl) b hb v hv
    refine ⟨hs,hn.trans ?_⟩
    have hRoot : Real.sqrt ((1+b)^(l+k)) ≤ (1+b)^n := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity,?_⟩
      rw [pow_two,← pow_add]
      exact pow_le_pow_right₀ (by linarith) (by unfold n; omega)
    gcongr)
  let T := fun t => (hT t).choose
  have hAct (t : ℝ) (v : Core) : (T t v).val = Z t v := (hT t).choose_spec.1 v
  refine ⟨T,?_,?_⟩
  · intro v
    simp only [hAct,Z,LinearMap.smul_apply,LinearMap.add_apply]
    exact continuous_const.smul ((high_spin_scaled_continuous S hu c.quantum hV B hB v).add
      (high_spin_scaled_continuous S hu c.quantum hV (fun t => (B t).adjoint)
        (ContinuousLinearMap.adjoint.continuous.comp hB) v))
  · intro t
    have hSym (v w : Core) : ⟪(T t v).val,w.val⟫_ℂ = ⟪v.val,(T t w).val⟫_ℂ := by
      rw [hAct,hAct]; exact symm t v w
    have hColumn {g h : Amp} (hg : Amplitude g) (hh : Amplitude h) (v : Core)
        (hv : v.val = S.expVec h) : ⟪S.expVec g,(T t v).val⟫_ℂ =
          (u:ℂ)^(l+k) * (F t hg hh + conj (F t hh hg)) * Complex.exp (pairAmp g h) := by
      rw [hAct]
      simp only [Z,LinearMap.smul_apply,LinearMap.add_apply]
      rw [inner_smul_right,inner_add_right,
        newtonSpinScaled_coherent S hu c.quantum hV (B t) hg hh v hv,
        newtonSpinScaled_coherent S hu c.quantum hV (B t).adjoint hg hh v hv,
        ContinuousLinearMap.adjoint_inner_right,← inner_conj_symm (B t (X k hg)) (X l hh)]
      dsimp only [F,X]
      ring
    refine ⟨hSym,?_,hColumn,?_⟩
    · intro G hG b hb v hv
      rw [hAct]
      exact cap hu huM hMu (B t) G hG b hb v hv
    · intro he g hg
      apply high_spin_constant S c _ hSym
      intro f y hf hy v hv
      have hX (i : ℕ) (hi : i = 0) {z : Amp} (hz : Amplitude z) : X i hz = X i hg := by
        subst i
        exact newton_spin_product_zero _ _
      have hF {z w : Amp} (hz : Amplitude z) (hw : Amplitude w) : F t hz hw = F t hg hg := by
        dsimp only [F]
        rw [hX l (by omega) hz,hX k (by omega) hw]
      rw [hColumn hf hy v hv,he,pow_zero,one_mul,hF hf hy,hF hy hf]
      congr 1
      apply Complex.ext <;> simp
      ring

end QG.Scalar.Fields
