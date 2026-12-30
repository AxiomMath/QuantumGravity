import QG.Scalar.Fields.Transfers.MovingOrderedGraph
import QG.Scalar.Fields.Transfers.MovingCoherentEnergyStep

/-! The free and ordinary linear Stone columns as operators on the common
energy domain. Their order in the square of the centered gate is retained. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral Recognition Removal
open private weighted_free_step moving_coherent_energy_action
  from QG.Scalar.Fields.Transfers.MovingCoherentEnergyStep
open private ordinaryStone_exists from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

variable {H : Hilbert}

/-- The original Fock free generator acts on the common energy domain.
Its shifted graph estimate loses a single power. -/
theorem movingCore_free {h : ℝ} (S : Sectors H) (hh : 0 < h) :
    let E := (S.fock h).energy
    ∃ A : Module.End ℂ (movingEnergyCore E),
      (∀ v, Graph E.operator v.1 (A v).1) ∧
      ∀ m, movingCoreBound A m (m+1) 2 := by
  dsimp only
  let E := (S.fock h).energy
  apply movingCore_lift E.operator 1 (fun _ => 2)
  intro m v
  have hg : Graph (E.power ((m : ℝ)+1)) v.1 (movingCorePower E (m+1) v) := by
    simpa only [Nat.cast_add, Nat.cast_one] using movingCorePower_graph E (m+1) v
  obtain ⟨w, y, hW, hY, hN⟩ := weighted_free_step S hh m hg
  exact ⟨w,hW,y,hY,hN⟩

/-- An ordinary displacement Stone generator on the same domain, with
its physical label and a one-order graph loss at every output order. -/
theorem movingCore_ordinaryStone {h : ℝ} (S : Sectors H) (hh : 0 < h)
    {g : Amp} (hg : Amplitude g)
    (hgw : ∀ m : ℕ, Amplitude (weightAmp (labelWeight (m+1)) g)) :
    let E := (S.fock h).energy
    ∃ (X : Spectrum H) (B : Module.End ℂ (movingEnergyCore E)) (C : ℕ → ℝ),
      Stone X (fun t => S.displacement (t • g)) ∧
      (∀ v, Graph X.operator v.1 (B v).1) ∧
      (∀ m, 0 ≤ C m) ∧ (∀ m, movingCoreBound B m (m+1) (C m)) := by
  dsimp only
  let E := (S.fock h).energy
  have hE := (S.energyScale hh).nonnegative
  obtain ⟨X, hX⟩ := ordinaryStone_exists S hg
  have hW (m : ℕ) : ∃ C ≥ 0, ∀ v : movingEnergyCore E, ∃ y,
      Graph X.operator v.1 y ∧ E.graphBound m y (C * ‖movingCorePower E (m+1) v‖) := by
    obtain ⟨K, hK, hControl⟩ := ordinary_linear_energy_graph S hh m
    obtain ⟨T,U,_,_,hU,_,hT,hPass,_⟩ := hControl hg (hgw m) hX
    refine ⟨K*normAmp (weightAmp (labelWeight (m+1)) g),
      mul_nonneg hK.le (Real.sqrt_nonneg _), fun v => ?_⟩
    let z := movingCorePower E (m+1) v
    have hv : v.1 = graphInverse E 1 (graphInverse E m z) := by
      rw [← graphInverse_add hE, Nat.add_comm 1 m]
      exact (graphInverse_iff hE (m+1) _ _).mp (movingCorePower_graph E (m+1) v)
    refine ⟨T (graphInverse E m z), ?_, U z, ?_, ?_⟩
    · rw [hv]
      exact hT _
    · exact (graphInverse_iff hE m _ _).mpr (hPass z)
    · exact (U.le_opNorm z).trans (mul_le_mul_of_nonneg_right hU (norm_nonneg z))
  choose C hC hW using hW
  obtain ⟨B,hB,hBounds⟩ := movingCore_lift X.operator 1 C hW
  exact ⟨X,B,C,hX,hB,hC,hBounds⟩

/-- The first two normalized spectral insertions on the actual displaced
column are the first and second noncommutative powers of the explicit
operator `ε B + ε² A` on the common domain. -/
theorem movingCore_centered_pair {h : ℝ} (S : Sectors H) (hh : 0 < h)
    {f : Amp} (hf : Amplitude f) (hf₁ : Amplitude (weightAmp (labelWeight 1) f))
    (hw : Amplitude (weightAmp (fun k => h * ‖k‖) f))
    (hw₁ : Amplitude (weightAmp (fun k => h * ‖k‖) (weightAmp (labelWeight 1) f)))
    {ε β : ℝ} (hε : 0 < ε) {X : Spectrum H}
    (hX : Stone X (fun t => S.displacement
      (t • (Complex.I • weightAmp (fun k => h * ‖k‖) f))))
    (A B : Module.End ℂ (movingEnergyCore (S.fock h).energy))
    (hA : ∀ v, Graph (S.fock h).energy.operator v.1 (A v).1)
    (hB : ∀ v, Graph X.operator v.1 (B v).1) :
    let E := (S.fock h).energy
    let D := S.displacement (ε⁻¹ • f)
    let a := (pairAmp f (weightAmp (fun k => h * ‖k‖) f)).re
    let d (t : ℝ) := ((β * (ε^2*t) - β*a : ℝ) : ℂ)
    let K := (β : ℂ) • ((ε : ℂ) • B + (ε : ℂ)^2 • A)
    ∀ v : movingEnergyCore E,
      Graph (E.mult d) (D v.1) (D (K v).1) ∧
      Graph (E.mult (d^2)) (D v.1) (D ((K*K) v).1) := by
  dsimp only
  let E := (S.fock h).energy
  let D := S.displacement (ε⁻¹ • f)
  let a := (pairAmp f (weightAmp (fun k => h * ‖k‖) f)).re
  let d₀ (t : ℝ) := ((ε^2*t-a : ℝ) : ℂ)
  let d (t : ℝ) := ((β * (ε^2*t)-β*a : ℝ) : ℂ)
  let K := (β : ℂ) • ((ε : ℂ) • B + (ε : ℂ)^2 • A)
  have hd₀ : Measurable d₀ := ((measurable_const.mul measurable_id).sub_const _).complex_ofReal
  have hs : (β : ℂ) • d₀ = d := by
    funext t
    change (β : ℂ) * d₀ t = d t
    dsimp [d₀,d]
    push_cast
    ring
  have hd : Measurable d := hs ▸ hd₀.const_smul (β : ℂ)
  have hFirst (v : movingEnergyCore E) : Graph (E.mult d) (D v.1) (D (K v).1) := by
    have h := moving_coherent_energy_action S hh hf hf₁ hw hw₁ hX hε
      (by exact_mod_cast movingCorePower_graph E 1 v) (hA v) (hB v)
    have ht := graphSmul hd₀ h (β : ℂ)
    rw [hs, ← map_smul] at ht
    convert ht using 2
    change (β : ℂ) • ((ε : ℂ) • (B v).1 + (ε : ℂ)^2 • (A v).1) =
      (β : ℂ) • (ε^2 • (A v).1 + ε • (B v).1)
    simp only [← Complex.ofReal_pow, Complex.coe_smul]
    rw [add_comm]
  intro v
  refine ⟨hFirst v, ?_⟩
  rw [pow_two, Module.End.mul_apply]
  exact (graphProduct (A := E) (f := d) (g := d) (y := D (K (K v)).1)
    hd hd (hFirst v)).mp (hFirst (K v))

/-- The mixed linear/free words in the centered square start at cubic
order. The estimate keeps both orders of the mixed insertion. -/
theorem movingCore_centered_square_error {E : Spectrum H}
    (A B : Module.End ℂ (movingEnergyCore E)) {m : ℕ} {ε β a b : ℝ}
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : movingCoreBound A m (m+1) a)
    (hA' : movingCoreBound A (m+1) (m+2) a)
    (hB : movingCoreBound B m (m+1) b)
    (hB' : movingCoreBound B (m+1) (m+2) b) :
    let K := (β : ℂ) • ((ε : ℂ) • B + (ε : ℂ)^2 • A)
    movingCoreBound (K*K - ((β : ℂ)*(ε : ℂ))^2 • (B*B))
      m (m+2) (|β|^2 * (b*a + a*b + a*a) * ε^3) := by
  dsimp only
  let e : ℂ := ε
  let d : ℂ := β
  let K := d • (e • B + e^2 • A)
  have hEq : K*K - (d*e)^2 • (B*B) =
      (d^2*e^3) • (B*A + A*B) + (d^2*e^4) • (A*A) := by
    apply LinearMap.ext
    intro v
    simp only [K, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.add_apply, map_smul, map_add, smul_add, smul_smul]
    module
  change movingCoreBound (K*K - (d*e)^2 • (B*B)) m (m+2) _
  rw [hEq]
  have h := movingCoreBound_add
    (movingCoreBound_smul (d^2*e^3)
      (movingCoreBound_add (movingCoreBound_mul hb hB hA') (movingCoreBound_mul ha hA hB')))
    (movingCoreBound_smul (d^2*e^4) (movingCoreBound_mul ha hA hA'))
  have he : ‖e‖ = ε := by dsimp [e]; rw [Complex.norm_real, Real.norm_of_nonneg hε.1]
  have hd : ‖d‖ = |β| := by dsimp [d]; rw [Complex.norm_real, Real.norm_eq_abs]
  simp only [norm_mul, norm_pow, he, hd] at h
  apply movingCoreBound_mono _ h
  have hε₄ : ε^4 ≤ ε^3 := by
    rw [show (4 : ℕ) = 3+1 from rfl, pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hε.1 _) hε.2
  calc
    _ ≤ |β|^2 * ε^3 * (b*a+a*b) + |β|^2 * ε^3 * (a*a) :=
      add_le_add_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hε₄ (sq_nonneg |β|)) (mul_nonneg ha ha)) _
    _ = _ := by ring

end QG.Scalar.Fields
