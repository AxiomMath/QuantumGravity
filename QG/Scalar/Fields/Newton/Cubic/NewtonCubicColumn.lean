import QG.Scalar.Fields.Newton.Cubic.NewtonCubicSum
import QG.Scalar.Laboratory.Newton.Shear.NewtonGlobalArcs

/-! The masked column required by the two signed global motions at the opening and the
terminal probes. `sp:II:dy:pure-cost`. -/

noncomputable section

open Filter Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering Canonical.RadialDelay QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredNearby
open QG.Scalar.Laboratory (newtonColourInput newton_lower_label newton_projected_power NewtonProfileColumn)

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

private theorem cubic_active_set {N : ℕ} {c : Constants} (w : SplittingWindows N c)
    (z : Bool) (L : ℝ) :
    ∃ s : Finset ℕ, ∀ i, i ∈ s ↔ newtonProfileRegion w z L i := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hr.eventually_gt_atTop (L^32))
  refine ⟨(Finset.range M).filter (newtonProfileRegion w z L),fun i => ?_⟩
  rw [Finset.mem_filter,Finset.mem_range]
  exact ⟨And.right,fun hi => ⟨lt_of_not_ge fun h =>
    (not_lt_of_ge hi.2.2) (hM (w.d+i) (by omega)),hi⟩⟩

/-- On the registered, number-clipped row, the explicit vector field gives the full column
on the joint ball. The price is fixed before L, the colour, the meeting and the centre. The
same active set works for all these centres and meetings of one colour at scale L. -/
theorem newton_cubic_column {N : ℕ} (c : Constants) (cube : WickVertexCubeFamily N) :
    ∀ᶠ j₀ : ℕ in atTop, ∀ {W : Windows} {visible : ℕ} {ε Ec δ a : ℝ}
      {Z : Choice c cube 25 ε j₀ W} (Y : NewtonRows Z visible Ec δ a),
      0 < δ → 0 < a → ∀ {P : Set Amp}, (∀ p ∈ P, Amplitude p ∧ 0 < normAmp p) →
      IsCompact (ampLp '' P) → ∀ {b A D : ℝ}, 0 < b → 0 < A → 0 < D →
      ∀ {m : ℕ}, 160 ≤ m →
      ∃ ρ > (0:ℝ), ∃ M ≥ (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ (hL : 1 ≤ L) (z : Bool),
      ∃ s : Finset ℕ, (∀ i, i ∈ s ↔ newtonProfileRegion Z.window z L i) ∧
        ∀ x ∈ P, ∀ {f : Amp} (hf : Amplitude f),
          (∀ k, Amplitude (weightAmp (labelWeight k) f)) →
          normAmp (weightAmp (labelWeight (m+m+1)) f) ≤ D →
          Amplitude (toEnergy c f) → normAmp (toEnergy c f - x) ≤ ρ →
          (b ≤ normAmp (toEnergy c f)^2 ∧ normAmp (toEnergy c f)^2 ≤ A) →
          ∀ {d}, b*L ≤ d → d ≤ A*L → |L*normAmp (toEnergy c f)^2-d| ≤ d/1000 →
          ∀ j, d/8 ≤ c.mass * r j ∧ c.mass * r j ≤ 8*d →
            NewtonProfileColumn c (Y.A true z) L ((m+m:ℕ):ℝ) M d f
              (newtonCubicSpeed cube Z.window δ j s hL hf) := by
  filter_upwards [newton_profile_active c cube] with j₀ active
  intro W visible ε Ec δ a Z Y hδ ha P hP hc b A D hb hA hD m hm
  obtain ⟨ρ,hρ,profile⟩ := active Y hδ ha hP hc hb hA
    (by norm_num : (0:ℝ) < 1/64) (by norm_num) (m+52) (by omega)
  obtain ⟨B,hB,piece⟩ := newton_cubic_piece Z.scheduled Y.windows hb hA hD hδ hm
  obtain ⟨M,hM,collect⟩ := newton_cubic_sum Z.scheduled hB hD hm
  have hMass : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  refine ⟨ρ,hρ,M,hM,?_⟩
  filter_upwards [profile,piece,collect,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/1024)).eventually_ge_atTop D,
    newton_profile_stage (c := c) hb (by norm_num : (0:ℝ) < 1/256),
    newton_profile_region (N := N) (c := c) (8*A/c.mass)]
    with L expand part sum hD' stage region hL z
  let w := Z.window
  obtain ⟨s,hs⟩ := cubic_active_set w z L
  refine ⟨s,hs,?_⟩
  intro x hx f hf hw hNorm hE close energy d hlo hhi hDrift j hj
  have hL₀ := zero_lt_one.trans_le hL
  have hLabel (k : ℕ) (hk : k ≤ m+m+1) : normAmp (weightAmp (labelWeight k) f) ≤ D :=
    (newton_lower_label hk hf (hw _)).2.trans hNorm
  have hSmall := (hLabel (m+52+49) (by omega)).trans hD'
  have hWeight := hSmall.trans (Real.rpow_le_rpow_of_exponent_le hL
    (by norm_num : (1/1024:ℝ) ≤ 1/4))
  obtain ⟨s',F,G,hs',masks,right⟩ := expand x hx hE close energy hf hw hWeight hlo hhi hDrift z j hj
  have heq : s' = s := Finset.ext fun i => (hs' i).trans (hs i).symm
  subst s'
  have hCap : r j ≤ (8*A/c.mass)*L := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hMass,mul_comm (r j)]
    exact hj.2.trans ((mul_le_mul_of_nonneg_left hhi (by norm_num : (0:ℝ) ≤ 8)).trans_eq (by ring))
  have hStage (i : ℕ) (hi : i ∈ s) : w.J i ≤ L^(1/256:ℝ) := by
    obtain ⟨⟨keep,hR⟩,_⟩ := (region j hCap w z i).mp ((hs i).mp hi)
    exact (stage w z hlo hj.1 keep hR).2.2
  refine ⟨j,hj,?_⟩
  intro J U H X v y hv hy hY
  have hJ := completedSectors.joint_nonnegative c.quantum zero_le_one
  have hCore : v ∈ movingEnergyCore J := by
    refine (Submodule.mem_iInf _).mpr fun k => ?_
    obtain ⟨u,hu,_⟩ := newton_projected_power hJ (Nat.cast_nonneg (α := ℝ) k)
      (Real.rpow_nonneg hL₀.le (1/8:ℝ)) v
    rw [hv] at hu
    exact hu.1
  let v₀ : movingEnergyCore J := ⟨v,hCore⟩
  have hp : (60:ℝ) ≤ ((m+m:ℕ):ℝ) := by exact_mod_cast (show 60 ≤ m+m by omega)
  obtain ⟨u,hu,approx⟩ := right (2*d) le_rfl _ hp v y hv hy hY
  have huv : u = newtonJointToFree completedSectors c v₀ := Subtype.ext hu
  rw [huv] at approx
  let T (i : ℕ) := Y.mask j i (w.datedShell completedSectors (Y.U (2*d)) i
    (U (F i (newtonJointToFree completedSectors c v₀)).val))
  refine sum z s (fun i hi => (hs i).mp hi) hf (hw 0) (hLabel _ (Nat.zero_le _)) d
    (H (newtonColourInput c L f v)) T (fun i => newtonCubicDrift cube w δ j i hL hf)
    hy hY approx ?_
  intro i hi
  obtain ⟨mask,price,tail,_,V,hF,hG⟩ := masks i hi
  have jet := tail hSmall
  unfold T
  rw [hF] at mask price jet ⊢
  rw [hG] at jet
  exact part hL hlo hhi ((hs i).mp hi) (hStage i hi) (Y.masks j i) hf hw hNorm j V
    mask price jet v₀ hv hy hY

end QG.Scalar.Fields
