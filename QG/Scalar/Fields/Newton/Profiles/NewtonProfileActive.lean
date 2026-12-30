import QG.Scalar.Fields.Newton.Profiles.NewtonProfileRegion
import QG.Scalar.Fields.Newton.Profiles.NewtonProfileJoint

/-! The physical Newton generator on a compact nonzero family.
Only the affine occupation profile remains in the finite sum. -/

noncomputable section

open Filter Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering Canonical.RadialDelay QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredNearby
open Scattering.RadialRegistration (base)
open QG.Scalar.Laboratory (newtonColourInput newtonColourBand NewtonWeight)
open private weightAmp_budget labelWeight_nonneg labelWeight_mono
  from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

/-- The same finite set works at every meeting dyad. On it the
logarithmic factor is constant, and so is the affine factor beyond
the second threshold. The incident graph of order sixty pays for
removing the number projection before each actual dated shell. -/
theorem newton_profile_active {N : ℕ} (c : Constants) (cube : WickVertexCubeFamily N) :
    ∀ᶠ j₀ : ℕ in atTop, ∀ {W : Windows} {visible : ℕ} {ε Ec δ a : ℝ}
      {Z : Choice c cube 25 ε j₀ W} (Y : NewtonRows Z visible Ec δ a),
      0 < δ → 0 < a → ∀ {P : Set Amp}, (∀ p ∈ P, Amplitude p ∧ 0 < normAmp p) →
      IsCompact (ampLp '' P) → ∀ {b A η : ℝ}, 0 < b → 0 < A → 0 < η → η ≤ 1/4 →
      ∀ m : ℕ, 16 ≤ m →
      ∃ ρ > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ p ∈ P, ∀ {f : Amp},
        Amplitude (toEnergy c f) → normAmp (toEnergy c f - p) ≤ ρ →
        (b ≤ normAmp (toEnergy c f)^2 ∧ normAmp (toEnergy c f)^2 ≤ A) →
        Amplitude f → (∀ k, Amplitude (weightAmp (labelWeight k) f)) →
        normAmp (weightAmp (labelWeight (m+49)) f) ≤ L^(1/4:ℝ) →
        ∀ {d : ℝ}, b*L ≤ d → d ≤ A*L → |L*normAmp (toEnergy c f)^2-d| ≤ d/1000 →
        ∀ (z : Bool) (j : ℕ), d/8 ≤ c.mass * r j ∧ c.mass * r j ≤ 8*d →
        let w := Z.window
        let E := (completedSectors.fock c.hbar).energy
        let J := completedSectors.jointEnergy c.hbar 1
        let U := (completedSectors.displacement (L • f)).trans (completedSectors.scaling L)
        let X : Op completedHilbert := (base c).F.energy.P (newtonColourBand d 10)
        ∃ (s : Finset ℕ) (F G : ℕ → Module.End ℂ (movingEnergyCore E)),
          (∀ i, i ∈ s ↔ newtonProfileRegion w z L i) ∧
          (∀ i ∈ s,
            (∀ v : movingEnergyCore E,
              ‖Y.mask j i (U v.1) - U (F i v).1‖ ≤ 5*(L^8)⁻¹ * ‖movingCorePower E 46 v‖) ∧
            (∀ k ≤ m, movingCoreBound (F i) k (k+44) (L^η)) ∧
            (normAmp (weightAmp (labelWeight (m+49)) f) ≤ L^(1/1024:ℝ) →
              ∀ k ≤ m, movingCoreBound (F i-G i) k (k+44) (L^(-3+1/64:ℝ))) ∧
            let l := w.J i
            let t := l^32 / r (w.d+i)
            let ψ := newtonColourAffineFactor δ l
            let y := newtonProfileCentre c L (r j) t f
            (L*l^34 ≤ r (w.d+i) → F i = 1 ∧ G i = 1) ∧
            ∃ V : NewtonProfileInsertion completedSectors c L (r j) t f,
              F i = newtonProfilePolynomial ψ y 11
                (((L⁻¹ : ℝ) : ℂ) • V.linear + ((L⁻¹ : ℝ) : ℂ)^2 • V.additive) ∧
              G i = newtonProfileConstantCoefficient E ψ y +
                ((L⁻¹ : ℝ) : ℂ) • newtonProfileLinearCoefficient ψ y V.linear +
                ((L⁻¹ : ℝ) : ℂ)^2 • newtonProfileQuadraticCoefficient ψ y V.additive V.linear) ∧
          ∀ D ≥ 2*d, ∀ q ≥ (60:ℝ), ∀ v y,
            J.P (Iic (L^(1/8:ℝ))) v = v → Graph (J.power q) v y → ‖y‖ ≤ L^(1/4:ℝ) →
            ∃ u : movingEnergyCore E, u.1 = v ∧
              ‖X (Y.A true z ⌈L^4⌉₊ j (newtonColourInput c L f v) -
                ∑ i ∈ s, Y.mask j i (w.datedShell completedSectors (Y.U D) i (U (F i u).1)))‖ ≤
                L^(-17/16:ℝ) := by
  obtain ⟨hρ₀,hρ₁⟩ := profile_edges c
  filter_upwards [newton_profile_projected c cube,
    newton_profile_unclip cube c (ramp c) (profile_spec c).1 hρ₀ hρ₁] with j₀ expand unclip
  intro W visible ε Ec δ a Z Y hδ ha P hP hK b A η hb hA hη hη' m hm
  have hMass : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  let C := 8*A/c.mass
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨ρ,hρ,proj⟩ := expand Y hδ ha hP hK hb hA hη m
  obtain ⟨σ,hσ,plateaux⟩ := newton_profile_plateaux Z.scheduled hP hK hδ ha hA hC
  refine ⟨min ρ σ,lt_min hρ hσ,?_⟩
  filter_upwards [proj, plateaux, unclip Z.scheduled Z.start Y.windows,
    newton_profile_stage (c := c) hb hη, newton_profile_region (N := N) (c := c) C,
    newton_profile_region_sum (N := N) c, newton_profile_pair_joint c, eventually_ge_atTop (1:ℝ)]
    with L hProj hPlat hUnclip stage region sum joint hL
  intro p hp f hfE hClose hEnergy hf hfW hWeight d hd hD hNear z j hj w E J U X
  have hL₀ := zero_lt_one.trans_le hL
  have hd₀ := (mul_pos hb hL₀).trans_le hd
  have hB : 0 < r j := by unfold r; positivity
  have hCap : r j ≤ C*L := by
    rw [show C*L = 8*(A*L)/c.mass by unfold C; ring, le_div_iff₀ hMass, mul_comm (r j)]
    exact hj.2.trans (mul_le_mul_of_nonneg_left hD (by norm_num))
  obtain ⟨I,F,G,hI,hF,hError⟩ := hProj p hp hfE (le_min_iff.mp hClose).1 hEnergy hf hfW
    hWeight hd hNear z j hj.1
  let s := I.filter (fun i => L*(w.J i)^32 ≤ r (w.d+i))
  have hs (i : ℕ) : i ∈ s ↔ newtonProfileRegion w z L i := by
    rw [region j hCap w z i, Finset.mem_filter, hI]
  have hi' {i : ℕ} (hi : i ∈ s) : i ∈ I := (Finset.mem_filter.mp hi).1
  have flat := hPlat p hp hfE (le_min_iff.mp hClose).2 hf hEnergy.2 hB hCap
  have large (i : ℕ) (hi : i ∈ I) : L^(3/5:ℝ) ≤ r (w.d+i) :=
    (stage w z hd hj.1 ((hI i).mp hi).1 ((hI i).mp hi).2).1
  refine ⟨s,F,G,hs,?_,?_⟩
  · intro i hi
    obtain ⟨err,price,jet,T,V,hFi,hGi⟩ := hF i (hi' hi)
    refine ⟨err,price,jet,?_⟩
    dsimp only
    obtain ⟨_,logOne,affOne⟩ := flat i (large i (hi' hi))
    have hχ := logOne ((hs i).mp hi).2.1
    refine ⟨fun h => ⟨hFi.trans (newton_profile_pair_one hχ (affOne h)),
      hGi.trans (newton_profile_pair_jet_one hχ (affOne h))⟩, V, ?_,
      hGi.trans (newton_profile_pair_jet_affine hχ)⟩
    exact hFi.trans (newton_profile_pair_affine hχ)
  intro D hCeil q hq v y hv hy hY
  obtain ⟨u,rfl,h46,v₁₆,h₁₆,hn⟩ := newton_profile_incident c hL₀
    ((by norm_num : (46:ℝ) ≤ 60).trans hq) hv hy
  have h60 : ‖movingCorePower E 60 u‖ ≤ L^(1/4:ℝ) := by
    obtain ⟨x,hx,hx'⟩ := NewtonWeight.joint.free (c := c) (S := completedSectors)
      (by norm_num : (0:ℝ) ≤ 60) (powerMono (completedSectors.joint_nonnegative c.quantum zero_le_one)
        hq hy)
    have hg : Graph (E.power 60) u.1 (movingCorePower E 60 u) := by
      simpa only [Nat.cast_ofNat] using movingCorePower_graph E 60 u
    rw [graphUnique hg hx]
    exact hx'.trans hY
  have h17 : normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4:ℝ) := by
    have h := (weightAmp_budget hf (LabelBounds.measurable_labelWeight 17) (hfW (m+49))
      zero_le_one fun k => by
        rw [abs_of_nonneg (labelWeight_nonneg _ _), abs_of_nonneg (labelWeight_nonneg _ _),
          one_mul]
        exact labelWeight_mono (by omega : 17 ≤ m+49) k).2
    exact h.trans ((one_mul _).trans_le hWeight)
  let T := w.datedShell completedSectors (Y.U D)
  let Q : Op completedHilbert := (base c).F.number.P (Iic (⌈L^4⌉₊:ℝ))
  refine ⟨u,rfl,sum w z s (fun i hi => (hs i).mp hi) (Y.masks j) T
    (fun i => U (F i u).1) ?_ d _ ?_⟩
  · intro i hi
    obtain ⟨_,price,_,T',V,hFi,_⟩ := hF i (hi' hi)
    have h16 := movingCoreBound_mono (Real.rpow_le_rpow_of_exponent_le hL hη') (price 16 hm)
    rw [hFi] at h16 ⊢
    have hJ := joint _ _ _ hf hfW T' V _ _ _ _ _ h16 u hv h60
    exact hUnclip D ((show 0 ≤ 2*d by positivity).trans hCeil) hf hfW h17 hJ i
  · have hEq : (∑ i ∈ s, Y.mask j i (T i (Q (U (F i u).1)))) =
        ∑ i ∈ I, Y.mask j i (T i (Q (U (F i u).1))) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro i hi hout
      have hlt : r (w.d+i) < L*(w.J i)^32 :=
        lt_of_not_ge (fun h => hout (Finset.mem_filter.mpr ⟨hi,h⟩))
      obtain ⟨_,_,_,_,_,hFi,_⟩ := hF i hi
      have hzero : F i = 0 := hFi.trans (newton_profile_pair_zero ((flat i (large i hi)).1 hlt.le))
      simp only [hzero, LinearMap.zero_apply, Submodule.coe_zero, map_zero]
    rw [hEq]
    exact hError D hCeil u (h46.trans hY) ⟨v₁₆,h₁₆,hn.trans hY⟩

end QG.Scalar.Fields
