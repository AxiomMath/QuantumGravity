import QG.Scalar.Dynamics.Radiation.Profiles.BroadTaylorRow

/-! Ordered coefficient and Taylor error bounds on the enlarged radius.
The polynomial and the triple product share the same exact contractions. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

open Scattering

variable {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {i : ℕ} {L : ℝ} {hL : 1 ≤ L} {f : Amp} {hf : Amplitude f}

set_option quotPrecheck false in
local notation "EnergyCore" => movingEnergyCore (completedSectors.fock c.hbar).energy

private theorem broad_taylor_bound {H : Hilbert} {E : Spectrum H}
    (e : movingEnergyCore E ≃ₗ[ℂ] movingEnergyCore E)
    (P F Y : Module.End ℂ (movingEnergyCore E)) (m : ℕ) {A D ε : ℝ}
    (hA : 0 ≤ A) (hD : 0 ≤ D) :
    let G := e.conjAlgEquiv ℂ
    movingCoreBound (G P) m (m+44) A →
    movingCoreBound (G F) (m+44) (m+47) D →
    movingCoreBound (G P) (m+47) (m+91) A →
    movingCoreBound (G (P*F*P-Y)) m (m+91) ε →
    movingCoreBound (G Y) m (m+91) (A*(D*A)+ε) := by
  intro G left mid right hErr
  have h := movingCoreBound_mul hA left (movingCoreBound_mul hD mid right)
  rw [map_sub,map_mul,map_mul,mul_assoc] at hErr
  intro v
  have hV := hErr v
  simp only [LinearMap.sub_apply,map_sub] at hV
  rw [add_mul]
  exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add (h v) hV)

/-- The right profile error, the weighted polynomial, the translated
middle times the right polynomial, the ordered error and the Taylor column. -/
theorem broad_taylor_graph (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a) (p : ℕ) (M : ℕ → ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (hL : 1 ≤ L) {R : ℝ}, 1 ≤ R → R ≤ L^(41/100:ℝ) →
      ∀ i, L^(98/100:ℝ) ≤ idealColourCutRadius w i →
        idealColourCutRadius w i ≤ L^(102/100:ℝ) →
      ∀ (B : ℝ) {y : Amp}, SmoothEnergy y → (∀ m ≤ p+95, xNorm m y ≤ M m) →
      ∀ hf : Amplitude (toAmp c y), normAmp (toAmp c y) ≤ L^(1/20000:ℝ) →
      ∀ {Y}, BroadTaylorRow C w i δ a B hL hf Y →
        let s := idealColourCutRadius w i
        let X := max R (L/s)
        let S := completedSectors
        let E := (S.fock c.hbar).energy
        let f := toAmp c y
        let U := (S.displacement (L • f)).trans (S.scaling L)
        let H := newtonGlobalSmooth c δ a B s (w.J i)
        let A := L^(1/1000:ℝ)
        let ε := L^(-933/1000:ℝ)*R^(3/2:ℝ)
        ∃ (hX : 1 ≤ X) (T Q P : Module.End ℂ (movingEnergyCore E)),
          BroadContractions C w i hL hf T Q ∧
          let e := broadCoreScale c hX
          let G := e.conjAlgEquiv ℂ
          let F := broadContracted L (newtonCubicScalar C w i L f/L^2) (newtonCubicLine c L T) Q
          (∀ v : movingEnergyCore E, ‖H (U v.1) - U (P v).1‖ ≤
            L^(-9:ℝ)*‖movingCorePower E 46 (e v)‖) ∧
          ∀ m ≤ p, movingCoreBound (G P) m (m+44) A ∧
            movingCoreBound (G (F*P)) m (m+47) (3*L^2*A*A) ∧
            movingCoreBound (G (P*F*P-Y)) m (m+91) ε ∧
            movingCoreBound (G Y) m (m+91) (A*(3*L^2*A*A)+ε) := by
  filter_upwards [broad_sandwich_rate,
    broad_profile_spectral c hδ ha (by norm_num : (0:ℝ) < 1/1000) (p+47) M,
    (eventually_all_finset (Finset.range (p+45))).mpr
      (fun k _ => broad_contraction_prices C w k (M (k+1)))] with L rates spectral price
  intro hL R hR hRange i hs hs' B y hy hM hf hSize Y hY s X S E f U H A ε
  obtain ⟨hX,hRangeX,hRatio,hWidth,hκ,hl,hA,hJet,hNorm,_⟩ := rates.2 hR hRange hs
  let κ := L^(11/1000:ℝ)*X^(1/2:ℝ)
  let e := broadCoreScale c hX
  let G := e.conjAlgEquiv ℂ
  let j := w.J i
  let χ := newtonColourLogFactor δ a j
  let ψ := newtonColourAffineFactor δ j
  let x := newtonProfileCentre c L B (1/s) f
  let z := newtonProfileCentre c L B (j^32/s) f
  let φ := χ x*ψ z
  let α := newtonCubicScalar C w i L f/L^2
  have hφ : |φ| ≤ 1 := by
    unfold φ
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (newtonColourAffineFactor_abs_le_one δ j z)).trans
      (newtonColourLogFactor_abs_le_one δ a j x)
  obtain ⟨T,Q,hC,V₁,V₂,hY⟩ := hY
  let W := newtonCubicLine c L T
  let F := broadContracted L α W Q
  let P := newtonProfilePair χ ψ x z L⁻¹ V₁.additive V₁.linear V₂.additive V₂.linear
  let J₁ := broadProfileFirst χ ψ x z V₁.linear V₂.linear
  let J₂ := broadProfileSecond χ ψ x z V₁.additive V₁.linear V₂.additive V₂.linear
  have hPair := spectral hs hs' (w.stage i).1 (w.stage i).2 hX hRangeX B hy
    (fun m hm => hM m (by omega)) hf V₁ V₂
  dsimp only at hPair
  rw [broad_profile_jet] at hPair
  have hE : E.nonnegative := (S.energyScale c.quantum).nonnegative
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hκ₀ : 0 < κ := zero_lt_one.trans_le hκ
  have hPrice (k : ℕ) (hk : k ≤ p+44) := price k (Finset.mem_range.mpr (by omega))
    hL hX hRatio i hWidth hs' hy (hM (k+1) (by omega)) hf hSize hC
  refine ⟨hX,T,Q,P,hC,hPair.1,?_⟩
  intro m hm
  obtain ⟨hα,hW,hQ⟩ := hPrice (m+44) (by omega)
  have hErr : movingCoreBound (G (P*F*P-Y)) m (m+91) ε := by
    rw [hY]
    exact movingCoreBound_mono hNorm (broad_ordered_sandwich hE m e P J₁ J₂ W Q hκ₀ hl hA
      hφ hα hJet (fun k hk => hPair.2 k (by omega)) hW hQ)
  have hP (k : ℕ) (hk : k ≤ p+47) : movingCoreBound (G P) k (k+44) A :=
    (hPair.2 k hk).1
  have hF (k : ℕ) (hk : k ≤ p+44) : movingCoreBound (G F) k (k+3) (3*L^2*A) :=
    broad_contracted_bound hE k e W Q hκ₀ hl hA hα
      (hPrice k hk).2.1 (hPrice k hk).2.2
  have hD : 0 ≤ 3*L^2*A := by positivity
  refine ⟨hP m (by omega),?_,hErr,?_⟩
  · change movingCoreBound (G (F*P)) _ _ _
    rw [map_mul]
    exact movingCoreBound_mul hD (hF m (by omega)) (hP (m+3) (by omega))
  · exact broad_taylor_bound e P F Y m hA₀ hD (hP m (by omega))
      (hF (m+44) (by omega)) (hP (m+47) (by omega)) hErr

end QG.Scalar.Dynamics.Radiation
