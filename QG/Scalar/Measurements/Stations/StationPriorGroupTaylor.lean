import QG.Scalar.Measurements.Stations.StationPriorBoundedJets
import QG.Scalar.Measurements.Stations.Pulses.StationPulseTaylor
import QG.Scalar.Measurements.Stations.StationHessianGroups
import QG.Scalar.Measurements.Stations.Readout.StationReturnFrame

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Stations QG.Canonical.StationFlags Set
open QG.Canonical.BH.RegularFlow QG.Scalar.Geometry

set_option autoImplicit false

open Filter QG.Scalar.Geometry.Dirichlet QG.Scalar.Geometry.DifferenceProof
open scoped Topology
open private stationColumn_valid from QG.Scalar.Measurements.Stations.StationHessianGroups

set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 3072

private theorem stationGroupTaylor_sum_hasDerivAt {ι : Type} [Fintype ι] (a : ι → ℝ)
    {f : ℝ → ι → Amp} {v : ι → Amp} {s : ℝ}
    (hf : ∀ᶠ r in 𝓝 s, ∀ j, Amplitude (f r j)) (hv : ∀ j, Amplitude (v j))
    (hd : ∀ j, HasDerivAt (fun r => ampLp (f r j)) (ampLp (v j)) s) :
    HasDerivAt (fun r => ampLp (∑ j, a j • f r j)) (ampLp (∑ j, a j • v j)) s := by
  have h : HasDerivAt (fun r => ∑ j, a j • ampLp (f r j)) (∑ j, a j • ampLp (v j)) s :=
    HasDerivAt.fun_sum fun j _ => (hd j).const_smul (a j)
  rw [(stationAxis_sum v hv a).2]
  apply h.congr_of_eventuallyEq
  filter_upwards [hf] with r hr
  exact (stationAxis_sum (f r) hr a).2

theorem stationPrior_groupTaylor {c : Constants} {x : Realized c} {F : EinsteinFlow c}
    {e : Canonical.Background x} {S : History → Tangent} (hF : QG.Scalar.Integration.PilotBounds F e S) :
    ∃ δ > 0, ∃ K ≥ (1:ℝ), ∀ {χ : Test} {b : ℝ} {H : Harmonics} {P : Prior e χ b H}
      (θ : P.box), xNorm 6 (energyData c (P.z θ.val)) ≤ δ →
    ∀ {w : Field x} {ι : Type} [Fintype ι] (T : OscFrame w ι) (I : Finset ι)
      {L t σ ω m : ℝ}, 0 < L → 0 < σ → 0 ≤ ω → 0 ≤ m →
      (∀ s ∈ Icc (-σ) σ, t+s ∈ Ioo 0 P.time) →
      let g := fun j : AxisIndex ↥I => dilate L⁻¹ (axis T (j.1.val,j.2))
      (∀ j, SmoothEnergy (toEnergy c (g j))) →
      stationSynthesisBound g m →
      (∀ a : AxisIndex ↥I → ℝ, let q := toEnergy c (∑ j, a j • g j)
        ∀ n : ℕ, n ≤ 2 → xNorm n q * xNorm (n+1) q ≤ (m*ω^(n+1))^2 * (∑ j, (a j)^2)) →
      StationPulseTaylor (returnedGroup w S (P.z θ.val) L t T I) σ ω (K*m) := by
  classical
  obtain ⟨δ, hδ, K, hK, hJets⟩ := stationPrior_boundedJets hF
  refine ⟨δ, hδ, K, hK, ?_⟩
  intro χ b H P θ hSize w ι _ T I L t σ ω m hL hσ hω hm hInterior g hgS hgBound hMoment
  let J := Ioo 0 P.time
  let z := P.z θ.val
  let R (s : ℝ) := S [(z,s)]
  let p₀ (s : ℝ) (j : AxisIndex ↥I) := (R s).inverse (g j)
  let p₁ (s : ℝ) (j : AxisIndex ↥I) := stationInverseVelocity F (energyData c z) R s (g j)
  have hg (j : AxisIndex ↥I) : Amplitude (g j) := stationColumn_valid hL T (j.1.val,j.2)
  choose v w₃ hColumns using fun j => hJets θ hSize (g j) (hg j) (hgS j)
  let p₂ (s : ℝ) (j : AxisIndex ↥I) := v j s
  let p₃ (s : ℝ) (j : AxisIndex ↥I) := w₃ j s
  have hColumn (s : ℝ) (hs : s ∈ J) (j : AxisIndex ↥I) :
      (Amplitude (p₀ s j) ∧ Amplitude (p₁ s j) ∧ Amplitude (p₂ s j) ∧ Amplitude (p₃ s j)) ∧
      (HasDerivAt (fun r => ampLp (p₀ r j)) (ampLp (p₁ s j)) s ∧
        HasDerivAt (fun r => ampLp (p₁ r j)) (ampLp (p₂ s j)) s ∧
        HasDerivAt (fun r => ampLp (p₂ r j)) (ampLp (p₃ s j)) s) := by
    obtain ⟨ha, ha₁, ha₂, ha₃, hd, hd₁, hd₂, _⟩ := hColumns j s hs
    exact ⟨⟨ha, ha₁, ha₂, ha₃⟩, ⟨hd, hd₁, hd₂⟩⟩

  have hNear (s : ℝ) (hs : s ∈ J) : ∀ᶠ r in 𝓝 s, r ∈ J := isOpen_Ioo.mem_nhds hs
  have hUnique {f h : ℝ → Amp} {p q : Amp} {s : ℝ} (hs : s ∈ J)
      (he : ∀ r ∈ J, ampLp (f r) = ampLp (h r))
      (hf : HasDerivAt (fun r => ampLp (f r)) (ampLp p) s)
      (hh : HasDerivAt (fun r => ampLp (h r)) (ampLp q) s) :
      ampLp p = ampLp q :=
    hf.unique (hh.congr_of_eventuallyEq ((hNear s hs).mono fun r hr => he r hr))
  have hNorm {f v : Amp} (hf : Amplitude f) (hv : Amplitude v) (he : ampLp f = ampLp v) :
      normAmp f = normAmp v := by
    rw [← ampLp_norm hf, ← ampLp_norm hv, he]

  -- The synthesized columns have the derivatives of the inverse of the synthesized input.
  have hSynthesis (a : AxisIndex ↥I → ℝ) : ∀ s ∈ J,
      normAmp (∑ j, a j • p₀ s j) ≤ (K*m) * Real.sqrt (∑ j, (a j)^2) ∧
      normAmp (∑ j, a j • p₁ s j) ≤ ((K*m)*ω) * Real.sqrt (∑ j, (a j)^2) ∧
      normAmp (∑ j, a j • p₂ s j) ≤ ((K*m)*ω^2) * Real.sqrt (∑ j, (a j)^2) ∧
      normAmp (∑ j, a j • p₃ s j) ≤ ((K*m)*ω^3) * Real.sqrt (∑ j, (a j)^2) := by
    let f := ∑ j, a j • g j
    let q := toEnergy c f
    let f₀ (s : ℝ) := (R s).inverse f
    let f₁ (s : ℝ) := stationInverseVelocity F (energyData c z) R s f
    let sum₀ (s : ℝ) := ∑ j, a j • p₀ s j
    let sum₁ (s : ℝ) := ∑ j, a j • p₁ s j
    let sum₂ (s : ℝ) := ∑ j, a j • p₂ s j
    let sum₃ (s : ℝ) := ∑ j, a j • p₃ s j
    have hf : Amplitude f := (stationAxis_sum g hg a).1
    have hq : SmoothEnergy q := by
      have he : q = ∑ j, a j • toEnergy c (g j) := by
        funext k i
        simp only [q, f, toEnergy, weightedAmp, Finset.sum_apply, Pi.smul_apply,
          Complex.real_smul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [he]
      exact fun n => (coordinates_sum Finset.univ (fun j => x_smul (a j) (hgS j n))).1
    obtain ⟨f₂, f₃, hCombined⟩ := hJets θ hSize f hf hq
    have hSumDeriv (s : ℝ) (hs : s ∈ J) :
        HasDerivAt (fun r => ampLp (sum₀ r)) (ampLp (sum₁ s)) s ∧
        HasDerivAt (fun r => ampLp (sum₁ r)) (ampLp (sum₂ s)) s ∧
        HasDerivAt (fun r => ampLp (sum₂ r)) (ampLp (sum₃ s)) s := by
      exact ⟨stationGroupTaylor_sum_hasDerivAt a
          ((hNear s hs).mono fun r hr j => (hColumn r hr j).1.1)
          (fun j => (hColumn s hs j).1.2.1) (fun j => (hColumn s hs j).2.1),
        stationGroupTaylor_sum_hasDerivAt a
          ((hNear s hs).mono fun r hr j => (hColumn r hr j).1.2.1)
          (fun j => (hColumn s hs j).1.2.2.1) (fun j => (hColumn s hs j).2.2.1),
        stationGroupTaylor_sum_hasDerivAt a
          ((hNear s hs).mono fun r hr j => (hColumn r hr j).1.2.2.1)
          (fun j => (hColumn s hs j).1.2.2.2) (fun j => (hColumn s hs j).2.2.2)⟩
    have he₀ (s : ℝ) (hs : s ∈ J) : ampLp (sum₀ s) = ampLp (f₀ s) :=
      ampLp_congr (stationAxis_sum (p₀ s) (fun j => (hColumn s hs j).1.1) a).1
        (hCombined s hs).1 (mapRealSum (R s).continuous.2 Finset.univ a (fun j _ => hg j)).symm
    have he₁ (s : ℝ) (hs : s ∈ J) : ampLp (sum₁ s) = ampLp (f₁ s) := by
      obtain ⟨_, _, _, _, hf₀, _⟩ := hCombined s hs
      exact hUnique hs he₀ (hSumDeriv s hs).1 hf₀
    have he₂ (s : ℝ) (hs : s ∈ J) : ampLp (sum₂ s) = ampLp (f₂ s) := by
      obtain ⟨_, _, _, _, _, hf₁, _⟩ := hCombined s hs
      exact hUnique hs he₁ (hSumDeriv s hs).2.1 hf₁
    have he₃ (s : ℝ) (hs : s ∈ J) : ampLp (sum₃ s) = ampLp (f₃ s) := by
      obtain ⟨_, _, _, _, _, _, hf₂, _⟩ := hCombined s hs
      exact hUnique hs he₂ (hSumDeriv s hs).2.2 hf₂
    let M := ∑ j, (a j)^2
    have hM : 0 ≤ M := Finset.sum_nonneg fun j _ => sq_nonneg (a j)
    have hBound (n : ℕ) (hn : n ≤ 2) {p : Amp}
        (hp : (normAmp p)^2 ≤ K^2 * (xNorm n q * xNorm (n+1) q)) :
        normAmp p ≤ ((K*m)*ω^(n+1)) * Real.sqrt M := by
      apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0)
        (mul_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans hK) hm) (pow_nonneg hω _))
          (Real.sqrt_nonneg _))
      calc
        _ ≤ K^2 * ((m*ω^(n+1))^2 * M) :=
          hp.trans (mul_le_mul_of_nonneg_left (hMoment a n hn) (sq_nonneg K))
        _ = _ := by
          simp only [mul_pow, Real.sq_sqrt hM]
          ring
    intro s hs
    obtain ⟨hf₀, hf₁, hf₂, hf₃, _, _, _, h₀, h₁, h₂, h₃⟩ := hCombined s hs
    have hn₀ := hNorm (stationAxis_sum (p₀ s) (fun j => (hColumn s hs j).1.1) a).1 hf₀ (he₀ s hs)
    have hn₁ := hNorm (stationAxis_sum (p₁ s) (fun j => (hColumn s hs j).1.2.1) a).1 hf₁ (he₁ s hs)
    have hn₂ := hNorm (stationAxis_sum (p₂ s) (fun j => (hColumn s hs j).1.2.2.1) a).1 hf₂ (he₂ s hs)
    have hn₃ := hNorm (stationAxis_sum (p₃ s) (fun j => (hColumn s hs j).1.2.2.2) a).1 hf₃ (he₃ s hs)
    refine ⟨hn₀.trans_le (h₀.trans ?_), hn₁.trans_le ?_, hn₂.trans_le ?_, hn₃.trans_le ?_⟩
    · exact (mul_le_mul_of_nonneg_left (hgBound a) (zero_le_one.trans hK)).trans_eq (mul_assoc ..).symm
    · simpa only [zero_add, pow_one] using hBound 0 (by decide) h₁
    · exact hBound 1 (by decide) h₂
    · exact hBound 2 (by decide) h₃

  have hShift (s : ℝ) :
      Shift (fun i : ↥I => returnedGroup w S z L t T I s (i,false))
        (fun i : ↥I => returnedGroup w S z L t T I s (i,true)) := by
    simpa only [returnedGroup, add_zero] using stationReturnedGroup_shift S z hL (t+s) T I
  have hTranslate {f : ℝ → RealFrameAmbient} {u : RealFrameAmbient} {s : ℝ}
      (hu : HasDerivAt f u (t+s)) : HasDerivAt (fun r => f (t+r)) u s := by
    simpa only [Function.comp_def, one_smul] using hu.scomp s ((hasDerivAt_id' s).const_add t)
  refine stationPulseTaylor_of_derivatives (returnedGroup w S z L t T I)
    (fun s => p₁ (t+s)) (fun s => p₂ (t+s)) (fun s => p₃ (t+s)) hσ hω
    (mul_nonneg (zero_le_one.trans hK) hm) hShift ?_ ?_ ?_
  · intro s hs j
    exact (hColumn (t+s) (hInterior s hs) j).1.2
  · intro s hs j
    obtain ⟨hd₀, hd₁, hd₂⟩ := (hColumn (t+s) (hInterior s hs) j).2
    exact ⟨hTranslate hd₀, hTranslate hd₁, hTranslate hd₂⟩
  · intro s hs
    exact ⟨fun a => (hSynthesis a (t+s) (hInterior s hs)).1,
      fun a => (hSynthesis a (t+s) (hInterior s hs)).2.1,
      fun a => (hSynthesis a (t+s) (hInterior s hs)).2.2.1,
      fun a => (hSynthesis a (t+s) (hInterior s hs)).2.2.2⟩

end QG.Scalar.Measurements.Stations
