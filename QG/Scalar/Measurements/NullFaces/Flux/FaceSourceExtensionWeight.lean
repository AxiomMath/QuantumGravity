import QG.Scalar.Measurements.NullFaces.Flux.FaceSourceExtensionHalf

/-! Closedness of the physical multiplier and extension of the two energy bounds. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff Topology NNReal ENNReal

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical.Null QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b : ℝ} {z : Label} {D : Diamond e b z} {positive : Bool}

open QG.Boson QG.Scalar.Fields
open scoped InnerProductSpace

variable {B C : ℝ} {F G : Profile} {ι : Type} {r : ι → Profile} {y : ι → Amp}

open private amplitude_congr from QG.Scalar.Geometry.Flow.Composition

/-- The multiplication graph is closed for convergence of the actual
screened representatives in Lebesgue momentum space. -/
theorem faceWeight_closed {g : ℕ → Amp} {f : Amp} (W : Space3 → ℝ)
    (hg : ∀ n, Amplitude (g n)) (hf : Amplitude f)
    (hw : ∀ n, Amplitude (weightedAmp (g n) W))
    (ht : Tendsto (fun n => ampLp (g n)) atTop (𝓝 (ampLp f)))
    {u : RealFrameAmbient} (hu : Tendsto (fun n => ampLp (weightedAmp (g n) W)) atTop (𝓝 u)) :
    Amplitude (weightedAmp f W) ∧ ampLp (weightedAmp f W) = u := by
  obtain ⟨i,hi,hi'⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  obtain ⟨j,hj,hj'⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hu.comp hi.tendsto_atTop)).exists_seq_tendsto_ae
  have hs : u ∈ screenSpace :=
    screen_closed.mem_of_tendsto hu (Eventually.of_forall fun n => ampLp_mem_screenSpace (hw n))
  let v : screenSpace := ⟨u,hs⟩
  have he : weightedAmp f W =ᵐ[volume] frameRep u := by
    filter_upwards [hi',hj',frameRep_ampLp hf,ae_all_iff.mpr fun n => frameRep_ampLp (hg n),
      ae_all_iff.mpr fun n => frameRep_ampLp (hw n)] with k hk hk' hf' hg' hw'
    have h := (hk.comp hj.tendsto_atTop).const_smul (W k)
    have hx : W k • ampLp f k = u k := by
      apply tendsto_nhds_unique_of_eventuallyEq h hk'
      apply Eventually.of_forall
      intro n
      change W k • ampLp (g (i (j n))) k = ampLp (weightedAmp (g (i (j n))) W) k
      apply PiLp.ext
      intro l
      change (W k • frameRep (ampLp (g (i (j n)))) k) l =
        frameRep (ampLp (weightedAmp (g (i (j n))) W)) k l
      rw [hg',hw']
      rfl
    change W k • f k = WithLp.ofLp (u k)
    rw [← hf',← hx]
    rfl
  have hvalid : Amplitude (weightedAmp f W) := amplitude_congr he.symm (screen_valid v)
  exact ⟨hvalid,(ampLp_congr hvalid (screen_valid v) he).trans (screen_rep v)⟩

def faceWeight (b : ℝ) (f : Amp) := weightedAmp f (fun k => Real.sqrt (b*‖k‖))

/-- Extension requires the upper inequality on source differences and
both bounds on the source reads. The dimensionless factor is the original b. -/
theorem faceWeight_extension (hb : 0 < B) (hb' : 0 < b) (hC : 0 < C)
    (hr : ∀ i, energyDomain positive B (r i)) (hy : ∀ i, Amplitude (y i))
    (hw : ∀ i, Amplitude (faceWeight b (y i)))
    (hupper : ∀ i j, ‖ampLp (faceWeight b (y i)) - ampLp (faceWeight b (y j))‖ ^ 2 ≤
      C * (b * (energyForm positive B (r i-r j)).toReal))
    (hbound : ∀ i, let d := b * (energyForm positive B (r i)).toReal
      d / C ≤ normAmp (faceWeight b (y i)) ^ 2 ∧ normAmp (faceWeight b (y i)) ^ 2 ≤ C * d)
    (hF : energyDomain positive B F) {f : Amp} (hf : Amplitude f)
    (i : ℕ → ι) (hi : Tendsto (fun n => faceEnergy (hr (i n))) atTop (𝓝 (faceEnergy hF)))
    (ht : Tendsto (fun n => ampLp (y (i n))) atTop (𝓝 (ampLp f))) :
    let d := b * (energyForm positive B F).toReal
    Amplitude (faceWeight b f) ∧
      d / C ≤ normAmp (faceWeight b f) ^ 2 ∧ normAmp (faceWeight b f) ^ 2 ≤ C * d := by
  have hc (m n : ℕ) : dist (ampLp (faceWeight b (y (i m)))) (ampLp (faceWeight b (y (i n)))) ≤
      Real.sqrt (C*b) * dist (faceEnergy (hr (i m))) (faceEnergy (hr (i n))) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),faceEnergy_dist_sq hb,dist_eq_norm,mul_assoc]
    exact hupper _ _
  obtain ⟨u,hu⟩ := faceLimit_of_dist hi (by positivity) hc
  obtain ⟨hwf,he⟩ := faceWeight_closed (fun k => Real.sqrt (b*‖k‖))
    (fun n => hy (i n)) hf (fun n => hw (i n)) ht hu
  change Amplitude (faceWeight b f) at hwf
  change ampLp (faceWeight b f) = u at he
  intro d
  have hd : Tendsto (fun n => b * (energyForm positive B (r (i n))).toReal) atTop (𝓝 d) := by
    simpa only [d,faceEnergy_norm_sq] using (hi.norm.pow 2).const_mul b
  have hz : Tendsto (fun n => normAmp (faceWeight b (y (i n))) ^ 2) atTop
      (𝓝 (normAmp (faceWeight b f) ^ 2)) := by
    rw [← ampLp_norm hwf,he]
    simpa only [ampLp_norm (hw _)] using hu.norm.pow 2
  exact ⟨hwf,le_of_tendsto_of_tendsto' (hd.div_const C) hz (fun n => (hbound (i n)).1),
    le_of_tendsto_of_tendsto' hz (hd.const_mul C) (fun n => (hbound (i n)).2)⟩

end QG.Scalar.Measurements.Stations
