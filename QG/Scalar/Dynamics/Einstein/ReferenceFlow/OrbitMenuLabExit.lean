import QG.Scalar.Dynamics.Radiation.Shares.BroadReach
import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadCompactFlight
import QG.Scalar.Dynamics.Radiation.ThinShells.SharpBroadCompactDilation
import QG.Scalar.Dynamics.Radiation.ThinShells.SharpBroadLabBound
import QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
import QG.Scalar.Fields.Operators.Restart
import QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
import QG.Scalar.Fields.Slices.SliceProbeEnergy

/-! Total boundedness of laboratory exits after adding energy increments. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private dilate_congr_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private toAmp_add from QG.Scalar.Fields.Operators.Restart
open private amplitude_ae from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

universe u

/-- For a bounded laboratory scale, total boundedness of the incident
laboratory readings and unscaled weighted energy increments gives total
boundedness of the laboratory readings of the actual exits. -/
theorem orbit_menu_lab_exit {ι : Type u} (c : Constants) {L : ι → ℝ} {N : ℝ}
    (hLo : ∀ i, 1 ≤ L i) (hHi : ∀ i, L i ≤ N) {x z : ι → Amp}
    (hx : ∀ i, Amplitude (x i)) (hxW : ∀ i, Amplitude (weightAmp (labelWeight 2) (x i)))
    (hz : ∀ i, Amplitude (toAmp c (z i)))
    (hzW : ∀ i, Amplitude (weightAmp (labelWeight 2) (toAmp c (z i))))
    (hEntry : TotallyBounded (range fun i => broadLabRead (L i) (x i)))
    (hIncrement : TotallyBounded (range fun i => ampLp (weightAmp (labelWeight 2) (toAmp c (z i))))) :
    TotallyBounded (range fun i => broadLabRead (L i) (toAmp c (toEnergy c (x i) + z i))) := by
  let W := weightAmp (labelWeight 2)
  let v (i : ι) := toAmp c (z i)
  let entryRead (i : ι) := broadLabRead (L i) (x i)
  let incrementRead (i : ι) := broadLabRead (L i) (v i)
  have hV : TotallyBounded (range incrementRead) := by
    refine (broad_compact_dilation (broad_compact_smul hIncrement N) N).subset ?_
    rintro _ ⟨i, rfl⟩
    have hW : W (L i • v i) = L i • W (v i) := weightAmp_real_smul _ _ _
    have hScaledW : Amplitude (W (L i • v i)) := by
      rw [hW]
      exact line_valid (hzW i) (L i)
    refine ⟨L i, ⟨hLo i, hHi i⟩, L i • v i, line_valid (hz i) (L i), hScaledW, ?_, rfl⟩
    have hL : L i ∈ Icc (-N) N :=
      abs_le.mp ((abs_of_nonneg (zero_le_one.trans (hLo i))).trans_le (hHi i))
    exact ⟨L i, hL, W (v i), hzW i, mem_range_self i, congrArg ampLp hW.symm⟩
  have hExit (i : ι) : broadLabRead (L i) (toAmp c (toEnergy c (x i) + z i)) = entryRead i + incrementRead i := by
    have hSumW : Amplitude (W (x i + v i)) := by
      have hAdd : W (x i + v i) = W (x i) + W (v i) := funext fun k => smul_add _ _ _
      rw [hAdd]
      exact amplitude_add (hxW i) (hzW i)
    have hScaled : Amplitude (W (L i • (x i + v i))) := by
      rw [show W (L i • (x i + v i)) = L i • W (x i + v i) from weightAmp_real_smul _ _ _]
      exact line_valid hSumW (L i)
    obtain ⟨_, _, hMap⟩ := broad_weight_dilate (hLo i) 2
    have hLab := (hMap (line_valid (amplitude_add (hx i) (hz i)) (L i)) hScaled).1
    have hEq : toAmp c (toEnergy c (x i) + z i) =ᵐ[volume] x i + v i := by
      rw [toAmp_add]
      exact (toAmp_toEnergy c (x i)).mono fun k hk => by simp only [Pi.add_apply, hk, v]
    have hEqScaled : L i • toAmp c (toEnergy c (x i) + z i) =ᵐ[volume]
        L i • (x i + v i) := hEq.mono fun k hk => by simp only [Pi.smul_apply, hk]
    have hEqLab : W (dilate (L i) (L i • toAmp c (toEnergy c (x i) + z i))) =ᵐ[volume]
        W (dilate (L i) (L i • (x i + v i))) :=
      (dilate_congr_amp (zero_lt_one.trans_le (hLo i)) hEqScaled).mono
        (fun k hk => by simp only [W, weightAmp, hk])
    calc
      _ = broadLabRead (L i) (x i + v i) := ampLp_congr (amplitude_ae hLab hEqLab.symm) hLab hEqLab
      _ = entryRead i + incrementRead i := by
        simpa only [entryRead, incrementRead, broadLabRead, one_smul] using
          broad_lab_sum (hLo i) (hx i) (hz i) (hxW i) (hzW i) 1
  let add : RealFrameAmbient × RealFrameAmbient → RealFrameAmbient := fun p => p.1 + p.2
  have hK : IsCompact (closure (range entryRead) ×ˢ closure (range incrementRead)) :=
    (hEntry.closure.isCompact_of_isClosed isClosed_closure).prod
      (hV.closure.isCompact_of_isClosed isClosed_closure)
  refine ((hK.image (continuous_fst.add continuous_snd : Continuous add)).totallyBounded).subset ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨(entryRead i, incrementRead i), ⟨subset_closure (mem_range_self i), subset_closure (mem_range_self i)⟩, (hExit i).symm⟩

end QG.Scalar.Dynamics.Einstein
