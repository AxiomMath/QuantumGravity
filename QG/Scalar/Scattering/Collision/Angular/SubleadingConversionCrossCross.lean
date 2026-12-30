import QG.Scalar.Scattering.Collision.Angular.SubleadingConversionBase

/-! Exact polynomial rows for the CrossCross entry. -/
namespace QG.Scalar.Scattering.SubleadingConversionPolynomial.CrossCross
open ScalarModel MixedRestBornJet MixedRestBornPolynomial
open SubleadingConversionJet (seed value_eq_reduced)
set_option maxRecDepth 30000
set_option maxHeartbeats 0
private def g0 := tensor #[  #[(coeff [-1]), 0, 0, 0, 0, (coeff [1]), 0, 0, 0, 0, (coeff [1]), 0, 0, 0, 0, (coeff [1])],
  #[0, 0, 0, 0, 0, 0, (coeff [1]), 0, 0, (coeff [1])],
  #[0, 0, 0, 0, 0, 0, (coeff [1]), 0, 0, (coeff [1])],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[]
]
private def h0 := tensor #[  #[(coeff [-1]), 0, 0, 0, 0, (coeff [1]), 0, 0, 0, 0, (coeff [1]), 0, 0, 0, 0, (coeff [1])],
  #[0, 0, 0, 0, 0, 0, (coeff [-1]), 0, 0, (coeff [-1])],
  #[0, 0, 0, 0, 0, 0, (coeff [-1]), 0, 0, (coeff [-1])],
  #[0, 0, 0, 0, 0, (coeff [2]), 0, 0, 0, 0, (coeff [2])],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[]
]
private def det0 := scalar #[  #[(coeff [-1])],
  #[],
  #[],
  #[(coeff [2])],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[]
]
private def vol0 := scalar #[  #[(coeff [1])],
  #[],
  #[],
  #[(coeff [-1])],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[]
]
private def Gamma0 := conn #[  #[],
  #[0, 0, 0, 0, 0, 0, (coeff [(mkRat (-1) 2), 0, (mkRat (-1) 2)]), 0, 0, (coeff [(mkRat (-1) 2), 0, (mkRat (-1) 2)]), 0, 0, 0, 0, 0, 0, 0, 0, (coeff [(mkRat (-1) 2), 0, (mkRat (-1) 2)]), 0, 0, 0, 0, 0, (coeff [(mkRat (-1) 2), 0, (mkRat (-1) 2)]), 0, 0, (coeff [(mkRat (1) 2), 0, (mkRat (1) 2)]), 0, 0, (coeff [(mkRat (1) 2), 0, (mkRat (1) 2)]), 0, 0, (coeff [(mkRat (-1) 2), 0, (mkRat (-1) 2)]), 0, 0, (coeff [(mkRat (-1) 2), 0, (mkRat (-1) 2)]), 0, 0, (coeff [(mkRat (1) 2), 0, (mkRat (1) 2)]), 0, 0, 0, 0, 0, (coeff [(mkRat (1) 2), 0, (mkRat (1) 2)]), 0, 0, 0, 0, 0, 0, 0, 0, (coeff [(mkRat (-1) 2), 0, (mkRat (-1) 2)]), 0, 0, (coeff [(mkRat (-1) 2), 0, (mkRat (-1) 2)])],
  #[0, 0, 0, 0, 0, 0, (coeff [(mkRat (-1) 2), 0, (mkRat (-1) 2)]), 0, 0, (coeff [(mkRat (-1) 2), 0, (mkRat (-1) 2)]), 0, 0, 0, 0, 0, 0, 0, 0, (coeff [(mkRat (-1) 2), 0, (mkRat (-1) 2)]), 0, 0, 0, 0, 0, (coeff [(mkRat (-1) 2), 0, (mkRat (-1) 2)]), 0, 0, (coeff [(mkRat (-1) 2), 0, (mkRat (-1) 2)]), 0, 0, (coeff [(mkRat (-1) 2), 0, (mkRat (-1) 2)]), 0, 0, (coeff [(mkRat (-1) 2), 0, (mkRat (-1) 2)]), 0, 0, (coeff [(mkRat (-1) 2), 0, (mkRat (-1) 2)]), 0, 0, (coeff [(mkRat (-1) 2), 0, (mkRat (-1) 2)]), 0, 0, 0, 0, 0, (coeff [(mkRat (-1) 2), 0, (mkRat (-1) 2)]), 0, 0, 0, 0, 0, 0, 0, 0, (coeff [(mkRat (1) 2), 0, (mkRat (1) 2)]), 0, 0, (coeff [(mkRat (1) 2), 0, (mkRat (1) 2)])],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (coeff [1, 0, 1]), 0, 0, (coeff [1, 0, 1]), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (coeff [1, 0, 1]), 0, 0, 0, 0, 0, (coeff [1, 0, 1])],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[]
]
private def R0 := tensor #[  #[],
  #[],
  #[],
  #[(coeff [-3, 0, -6, 0, -3]), 0, 0, 0, 0, (coeff [2, 0, 4, 0, 2]), 0, 0, 0, 0, (coeff [2, 0, 4, 0, 2]), 0, 0, 0, 0, (coeff [-1, 0, -2, 0, -1])],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[]
]
private def T0 := tensor #[  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[(coeff [-2, 0, -4, 0, -2]), 0, 0, 0, 0, (coeff [0, 0, 8]), 0, (coeff [0, 4, 0, -4]), 0, 0, 0, 0, 0, (coeff [0, 4, 0, -4]), 0, (coeff [2, 0, -4, 0, 2])],
  #[],
  #[],
  #[]
]
private theorem g0_eq : g0 = jetMetric 1 (seed false false) :=
  tensor_eq (all_masks (show masks.all (checkTensor (g0) (jetMetric 1 (seed false false))) = true by
    decide +kernel))
private theorem h0_check : h0 = inverseStep g0 h0 :=
  tensor_eq (all_masks (show masks.all (checkTensor (h0) (inverseStep g0 h0)) = true by
    decide +kernel))
private theorem det0_eq : det0 = metricDeterminantJet g0 :=
  scalar_eq (all_masks (show masks.all (checkScalar (det0) (metricDeterminantJet g0)) = true by
    decide +kernel))
private theorem vol0_check : vol0 = volumeStep det0 vol0 :=
  scalar_eq (all_masks (show masks.all (checkScalar (vol0) (volumeStep det0 vol0)) = true by
    decide +kernel))
private theorem Gamma0_eq : Gamma0 = jetChristoffel half d g0 h0 := by
  apply conn_eq
  have h : masks.all (fun m => MixedRestBornJet.slots.all
      (checkConn (Gamma0) (jetChristoffel half d g0 h0) m)) = true := by decide +kernel
  intro m hm a
  exact List.all_eq_true.mp (all_masks h m hm) a (List.mem_toFinset.mp
    (MixedRestBornJet.slots_toFinset ▸ Finset.mem_univ a))
private theorem R0_eq : R0 = fun A => (-1 : C) • jetRicci d Gamma0 A :=
  tensor_eq (all_masks (show masks.all (checkTensor (R0) (fun A => (-1 : C) • jetRicci d Gamma0 A)) = true by
    decide +kernel))
private theorem T0_eq : T0 = fun A => (-1 : C) • jetGradProduct d (fun B => (seed false false B).2) A :=
  tensor_eq (all_masks (show masks.all (checkTensor (T0) (fun A => (-1 : C) • jetGradProduct d (fun B => (seed false false B).2) A)) = true by
    decide +kernel))
private def traceR := scalar #[  #[],
  #[],
  #[],
  #[(coeff [3, 0, 6, 0, 3])],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[]
]
private def traceT := scalar #[  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[(coeff [2, 0, 4, 0, 2])],
  #[],
  #[],
  #[(coeff [0, 0, 8])]
]
private def source := tensor #[  #[],
  #[],
  #[],
  #[0, 0, 0, 0, 0, (coeff [2, 0, 4, 0, 2]), 0, 0, 0, 0, (coeff [2, 0, 4, 0, 2]), 0, 0, 0, 0, (coeff [8, 0, 16, 0, 8])],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[0, 0, 0, 0, 0, (coeff [-1, 0, 2, 0, -1]), 0, (coeff [0, 2, 0, -2]), 0, 0, (coeff [-1, 0, -2, 0, -1]), 0, 0, (coeff [0, 2, 0, -2]), 0, (coeff [0, 0, -4])],
  #[0, 0, 0, 0, 0, 0, (coeff [-1, 0, -2, 0, -1]), 0, 0, (coeff [-1, 0, -2, 0, -1])],
  #[0, 0, 0, 0, 0, 0, (coeff [-1, 0, -2, 0, -1]), 0, 0, (coeff [-1, 0, -2, 0, -1])],
  #[(coeff [0, 0, 4]), 0, 0, 0, 0, (coeff [0, 0, -4]), 0, 0, 0, 0, (coeff [0, 0, -4]), 0, 0, 0, 0, (coeff [0, 0, -4])]
]
private def hsource := tensor #[  #[],
  #[],
  #[],
  #[0, 0, 0, 0, 0, (coeff [2, 0, 4, 0, 2]), 0, 0, 0, 0, (coeff [2, 0, 4, 0, 2]), 0, 0, 0, 0, (coeff [8, 0, 16, 0, 8])],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[0, 0, 0, 0, 0, (coeff [-1, 0, 2, 0, -1]), 0, (coeff [0, 2, 0, -2]), 0, 0, (coeff [-1, 0, -2, 0, -1]), 0, 0, (coeff [0, 2, 0, -2]), 0, (coeff [0, 0, -4])],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, (coeff [0, 0, -4]), 0, (coeff [0, -2, 0, 2])],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, (coeff [0, 0, -4]), 0, (coeff [0, -2, 0, 2])],
  #[(coeff [0, 0, -4]), 0, 0, 0, 0, (coeff [0, 0, 4]), 0, (coeff [0, 4, 0, -4]), 0, 0, (coeff [0, 0, -4]), 0, 0, 0, 0, (coeff [0, 0, -4])]
]
private def raised := tensor #[  #[],
  #[],
  #[],
  #[0, 0, 0, 0, 0, (coeff [2, 0, 4, 0, 2]), 0, 0, 0, 0, (coeff [2, 0, 4, 0, 2]), 0, 0, 0, 0, (coeff [8, 0, 16, 0, 8])],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[0, 0, 0, 0, 0, (coeff [-1, 0, 2, 0, -1]), 0, (coeff [0, 2, 0, -2]), 0, 0, (coeff [-1, 0, -2, 0, -1]), 0, 0, (coeff [0, 2, 0, -2]), 0, (coeff [0, 0, -4])],
  #[0, 0, 0, 0, 0, 0, (coeff [1, 0, -2, 0, 1]), 0, 0, (coeff [1, 0, -2, 0, 1]), 0, (coeff [0, -2, 0, 2]), 0, 0, (coeff [0, -2, 0, 2])],
  #[0, 0, 0, 0, 0, 0, (coeff [1, 0, -2, 0, 1]), 0, 0, (coeff [1, 0, -2, 0, 1]), 0, (coeff [0, -2, 0, 2]), 0, 0, (coeff [0, -2, 0, 2])],
  #[(coeff [0, 0, 4]), 0, 0, 0, 0, (coeff [-2, 0, 8, 0, -2]), 0, (coeff [0, 4, 0, -4]), 0, 0, (coeff [-2, 0, 0, 0, -2]), 0, 0, (coeff [0, 4, 0, -4]), 0, (coeff [0, 0, -4])]
]
private def wave := scalar #[  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[(coeff [2, 0, -4, 0, 2])],
  #[],
  #[],
  #[],
  #[(coeff [2, 0, -4, 0, 2])],
  #[],
  #[],
  #[],
  #[]
]
private def E := field #[  #[],
  #[],
  #[],
  #[0, 0, 0, 0, 0, (coeff [2, 0, 4, 0, 2]), 0, 0, 0, 0, (coeff [2, 0, 4, 0, 2]), 0, 0, 0, 0, (coeff [8, 0, 16, 0, 8])],
  #[],
  #[],
  #[],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (coeff [2, 0, -4, 0, 2])],
  #[],
  #[],
  #[],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (coeff [2, 0, -4, 0, 2])],
  #[0, 0, 0, 0, 0, (coeff [-1, 0, 2, 0, -1]), 0, (coeff [0, 2, 0, -2]), 0, 0, (coeff [-1, 0, -2, 0, -1]), 0, 0, (coeff [0, 2, 0, -2]), 0, (coeff [0, 0, -4])],
  #[0, 0, 0, 0, 0, 0, (coeff [1, 0, -2, 0, 1]), 0, 0, (coeff [1, 0, -2, 0, 1]), 0, (coeff [0, -2, 0, 2]), 0, 0, (coeff [0, -2, 0, 2])],
  #[0, 0, 0, 0, 0, 0, (coeff [1, 0, -2, 0, 1]), 0, 0, (coeff [1, 0, -2, 0, 1]), 0, (coeff [0, -2, 0, 2]), 0, 0, (coeff [0, -2, 0, 2])],
  #[(coeff [0, 0, 4]), 0, 0, 0, 0, (coeff [-1, 0, 6, 0, -1]), 0, (coeff [0, 2, 0, -2]), 0, 0, (coeff [-1, 0, 2, 0, -1]), 0, 0, (coeff [0, 2, 0, -2])]
]
private theorem traceR_eq : traceR = fun A => half * jetTrace h0 R0 A :=
  scalar_eq (all_masks (show masks.all (checkScalar (traceR) (fun A => half * jetTrace h0 R0 A)) = true by
    decide +kernel))
private theorem traceT_eq : traceT = fun A => half * jetTrace h0 T0 A :=
  scalar_eq (all_masks (show masks.all (checkScalar (traceT) (fun A => half * jetTrace h0 T0 A)) = true by
    decide +kernel))
private theorem source_eq : source = fun A => -(2 : C) • (R0 A - jetMatrixScale traceR g0 A) +
  half • (T0 A - jetMatrixScale traceT g0 A) :=
  tensor_eq (all_masks (show masks.all (checkTensor (source) (fun A => -(2 : C) • (R0 A - jetMatrixScale traceR g0 A) +
  half • (T0 A - jetMatrixScale traceT g0 A))) = true by
    decide +kernel))
private theorem hsource_eq : hsource = jetMatrixMul h0 source :=
  tensor_eq (all_masks (show masks.all (checkTensor (hsource) (jetMatrixMul h0 source)) = true by
    decide +kernel))
private theorem raised_eq : raised = jetMatrixMul hsource h0 :=
  tensor_eq (all_masks (show masks.all (checkTensor (raised) (jetMatrixMul hsource h0)) = true by
    decide +kernel))
private theorem wave_eq : wave = fun A => (-1 : C) * jetBox d h0 Gamma0 (fun B => (seed false false B).2) A :=
  scalar_eq (all_masks (show masks.all (checkScalar (wave) (fun A => (-1 : C) * jetBox d h0 Gamma0 (fun B => (seed false false B).2) A)) = true by
    decide +kernel))
private theorem E_eq : E = fun A => (jetMatrixScale vol0 raised A, jetMul vol0 wave A) :=
  field_eq (all_masks (show masks.all (checkField (E) (fun A => (jetMatrixScale vol0 raised A, jetMul vol0 wave A))) = true by
    decide +kernel))
private theorem E_canonical : E = jetEulerAt 1 2 half (-1) d (seed false false) := by
  rw [E_eq, wave_eq, raised_eq, hsource_eq, source_eq, traceR_eq, traceT_eq, R0_eq,
    T0_eq, Gamma0_eq, inverse_eq h0_check, volume_eq vol0_check, det0_eq, g0_eq]
  funext A
  simp only [jetEulerAt, jetEuler, jetTraceAdjust, one_smul]
private def u1 := field #[  #[],
  #[0, 0, 0, 0, 0, 0, (coeff [0, 0, 4, 0, 8, 0, 4]), 0, 0, (coeff [0, 0, 4, 0, 8, 0, 4])],
  #[0, 0, 0, 0, 0, 0, (coeff [0, 0, 4, 0, 8, 0, 4]), 0, 0, (coeff [0, 0, 4, 0, 8, 0, 4])],
  #[(coeff [0, 0, 0, 0, -24, 0, -96, 0, -144, 0, -96, 0, -24]), 0, 0, 0, 0, (coeff [0, 0, 0, 0, 16, 0, 64, 0, 96, 0, 64, 0, 16]), 0, 0, 0, 0, (coeff [0, 0, 0, 0, 16, 0, 64, 0, 96, 0, 64, 0, 16]), 0, 0, 0, 0, (coeff [0, 0, 0, 0, -8, 0, -32, 0, -48, 0, -32, 0, -8])],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (coeff [0, 0, 4, 0, 8, 0, 4])],
  #[],
  #[],
  #[],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (coeff [0, 0, 4, 0, 8, 0, 4])],
  #[],
  #[],
  #[],
  #[(coeff [0, 0, 0, 0, 4, 0, 16, 0, 24, 0, 16, 0, 4]), 0, 0, 0, 0, (coeff [0, 0, 0, 0, 0, 0, -16, 0, -32, 0, -16]), 0, (coeff [0, 0, 0, 0, 0, -8, 0, -8, 0, 8, 0, 8]), 0, 0, 0, 0, 0, (coeff [0, 0, 0, 0, 0, -8, 0, -8, 0, 8, 0, 8]), 0, (coeff [0, 0, 0, 0, -4, 0, 0, 0, 8, 0, 0, 0, -4])],
  #[],
  #[],
  #[]
]
private theorem u1_eq : u1 = reducedStep (seed false false) E :=
  field_eq (all_masks (show masks.all (checkField (u1) (reducedStep (seed false false) E)) = true by
    decide +kernel))
private def g1 := tensor #[  #[(coeff [-1]), 0, 0, 0, 0, (coeff [1]), 0, 0, 0, 0, (coeff [1]), 0, 0, 0, 0, (coeff [1])],
  #[0, 0, 0, 0, 0, 0, (coeff [0, 0, 4, 0, 8, 0, 4]), 0, 0, (coeff [0, 0, 4, 0, 8, 0, 4])],
  #[0, 0, 0, 0, 0, 0, (coeff [0, 0, 4, 0, 8, 0, 4]), 0, 0, (coeff [0, 0, 4, 0, 8, 0, 4])],
  #[(coeff [0, 0, 0, 0, -24, 0, -96, 0, -144, 0, -96, 0, -24]), 0, 0, 0, 0, (coeff [0, 0, 0, 0, 16, 0, 64, 0, 96, 0, 64, 0, 16]), 0, 0, 0, 0, (coeff [0, 0, 0, 0, 16, 0, 64, 0, 96, 0, 64, 0, 16]), 0, 0, 0, 0, (coeff [0, 0, 0, 0, -8, 0, -32, 0, -48, 0, -32, 0, -8])],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[(coeff [0, 0, 0, 0, 4, 0, 16, 0, 24, 0, 16, 0, 4]), 0, 0, 0, 0, (coeff [0, 0, 0, 0, 0, 0, -16, 0, -32, 0, -16]), 0, (coeff [0, 0, 0, 0, 0, -8, 0, -8, 0, 8, 0, 8]), 0, 0, 0, 0, 0, (coeff [0, 0, 0, 0, 0, -8, 0, -8, 0, 8, 0, 8]), 0, (coeff [0, 0, 0, 0, -4, 0, 0, 0, 8, 0, 0, 0, -4])],
  #[],
  #[],
  #[]
]
private def h1 := tensor #[  #[(coeff [-1]), 0, 0, 0, 0, (coeff [1]), 0, 0, 0, 0, (coeff [1]), 0, 0, 0, 0, (coeff [1])],
  #[0, 0, 0, 0, 0, 0, (coeff [0, 0, -4, 0, -8, 0, -4]), 0, 0, (coeff [0, 0, -4, 0, -8, 0, -4])],
  #[0, 0, 0, 0, 0, 0, (coeff [0, 0, -4, 0, -8, 0, -4]), 0, 0, (coeff [0, 0, -4, 0, -8, 0, -4])],
  #[(coeff [0, 0, 0, 0, 24, 0, 96, 0, 144, 0, 96, 0, 24]), 0, 0, 0, 0, (coeff [0, 0, 0, 0, 16, 0, 64, 0, 96, 0, 64, 0, 16]), 0, 0, 0, 0, (coeff [0, 0, 0, 0, 16, 0, 64, 0, 96, 0, 64, 0, 16]), 0, 0, 0, 0, (coeff [0, 0, 0, 0, 8, 0, 32, 0, 48, 0, 32, 0, 8])],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[(coeff [0, 0, 0, 0, -4, 0, -16, 0, -24, 0, -16, 0, -4]), 0, 0, 0, 0, (coeff [0, 0, 0, 0, 0, 0, 16, 0, 32, 0, 16]), 0, (coeff [0, 0, 0, 0, 0, 8, 0, 8, 0, -8, 0, -8]), 0, 0, 0, 0, 0, (coeff [0, 0, 0, 0, 0, 8, 0, 8, 0, -8, 0, -8]), 0, (coeff [0, 0, 0, 0, 4, 0, 0, 0, -8, 0, 0, 0, 4])],
  #[0, 0, 0, 0, 0, 0, (coeff [0, 0, 0, 0, 0, 0, 0, 0, -64, 0, -256, 0, -384, 0, -256, 0, -64]), 0, 0, (coeff [0, 0, 0, 0, 0, 0, 0, 0, -64, 0, -256, 0, -384, 0, -256, 0, -64]), 0, (coeff [0, 0, 0, 0, 0, 0, 0, -32, 0, -96, 0, -64, 0, 64, 0, 96, 0, 32]), 0, 0, (coeff [0, 0, 0, 0, 0, 0, 0, -32, 0, -96, 0, -64, 0, 64, 0, 96, 0, 32])],
  #[0, 0, 0, 0, 0, 0, (coeff [0, 0, 0, 0, 0, 0, 0, 0, -64, 0, -256, 0, -384, 0, -256, 0, -64]), 0, 0, (coeff [0, 0, 0, 0, 0, 0, 0, 0, -64, 0, -256, 0, -384, 0, -256, 0, -64]), 0, (coeff [0, 0, 0, 0, 0, 0, 0, -32, 0, -96, 0, -64, 0, 64, 0, 96, 0, 32]), 0, 0, (coeff [0, 0, 0, 0, 0, 0, 0, -32, 0, -96, 0, -64, 0, 64, 0, 96, 0, 32])],
  #[(coeff [0, 0, 0, 0, 0, 0, 0, 0, 192, 0, 1536, 0, 5376, 0, 10752, 0, 13440, 0, 10752, 0, 5376, 0, 1536, 0, 192]), 0, 0, 0, 0, (coeff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512, 0, 3072, 0, 7680, 0, 10240, 0, 7680, 0, 3072, 0, 512]), 0, (coeff [0, 0, 0, 0, 0, 0, 0, 0, 0, 192, 0, 960, 0, 1728, 0, 960, 0, -960, 0, -1728, 0, -960, 0, -192]), 0, 0, (coeff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512, 0, 3072, 0, 7680, 0, 10240, 0, 7680, 0, 3072, 0, 512]), 0, 0, (coeff [0, 0, 0, 0, 0, 0, 0, 0, 0, 192, 0, 960, 0, 1728, 0, 960, 0, -960, 0, -1728, 0, -960, 0, -192]), 0, (coeff [0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 256, 0, 256, 0, -256, 0, -640, 0, -256, 0, 256, 0, 256, 0, 64])]
]
private def det1 := scalar #[  #[(coeff [-1])],
  #[],
  #[],
  #[(coeff [0, 0, 0, 0, -16, 0, -64, 0, -96, 0, -64, 0, -16])],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[(coeff [0, 0, 0, 0, 8, 0, 32, 0, 48, 0, 32, 0, 8])],
  #[],
  #[],
  #[(coeff [0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 640, 0, 2560, 0, 5504, 0, 7040, 0, 5504, 0, 2560, 0, 640, 0, 64])]
]
private def vol1 := scalar #[  #[(coeff [1])],
  #[],
  #[],
  #[(coeff [0, 0, 0, 0, 8, 0, 32, 0, 48, 0, 32, 0, 8])],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[(coeff [0, 0, 0, 0, -4, 0, -16, 0, -24, 0, -16, 0, -4])],
  #[],
  #[],
  #[(coeff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -64, 0, -384, 0, -960, 0, -1280, 0, -960, 0, -384, 0, -64])]
]
private def Gamma1 := conn #[  #[],
  #[0, 0, 0, 0, 0, 0, (coeff [0, 0, -2, 0, -6, 0, -6, 0, -2]), 0, 0, (coeff [0, 0, -2, 0, -6, 0, -6, 0, -2]), 0, 0, 0, 0, 0, 0, 0, 0, (coeff [0, 0, -2, 0, -6, 0, -6, 0, -2]), 0, 0, 0, 0, 0, (coeff [0, 0, -2, 0, -6, 0, -6, 0, -2]), 0, 0, (coeff [0, 0, 2, 0, 6, 0, 6, 0, 2]), 0, 0, (coeff [0, 0, 2, 0, 6, 0, 6, 0, 2]), 0, 0, (coeff [0, 0, -2, 0, -6, 0, -6, 0, -2]), 0, 0, (coeff [0, 0, -2, 0, -6, 0, -6, 0, -2]), 0, 0, (coeff [0, 0, 2, 0, 6, 0, 6, 0, 2]), 0, 0, 0, 0, 0, (coeff [0, 0, 2, 0, 6, 0, 6, 0, 2]), 0, 0, 0, 0, 0, 0, 0, 0, (coeff [0, 0, -2, 0, -6, 0, -6, 0, -2]), 0, 0, (coeff [0, 0, -2, 0, -6, 0, -6, 0, -2])],
  #[0, 0, 0, 0, 0, 0, (coeff [0, 0, -2, 0, -6, 0, -6, 0, -2]), 0, 0, (coeff [0, 0, -2, 0, -6, 0, -6, 0, -2]), 0, 0, 0, 0, 0, 0, 0, 0, (coeff [0, 0, -2, 0, -6, 0, -6, 0, -2]), 0, 0, 0, 0, 0, (coeff [0, 0, -2, 0, -6, 0, -6, 0, -2]), 0, 0, (coeff [0, 0, -2, 0, -6, 0, -6, 0, -2]), 0, 0, (coeff [0, 0, -2, 0, -6, 0, -6, 0, -2]), 0, 0, (coeff [0, 0, -2, 0, -6, 0, -6, 0, -2]), 0, 0, (coeff [0, 0, -2, 0, -6, 0, -6, 0, -2]), 0, 0, (coeff [0, 0, -2, 0, -6, 0, -6, 0, -2]), 0, 0, 0, 0, 0, (coeff [0, 0, -2, 0, -6, 0, -6, 0, -2]), 0, 0, 0, 0, 0, 0, 0, 0, (coeff [0, 0, 2, 0, 6, 0, 6, 0, 2]), 0, 0, (coeff [0, 0, 2, 0, 6, 0, 6, 0, 2])],
  #[(coeff [0, 0, 0, 0, -24, 0, -120, 0, -240, 0, -240, 0, -120, 0, -24]), 0, 0, 0, 0, (coeff [0, 0, 0, 0, -16, 0, -80, 0, -160, 0, -160, 0, -80, 0, -16]), 0, 0, 0, 0, (coeff [0, 0, 0, 0, -16, 0, -80, 0, -160, 0, -160, 0, -80, 0, -16]), 0, 0, 0, 0, (coeff [0, 0, 0, 0, 8, 0, 40, 0, 80, 0, 80, 0, 40, 0, 8]), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (coeff [0, 0, 0, 0, 8, 0, 40, 0, 80, 0, 80, 0, 40, 0, 8]), 0, 0, 0, 0, 0, 0, 0, 0, (coeff [0, 0, 0, 0, 8, 0, 40, 0, 80, 0, 80, 0, 40, 0, 8])],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[(coeff [0, 0, 0, 0, -4, 0, -20, 0, -40, 0, -40, 0, -20, 0, -4]), 0, 0, 0, 0, (coeff [0, 0, 0, 0, 0, 0, -16, 0, -48, 0, -48, 0, -16]), 0, (coeff [0, 0, 0, 0, 0, -8, 0, -16, 0, 0, 0, 16, 0, 8]), 0, 0, 0, 0, 0, (coeff [0, 0, 0, 0, 0, -8, 0, -16, 0, 0, 0, 16, 0, 8]), 0, (coeff [0, 0, 0, 0, -4, 0, -4, 0, 8, 0, 8, 0, -4, 0, -4]), 0, (coeff [0, 0, 0, 0, 0, 0, -16, 0, -48, 0, -48, 0, -16]), 0, (coeff [0, 0, 0, 0, 0, -8, 0, -16, 0, 0, 0, 16, 0, 8]), (coeff [0, 0, 0, 0, 0, 0, -16, 0, -48, 0, -48, 0, -16]), 0, 0, 0, 0, 0, 0, 0, (coeff [0, 0, 0, 0, 0, -8, 0, -16, 0, 0, 0, 16, 0, 8]), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (coeff [0, 0, 0, 0, 0, -8, 0, -16, 0, 0, 0, 16, 0, 8]), 0, (coeff [0, 0, 0, 0, -4, 0, -4, 0, 8, 0, 8, 0, -4, 0, -4]), (coeff [0, 0, 0, 0, 0, -8, 0, -16, 0, 0, 0, 16, 0, 8]), 0, 0, 0, 0, 0, 0, 0, (coeff [0, 0, 0, 0, -4, 0, -4, 0, 8, 0, 8, 0, -4, 0, -4])],
  #[0, 0, 0, 0, 0, 0, (coeff [0, 0, 0, 0, 0, 0, -8, 0, -56, 0, -168, 0, -280, 0, -280, 0, -168, 0, -56, 0, -8]), 0, 0, (coeff [0, 0, 0, 0, 0, 0, -8, 0, -56, 0, -168, 0, -280, 0, -280, 0, -168, 0, -56, 0, -8]), 0, 0, 0, 0, 0, 0, 0, 0, (coeff [0, 0, 0, 0, 0, 0, 0, 0, -32, 0, -160, 0, -320, 0, -320, 0, -160, 0, -32]), 0, 0, 0, (coeff [0, 0, 0, 0, 0, 0, 0, -16, 0, -64, 0, -80, 0, 0, 0, 80, 0, 64, 0, 16]), 0, (coeff [0, 0, 0, 0, 0, 0, 0, 0, -32, 0, -160, 0, -320, 0, -320, 0, -160, 0, -32]), (coeff [0, 0, 0, 0, 0, 0, 0, -16, 0, -64, 0, -80, 0, 0, 0, 80, 0, 64, 0, 16]), 0, (coeff [0, 0, 0, 0, 0, 0, 0, 0, 32, 0, 160, 0, 320, 0, 320, 0, 160, 0, 32]), 0, 0, (coeff [0, 0, 0, 0, 0, 0, 0, 0, 32, 0, 160, 0, 320, 0, 320, 0, 160, 0, 32]), 0, 0, (coeff [0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 320, 0, 640, 0, 640, 0, 320, 0, 64]), 0, (coeff [0, 0, 0, 0, 0, 0, 0, 32, 0, 128, 0, 160, 0, 0, 0, -160, 0, -128, 0, -32]), (coeff [0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 320, 0, 640, 0, 640, 0, 320, 0, 64]), 0, 0, 0, 0, 0, 0, 0, (coeff [0, 0, 0, 0, 0, 0, 0, 32, 0, 128, 0, 160, 0, 0, 0, -160, 0, -128, 0, -32]), 0, 0, 0, 0, 0, (coeff [0, 0, 0, 0, 0, 0, 0, -16, 0, -64, 0, -80, 0, 0, 0, 80, 0, 64, 0, 16]), 0, 0, 0, (coeff [0, 0, 0, 0, 0, 0, -8, 0, -24, 0, -8, 0, 40, 0, 40, 0, -8, 0, -24, 0, -8]), 0, (coeff [0, 0, 0, 0, 0, 0, 0, -16, 0, -64, 0, -80, 0, 0, 0, 80, 0, 64, 0, 16]), (coeff [0, 0, 0, 0, 0, 0, -8, 0, -24, 0, -8, 0, 40, 0, 40, 0, -8, 0, -24, 0, -8]), 0, (coeff [0, 0, 0, 0, 0, 0, 0, 16, 0, 64, 0, 80, 0, 0, 0, -80, 0, -64, 0, -16]), 0, 0, (coeff [0, 0, 0, 0, 0, 0, 0, 16, 0, 64, 0, 80, 0, 0, 0, -80, 0, -64, 0, -16])],
  #[0, 0, 0, 0, 0, 0, (coeff [0, 0, 0, 0, 0, 0, -8, 0, -56, 0, -168, 0, -280, 0, -280, 0, -168, 0, -56, 0, -8]), 0, 0, (coeff [0, 0, 0, 0, 0, 0, -8, 0, -56, 0, -168, 0, -280, 0, -280, 0, -168, 0, -56, 0, -8]), 0, 0, 0, 0, 0, 0, 0, 0, (coeff [0, 0, 0, 0, 0, 0, 0, 0, -32, 0, -160, 0, -320, 0, -320, 0, -160, 0, -32]), 0, 0, 0, (coeff [0, 0, 0, 0, 0, 0, 0, 16, 0, 64, 0, 80, 0, 0, 0, -80, 0, -64, 0, -16]), 0, (coeff [0, 0, 0, 0, 0, 0, 0, 0, -32, 0, -160, 0, -320, 0, -320, 0, -160, 0, -32]), (coeff [0, 0, 0, 0, 0, 0, 0, 16, 0, 64, 0, 80, 0, 0, 0, -80, 0, -64, 0, -16]), 0, (coeff [0, 0, 0, 0, 0, 0, 0, 0, -32, 0, -160, 0, -320, 0, -320, 0, -160, 0, -32]), 0, 0, (coeff [0, 0, 0, 0, 0, 0, 0, 0, -32, 0, -160, 0, -320, 0, -320, 0, -160, 0, -32]), 0, 0, (coeff [0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 320, 0, 640, 0, 640, 0, 320, 0, 64]), 0, (coeff [0, 0, 0, 0, 0, 0, 0, 32, 0, 128, 0, 160, 0, 0, 0, -160, 0, -128, 0, -32]), (coeff [0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 320, 0, 640, 0, 640, 0, 320, 0, 64]), 0, 0, 0, 0, 0, 0, 0, (coeff [0, 0, 0, 0, 0, 0, 0, 32, 0, 128, 0, 160, 0, 0, 0, -160, 0, -128, 0, -32]), 0, 0, 0, 0, 0, (coeff [0, 0, 0, 0, 0, 0, 0, -16, 0, -64, 0, -80, 0, 0, 0, 80, 0, 64, 0, 16]), 0, 0, 0, (coeff [0, 0, 0, 0, 0, 0, 8, 0, 24, 0, 8, 0, -40, 0, -40, 0, 8, 0, 24, 0, 8]), 0, (coeff [0, 0, 0, 0, 0, 0, 0, -16, 0, -64, 0, -80, 0, 0, 0, 80, 0, 64, 0, 16]), (coeff [0, 0, 0, 0, 0, 0, 8, 0, 24, 0, 8, 0, -40, 0, -40, 0, 8, 0, 24, 0, 8]), 0, (coeff [0, 0, 0, 0, 0, 0, 0, -16, 0, -64, 0, -80, 0, 0, 0, 80, 0, 64, 0, 16]), 0, 0, (coeff [0, 0, 0, 0, 0, 0, 0, -16, 0, -64, 0, -80, 0, 0, 0, 80, 0, 64, 0, 16])],
  #[0, 0, 0, 0, 0, (coeff [0, 0, 0, 0, 0, 0, 0, 0, -64, 0, -192, 0, 384, 0, 2688, 0, 5376, 0, 5376, 0, 2688, 0, 384, 0, -192, 0, -64]), 0, (coeff [0, 0, 0, 0, 0, 0, 0, 0, 0, 192, 0, 1152, 0, 2688, 0, 2688, 0, 0, 0, -2688, 0, -2688, 0, -1152, 0, -192]), 0, 0, (coeff [0, 0, 0, 0, 0, 0, 0, 0, -64, 0, -576, 0, -2304, 0, -5376, 0, -8064, 0, -8064, 0, -5376, 0, -2304, 0, -576, 0, -64]), 0, 0, (coeff [0, 0, 0, 0, 0, 0, 0, 0, 0, 192, 0, 1152, 0, 2688, 0, 2688, 0, 0, 0, -2688, 0, -2688, 0, -1152, 0, -192]), 0, (coeff [0, 0, 0, 0, 0, 0, 0, 0, 128, 0, 768, 0, 1920, 0, 2688, 0, 2688, 0, 2688, 0, 2688, 0, 1920, 0, 768, 0, 128]), 0, (coeff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -256, 0, -1792, 0, -5376, 0, -8960, 0, -8960, 0, -5376, 0, -1792, 0, -256]), 0, (coeff [0, 0, 0, 0, 0, 0, 0, 0, 0, -64, 0, -384, 0, -896, 0, -896, 0, 0, 0, 896, 0, 896, 0, 384, 0, 64]), (coeff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -256, 0, -1792, 0, -5376, 0, -8960, 0, -8960, 0, -5376, 0, -1792, 0, -256]), 0, 0, 0, 0, 0, 0, 0, (coeff [0, 0, 0, 0, 0, 0, 0, 0, 0, -64, 0, -384, 0, -896, 0, -896, 0, 0, 0, 896, 0, 896, 0, 384, 0, 64]), 0, 0, 0, 0, 0, (coeff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256, 0, 1792, 0, 5376, 0, 8960, 0, 8960, 0, 5376, 0, 1792, 0, 256]), 0, 0, 0, 0, 0, (coeff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256, 0, 1792, 0, 5376, 0, 8960, 0, 8960, 0, 5376, 0, 1792, 0, 256]), 0, 0, 0, 0, 0, 0, 0, 0, (coeff [0, 0, 0, 0, 0, 0, 0, 0, 0, -64, 0, -384, 0, -896, 0, -896, 0, 0, 0, 896, 0, 896, 0, 384, 0, 64]), 0, 0, (coeff [0, 0, 0, 0, 0, 0, 0, 0, 0, -64, 0, -384, 0, -896, 0, -896, 0, 0, 0, 896, 0, 896, 0, 384, 0, 64])]
]
private def R1 := tensor #[  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[(coeff [0, 0, 0, 0, -8, 0, -48, 0, -120, 0, -160, 0, -120, 0, -48, 0, -8]), 0, 0, 0, 0, (coeff [0, 0, 0, 0, 0, 0, 32, 0, 128, 0, 192, 0, 128, 0, 32]), 0, (coeff [0, 0, 0, 0, 0, 16, 0, 48, 0, 32, 0, -32, 0, -48, 0, -16]), 0, 0, 0, 0, 0, (coeff [0, 0, 0, 0, 0, 16, 0, 48, 0, 32, 0, -32, 0, -48, 0, -16]), 0, (coeff [0, 0, 0, 0, 8, 0, 16, 0, -8, 0, -32, 0, -8, 0, 16, 0, 8])],
  #[0, 0, (coeff [0, 0, 0, 0, 0, 0, 0, 16, 0, 80, 0, 144, 0, 80, 0, -80, 0, -144, 0, -80, 0, -16]), 0, 0, 0, (coeff [0, 0, 0, 0, 0, 0, 0, 0, 32, 0, 192, 0, 480, 0, 640, 0, 480, 0, 192, 0, 32]), 0, (coeff [0, 0, 0, 0, 0, 0, 0, 16, 0, 80, 0, 144, 0, 80, 0, -80, 0, -144, 0, -80, 0, -16]), (coeff [0, 0, 0, 0, 0, 0, 0, 0, 32, 0, 192, 0, 480, 0, 640, 0, 480, 0, 192, 0, 32]), 0, (coeff [0, 0, 0, 0, 0, 0, 0, 16, 0, 80, 0, 144, 0, 80, 0, -80, 0, -144, 0, -80, 0, -16]), 0, 0, (coeff [0, 0, 0, 0, 0, 0, 0, 16, 0, 80, 0, 144, 0, 80, 0, -80, 0, -144, 0, -80, 0, -16])],
  #[0, 0, (coeff [0, 0, 0, 0, 0, 0, 0, -16, 0, -80, 0, -144, 0, -80, 0, 80, 0, 144, 0, 80, 0, 16]), 0, 0, 0, (coeff [0, 0, 0, 0, 0, 0, 0, 0, 32, 0, 192, 0, 480, 0, 640, 0, 480, 0, 192, 0, 32]), 0, (coeff [0, 0, 0, 0, 0, 0, 0, -16, 0, -80, 0, -144, 0, -80, 0, 80, 0, 144, 0, 80, 0, 16]), (coeff [0, 0, 0, 0, 0, 0, 0, 0, 32, 0, 192, 0, 480, 0, 640, 0, 480, 0, 192, 0, 32]), 0, (coeff [0, 0, 0, 0, 0, 0, 0, 16, 0, 80, 0, 144, 0, 80, 0, -80, 0, -144, 0, -80, 0, -16]), 0, 0, (coeff [0, 0, 0, 0, 0, 0, 0, 16, 0, 80, 0, 144, 0, 80, 0, -80, 0, -144, 0, -80, 0, -16])],
  #[(coeff [0, 0, 0, 0, 0, 0, 0, 0, -128, 0, -1280, 0, -5760, 0, -15360, 0, -26880, 0, -32256, 0, -26880, 0, -15360, 0, -5760, 0, -1280, 0, -128]), 0, 0, 0, 0, (coeff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -512, 0, -4096, 0, -14336, 0, -28672, 0, -35840, 0, -28672, 0, -14336, 0, -4096, 0, -512]), 0, (coeff [0, 0, 0, 0, 0, 0, 0, 0, 0, -256, 0, -1792, 0, -5120, 0, -7168, 0, -3584, 0, 3584, 0, 7168, 0, 5120, 0, 1792, 0, 256]), 0, 0, (coeff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256, 0, 2048, 0, 7168, 0, 14336, 0, 17920, 0, 14336, 0, 7168, 0, 2048, 0, 256]), 0, 0, (coeff [0, 0, 0, 0, 0, 0, 0, 0, 0, -256, 0, -1792, 0, -5120, 0, -7168, 0, -3584, 0, 3584, 0, 7168, 0, 5120, 0, 1792, 0, 256]), 0, (coeff [0, 0, 0, 0, 0, 0, 0, 0, -128, 0, -768, 0, -1664, 0, -1024, 0, 1792, 0, 3584, 0, 1792, 0, -1024, 0, -1664, 0, -768, 0, -128])]
]
private def T1 := tensor #[  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[(coeff [0, 0, 0, 0, -32, 0, -192, 0, -480, 0, -640, 0, -480, 0, -192, 0, -32]), 0, 0, 0, 0, (coeff [0, 0, 0, 0, 0, 0, 128, 0, 512, 0, 768, 0, 512, 0, 128]), 0, (coeff [0, 0, 0, 0, 0, 64, 0, 192, 0, 128, 0, -128, 0, -192, 0, -64]), 0, 0, 0, 0, 0, (coeff [0, 0, 0, 0, 0, 64, 0, 192, 0, 128, 0, -128, 0, -192, 0, -64]), 0, (coeff [0, 0, 0, 0, 32, 0, 64, 0, -32, 0, -128, 0, -32, 0, 64, 0, 32])],
  #[],
  #[],
  #[]
]
private theorem g1_eq : g1 = jetMetric 1 (u1) :=
  tensor_eq (all_masks (show masks.all (checkTensor (g1) (jetMetric 1 (u1))) = true by
    decide +kernel))
private theorem h1_check : h1 = inverseStep g1 h1 :=
  tensor_eq (all_masks (show masks.all (checkTensor (h1) (inverseStep g1 h1)) = true by
    decide +kernel))
private theorem det1_eq : det1 = metricDeterminantJet g1 :=
  scalar_eq (all_masks (show masks.all (checkScalar (det1) (metricDeterminantJet g1)) = true by
    decide +kernel))
private theorem vol1_check : vol1 = volumeStep det1 vol1 :=
  scalar_eq (all_masks (show masks.all (checkScalar (vol1) (volumeStep det1 vol1)) = true by
    decide +kernel))
private theorem Gamma1_eq : Gamma1 = jetChristoffel half d g1 h1 := by
  apply conn_eq
  have h : masks.all (fun m => MixedRestBornJet.slots.all
      (checkConn (Gamma1) (jetChristoffel half d g1 h1) m)) = true := by decide +kernel
  intro m hm a
  exact List.all_eq_true.mp (all_masks h m hm) a (List.mem_toFinset.mp
    (MixedRestBornJet.slots_toFinset ▸ Finset.mem_univ a))
private theorem R1_eq : R1 = fun A => (-1 : C) • jetRicci d Gamma1 A :=
  tensor_eq (all_masks (show masks.all (checkTensor (R1) (fun A => (-1 : C) • jetRicci d Gamma1 A)) = true by
    decide +kernel))
private theorem T1_eq : T1 = fun A => (-1 : C) • jetGradProduct d (fun B => (u1 B).2) A :=
  tensor_eq (all_masks (show masks.all (checkTensor (T1) (fun A => (-1 : C) • jetGradProduct d (fun B => (u1 B).2) A)) = true by
    decide +kernel))
private def lagTrace := scalar #[  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[(coeff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -512, 0, -4096, 0, -14336, 0, -28672, 0, -35840, 0, -28672, 0, -14336, 0, -4096, 0, -512])]
]
private theorem lagTrace_eq : lagTrace = jetTrace h1 (fun B => (2 : C) • R1 B - half • T1 B) :=
  scalar_eq (all_masks (show masks.all (checkScalar (lagTrace) (jetTrace h1 (fun B => (2 : C) • R1 B - half • T1 B))) = true by
    decide +kernel))
private theorem terminal : den ^ 4 * jetMul vol1 lagTrace Finset.univ =
    SubleadingConversionJet.target x false false := by decide +kernel

theorem value_eq_target : SubleadingConversionJet.value x half false false = SubleadingConversionJet.target x false false := by
  rw [value_eq_reduced false false (u1_eq.trans (congrArg (reducedStep (seed false false)) E_canonical))]
  rw [← terminal, lagTrace_eq, R1_eq, T1_eq, Gamma1_eq, inverse_eq h1_check,
    volume_eq vol1_check, det1_eq, g1_eq]
  rfl

end QG.Scalar.Scattering.SubleadingConversionPolynomial.CrossCross
