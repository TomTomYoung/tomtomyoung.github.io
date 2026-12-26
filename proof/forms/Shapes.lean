import Series
namespace ProofNodes.Series
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem shape_111_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + x^2 + x^4) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(3 + 3*z + z^2),(7 + 5*z + z^2),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_121_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^2 + x^4) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(5 + 4*z + z^2),(5 + 4*z + z^2),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_10231_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^4 + 3*x^6 + x^8) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(13 + 26*z + 20*z^2 + 7*z^3 + z^4),(37 + 54*z + 32*z^2 + 9*z^3 + z^4),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_12321_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^2 + 3*x^4 + 2*x^6 + x^8) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(9 + 18*z + 15*z^2 + 6*z^3 + z^4),(49 + 70*z + 39*z^2 + 10*z^3 + z^4),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_11111_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + x^2 + x^4 + x^6 + x^8) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(11 + 23*z + 19*z^2 + 7*z^3 + z^4),(31 + 49*z + 31*z^2 + 9*z^3 + z^4),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_11321_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + x^2 + 3*x^4 + 2*x^6 + x^8) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(19 + 35*z + 25*z^2 + 8*z^3 + z^4),(23 + 37*z + 25*z^2 + 8*z^3 + z^4),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_13201_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 3*x^2 + 2*x^4 + x^8) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(7 + 15*z + 14*z^2 + 6*z^3 + z^4),(43 + 65*z + 38*z^2 + 10*z^3 + z^4),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_10101_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + x^4 + x^8) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(13 + 28*z + 23*z^2 + 8*z^3 + z^4),(21 + 36*z + 25*z^2 + 8*z^3 + z^4),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_10201_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^4 + x^8) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(17 + 32*z + 24*z^2 + 8*z^3 + z^4),(17 + 32*z + 24*z^2 + 8*z^3 + z^4),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_12311_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^2 + 3*x^4 + x^6 + x^8) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(13 + 24*z + 19*z^2 + 7*z^3 + z^4),(29 + 48*z + 31*z^2 + 9*z^3 + z^4),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_12321_2 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^2 + 3*x^4 + 2*x^6 + x^8) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(21 + 36*z + 25*z^2 + 8*z^3 + z^4),(21 + 36*z + 25*z^2 + 8*z^3 + z^4),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_1021311_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^4 + x^6 + 3*x^8 + x^10 + x^12) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(45 + 138*z + 180*z^2 + 127*z^3 + 51*z^4 + 11*z^5 + z^6),(133 + 326*z + 352*z^2 + 209*z^3 + 71*z^4 + 13*z^5 + z^6),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_1233321_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^2 + 3*x^4 + 3*x^6 + 3*x^8 + 2*x^10 + x^12) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(33 + 102*z + 137*z^2 + 101*z^3 + 43*z^4 + 10*z^5 + z^6),(217 + 498*z + 493*z^2 + 267*z^3 + 83*z^4 + 14*z^5 + z^6),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_1230311_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^2 + 3*x^4 + 3*x^8 + x^10 + x^12) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(41 + 130*z + 175*z^2 + 126*z^3 + 51*z^4 + 11*z^5 + z^6),(145 + 342*z + 359*z^2 + 210*z^3 + 71*z^4 + 13*z^5 + z^6),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_1110231_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + x^2 + x^4 + 2*x^8 + 3*x^10 + x^12) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(51 + 155*z + 197*z^2 + 134*z^3 + 52*z^4 + 11*z^5 + z^6),(151 + 365*z + 381*z^2 + 218*z^3 + 72*z^4 + 13*z^5 + z^6),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_1130321_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + x^2 + 3*x^4 + 3*x^8 + 2*x^10 + x^12) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(35 + 107*z + 141*z^2 + 102*z^3 + 43*z^4 + 10*z^5 + z^6),(199 + 477*z + 485*z^2 + 266*z^3 + 83*z^4 + 14*z^5 + z^6),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_1111111_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + x^2 + x^4 + x^6 + x^8 + x^10 + x^12) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(43 + 135*z + 179*z^2 + 127*z^3 + 51*z^4 + 11*z^5 + z^6),(127 + 321*z + 351*z^2 + 209*z^3 + 71*z^4 + 13*z^5 + z^6),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_1113321_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + x^2 + x^4 + 3*x^6 + 3*x^8 + 2*x^10 + x^12) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(75 + 215*z + 259*z^2 + 167*z^3 + 61*z^4 + 12*z^5 + z^6),(95 + 241*z + 271*z^2 + 169*z^3 + 61*z^4 + 12*z^5 + z^6),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_1131201_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + x^2 + 3*x^4 + x^6 + 2*x^8 + x^12) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(27 + 87*z + 123*z^2 + 95*z^3 + 42*z^4 + 10*z^5 + z^6),(175 + 433*z + 455*z^2 + 257*z^3 + 82*z^4 + 14*z^5 + z^6),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_1112201_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + x^2 + x^4 + 2*x^6 + 2*x^8 + x^12) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(67 + 195*z + 241*z^2 + 160*z^3 + 60*z^4 + 12*z^5 + z^6),(71 + 197*z + 241*z^2 + 160*z^3 + 60*z^4 + 12*z^5 + z^6),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_1132311_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + x^2 + 3*x^4 + 2*x^6 + 3*x^8 + x^10 + x^12) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(51 + 147*z + 185*z^2 + 128*z^3 + 51*z^4 + 11*z^5 + z^6),(119 + 309*z + 345*z^2 + 208*z^3 + 71*z^4 + 13*z^5 + z^6),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_1320111_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 3*x^2 + 2*x^4 + x^8 + x^10 + x^12) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(39 + 127*z + 174*z^2 + 126*z^3 + 51*z^4 + 11*z^5 + z^6),(139 + 337*z + 358*z^2 + 210*z^3 + 71*z^4 + 13*z^5 + z^6),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_1012121_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + x^4 + 2*x^6 + x^8 + 2*x^10 + x^12) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(77 + 220*z + 263*z^2 + 168*z^3 + 61*z^4 + 12*z^5 + z^6),(85 + 228*z + 265*z^2 + 168*z^3 + 61*z^4 + 12*z^5 + z^6),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_1001001_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + x^6 + x^12) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(57 + 180*z + 234*z^2 + 159*z^3 + 60*z^4 + 12*z^5 + z^6),(73 + 204*z + 246*z^2 + 161*z^3 + 60*z^4 + 12*z^5 + z^6),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_1021121_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^4 + x^6 + x^8 + 2*x^10 + x^12) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(73 + 212*z + 258*z^2 + 167*z^3 + 61*z^4 + 12*z^5 + z^6),(89 + 236*z + 270*z^2 + 169*z^3 + 61*z^4 + 12*z^5 + z^6),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_1002001_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^6 + x^12) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(65 + 192*z + 240*z^2 + 160*z^3 + 60*z^4 + 12*z^5 + z^6),(65 + 192*z + 240*z^2 + 160*z^3 + 60*z^4 + 12*z^5 + z^6),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_1022111_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^4 + 2*x^6 + x^8 + x^10 + x^12) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(49 + 144*z + 184*z^2 + 128*z^3 + 51*z^4 + 11*z^5 + z^6),(113 + 304*z + 344*z^2 + 208*z^3 + 71*z^4 + 13*z^5 + z^6),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_1022121_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^4 + 2*x^6 + x^8 + 2*x^10 + x^12) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(81 + 224*z + 264*z^2 + 168*z^3 + 61*z^4 + 12*z^5 + z^6),(81 + 224*z + 264*z^2 + 168*z^3 + 61*z^4 + 12*z^5 + z^6),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_1230321_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^2 + 3*x^4 + 3*x^8 + 2*x^10 + x^12) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(69 + 204*z + 253*z^2 + 166*z^3 + 61*z^4 + 12*z^5 + z^6),(101 + 252*z + 277*z^2 + 170*z^3 + 61*z^4 + 12*z^5 + z^6),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_1211201_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^2 + x^4 + x^6 + 2*x^8 + x^12) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(61 + 184*z + 235*z^2 + 159*z^3 + 60*z^4 + 12*z^5 + z^6),(77 + 208*z + 247*z^2 + 161*z^3 + 60*z^4 + 12*z^5 + z^6),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_1233111_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^2 + 3*x^4 + 3*x^6 + x^8 + x^10 + x^12) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(45 + 136*z + 179*z^2 + 127*z^3 + 51*z^4 + 11*z^5 + z^6),(125 + 320*z + 351*z^2 + 209*z^3 + 71*z^4 + 13*z^5 + z^6),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_1233321_2 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^2 + 3*x^4 + 3*x^6 + 3*x^8 + 2*x^10 + x^12) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(77 + 216*z + 259*z^2 + 167*z^3 + 61*z^4 + 12*z^5 + z^6),(93 + 240*z + 271*z^2 + 169*z^3 + 61*z^4 + 12*z^5 + z^6),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_1212101_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^2 + x^4 + 2*x^6 + x^8 + x^12) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(53 + 164*z + 217*z^2 + 152*z^3 + 59*z^4 + 12*z^5 + z^6),(85 + 228*z + 265*z^2 + 168*z^3 + 61*z^4 + 12*z^5 + z^6),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_1212201_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^2 + x^4 + 2*x^6 + 2*x^8 + x^12) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(69 + 196*z + 241*z^2 + 160*z^3 + 60*z^4 + 12*z^5 + z^6),(69 + 196*z + 241*z^2 + 160*z^3 + 60*z^4 + 12*z^5 + z^6),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_100223311_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^6 + 2*x^8 + 3*x^10 + 3*x^12 + x^14 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(181 + 734*z + 1318*z^2 + 1366*z^3 + 892*z^4 + 375*z^5 + 99*z^6 + 15*z^7 + z^8),(541 + 1842*z + 2846*z^2 + 2570*z^3 + 1472*z^4 + 545*z^5 + 127*z^6 + 17*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_102232311_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^4 + 2*x^6 + 3*x^8 + 2*x^10 + 3*x^12 + x^14 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(165 + 686*z + 1262*z^2 + 1334*z^3 + 883*z^4 + 374*z^5 + 99*z^6 + 15*z^7 + z^8),(589 + 1954*z + 2950*z^2 + 2618*z^3 + 1483*z^4 + 546*z^5 + 127*z^6 + 17*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_100122111_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + x^6 + 2*x^8 + 2*x^10 + x^12 + x^14 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(189 + 762*z + 1356*z^2 + 1391*z^3 + 900*z^4 + 376*z^5 + 99*z^6 + 15*z^7 + z^8),(469 + 1686*z + 2712*z^2 + 2513*z^3 + 1460*z^4 + 544*z^5 + 127*z^6 + 17*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_102132321_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^4 + x^6 + 3*x^8 + 2*x^10 + 3*x^12 + 2*x^14 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(141 + 570*z + 1028*z^2 + 1079*z^3 + 721*z^4 + 314*z^5 + 87*z^6 + 14*z^7 + z^8),(805 + 2710*z + 4048*z^2 + 3481*z^3 + 1881*z^4 + 654*z^5 + 143*z^6 + 18*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_102113111_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^4 + x^6 + x^8 + 3*x^10 + x^12 + x^14 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(173 + 714*z + 1300*z^2 + 1359*z^3 + 891*z^4 + 375*z^5 + 99*z^6 + 15*z^7 + z^8),(517 + 1798*z + 2816*z^2 + 2561*z^3 + 1471*z^4 + 545*z^5 + 127*z^6 + 17*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_102313201_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^4 + 3*x^6 + x^8 + 3*x^10 + 2*x^12 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(109 + 458*z + 868*z^2 + 959*z^3 + 671*z^4 + 303*z^5 + 86*z^6 + 14*z^7 + z^8),(709 + 2438*z + 3728*z^2 + 3281*z^3 + 1811*z^4 + 641*z^5 + 142*z^6 + 18*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_121123311_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^2 + x^4 + x^6 + 2*x^8 + 3*x^10 + 3*x^12 + x^14 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(177 + 726*z + 1313*z^2 + 1365*z^3 + 892*z^4 + 375*z^5 + 99*z^6 + 15*z^7 + z^8),(553 + 1858*z + 2853*z^2 + 2571*z^3 + 1472*z^4 + 545*z^5 + 127*z^6 + 17*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_123333321_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^2 + 3*x^4 + 3*x^6 + 3*x^8 + 3*x^10 + 3*x^12 + 2*x^14 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(129 + 534*z + 985*z^2 + 1053*z^3 + 713*z^4 + 313*z^5 + 87*z^6 + 14*z^7 + z^8),(889 + 2882*z + 4189*z^2 + 3539*z^3 + 1893*z^4 + 655*z^5 + 143*z^6 + 18*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_123312311_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^2 + 3*x^4 + 3*x^6 + x^8 + 2*x^10 + 3*x^12 + x^14 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(161 + 678*z + 1257*z^2 + 1333*z^3 + 883*z^4 + 374*z^5 + 99*z^6 + 15*z^7 + z^8),(601 + 1970*z + 2957*z^2 + 2619*z^3 + 1483*z^4 + 546*z^5 + 127*z^6 + 17*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_123013111_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^2 + 3*x^4 + x^8 + 3*x^10 + x^12 + x^14 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(169 + 706*z + 1295*z^2 + 1358*z^3 + 891*z^4 + 375*z^5 + 99*z^6 + 15*z^7 + z^8),(529 + 1814*z + 2823*z^2 + 2562*z^3 + 1471*z^4 + 545*z^5 + 127*z^6 + 17*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_123231201_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^2 + 3*x^4 + 2*x^6 + 3*x^8 + x^10 + 2*x^12 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(105 + 450*z + 863*z^2 + 958*z^3 + 671*z^4 + 303*z^5 + 86*z^6 + 14*z^7 + z^8),(721 + 2454*z + 3735*z^2 + 3282*z^3 + 1811*z^4 + 641*z^5 + 142*z^6 + 18*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_111021311_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + x^2 + x^4 + 2*x^8 + x^10 + 3*x^12 + x^14 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(179 + 731*z + 1317*z^2 + 1366*z^3 + 892*z^4 + 375*z^5 + 99*z^6 + 15*z^7 + z^8),(535 + 1837*z + 2845*z^2 + 2570*z^3 + 1472*z^4 + 545*z^5 + 127*z^6 + 17*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_113213321_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + x^2 + 3*x^4 + 2*x^6 + x^8 + 3*x^10 + 3*x^12 + 2*x^14 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(131 + 539*z + 989*z^2 + 1054*z^3 + 713*z^4 + 313*z^5 + 87*z^6 + 14*z^7 + z^8),(871 + 2861*z + 4181*z^2 + 3538*z^3 + 1893*z^4 + 655*z^5 + 143*z^6 + 18*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_113030311_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + x^2 + 3*x^4 + 3*x^8 + 3*x^12 + x^14 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(163 + 683*z + 1261*z^2 + 1334*z^3 + 883*z^4 + 374*z^5 + 99*z^6 + 15*z^7 + z^8),(583 + 1949*z + 2949*z^2 + 2618*z^3 + 1483*z^4 + 546*z^5 + 127*z^6 + 17*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_113232201_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + x^2 + 3*x^4 + 2*x^6 + 3*x^8 + 2*x^10 + 2*x^12 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(99 + 427*z + 829*z^2 + 934*z^3 + 663*z^4 + 302*z^5 + 86*z^6 + 14*z^7 + z^8),(775 + 2589*z + 3861*z^2 + 3338*z^3 + 1823*z^4 + 642*z^5 + 142*z^6 + 18*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_111110231_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + x^2 + x^4 + x^6 + x^8 + 2*x^12 + 3*x^14 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(203 + 823*z + 1459*z^2 + 1479*z^3 + 941*z^4 + 386*z^5 + 100*z^6 + 15*z^7 + z^8),(607 + 2065*z + 3135*z^2 + 2761*z^3 + 1541*z^4 + 558*z^5 + 128*z^6 + 17*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_111310321_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + x^2 + x^4 + 3*x^6 + x^8 + 3*x^12 + 2*x^14 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(139 + 567*z + 1027*z^2 + 1079*z^3 + 721*z^4 + 314*z^5 + 87*z^6 + 14*z^7 + z^8),(799 + 2705*z + 4047*z^2 + 3481*z^3 + 1881*z^4 + 654*z^5 + 143*z^6 + 18*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_111111111_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + x^2 + x^4 + x^6 + x^8 + x^10 + x^12 + x^14 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(171 + 711*z + 1299*z^2 + 1359*z^3 + 891*z^4 + 375*z^5 + 99*z^6 + 15*z^7 + z^8),(511 + 1793*z + 2815*z^2 + 2561*z^3 + 1471*z^4 + 545*z^5 + 127*z^6 + 17*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_111133321_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + x^2 + x^4 + x^6 + 3*x^8 + 3*x^10 + 3*x^12 + 2*x^14 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(299 + 1159*z + 1971*z^2 + 1919*z^3 + 1171*z^4 + 459*z^5 + 113*z^6 + 16*z^7 + z^8),(383 + 1345*z + 2143*z^2 + 2001*z^3 + 1191*z^4 + 461*z^5 + 113*z^6 + 16*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_111311201_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + x^2 + x^4 + 3*x^6 + x^8 + x^10 + 2*x^12 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(107 + 455*z + 867*z^2 + 959*z^3 + 671*z^4 + 303*z^5 + 86*z^6 + 14*z^7 + z^8),(703 + 2433*z + 3727*z^2 + 3281*z^3 + 1811*z^4 + 641*z^5 + 142*z^6 + 18*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_111132201_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + x^2 + x^4 + x^6 + 3*x^8 + 2*x^10 + 2*x^12 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(267 + 1047*z + 1811*z^2 + 1799*z^3 + 1121*z^4 + 448*z^5 + 112*z^6 + 16*z^7 + z^8),(287 + 1073*z + 1823*z^2 + 1801*z^3 + 1121*z^4 + 448*z^5 + 112*z^6 + 16*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_111332311_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + x^2 + x^4 + 3*x^6 + 3*x^8 + 2*x^10 + 3*x^12 + x^14 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(203 + 791*z + 1379*z^2 + 1399*z^3 + 901*z^4 + 376*z^5 + 99*z^6 + 15*z^7 + z^8),(479 + 1713*z + 2735*z^2 + 2521*z^3 + 1461*z^4 + 544*z^5 + 127*z^6 + 17*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_113321121_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + x^2 + 3*x^4 + 3*x^6 + 2*x^8 + x^10 + x^12 + 2*x^14 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(123 + 519*z + 971*z^2 + 1047*z^3 + 712*z^4 + 313*z^5 + 87*z^6 + 14*z^7 + z^8),(847 + 2817*z + 4151*z^2 + 3529*z^3 + 1892*z^4 + 655*z^5 + 143*z^6 + 18*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_113120111_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + x^2 + 3*x^4 + x^6 + 2*x^8 + x^12 + x^14 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(155 + 663*z + 1243*z^2 + 1327*z^3 + 882*z^4 + 374*z^5 + 99*z^6 + 15*z^7 + z^8),(559 + 1905*z + 2919*z^2 + 2609*z^3 + 1482*z^4 + 546*z^5 + 127*z^6 + 17*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_113322001_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + x^2 + 3*x^4 + 3*x^6 + 2*x^8 + 2*x^10 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(91 + 407*z + 811*z^2 + 927*z^3 + 662*z^4 + 302*z^5 + 86*z^6 + 14*z^7 + z^8),(751 + 2545*z + 3831*z^2 + 3329*z^3 + 1822*z^4 + 642*z^5 + 142*z^6 + 18*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_111221001_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + x^2 + x^4 + 2*x^6 + 2*x^8 + x^10 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(99 + 435*z + 849*z^2 + 952*z^3 + 670*z^4 + 303*z^5 + 86*z^6 + 14*z^7 + z^8),(679 + 2389*z + 3697*z^2 + 3272*z^3 + 1810*z^4 + 641*z^5 + 142*z^6 + 18*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_111022001_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + x^2 + x^4 + 2*x^8 + 2*x^10 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(259 + 1027*z + 1793*z^2 + 1792*z^3 + 1120*z^4 + 448*z^5 + 112*z^6 + 16*z^7 + z^8),(263 + 1029*z + 1793*z^2 + 1792*z^3 + 1120*z^4 + 448*z^5 + 112*z^6 + 16*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_111222111_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + x^2 + x^4 + 2*x^6 + 2*x^8 + 2*x^10 + x^12 + x^14 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(195 + 771*z + 1361*z^2 + 1392*z^3 + 900*z^4 + 376*z^5 + 99*z^6 + 15*z^7 + z^8),(455 + 1669*z + 2705*z^2 + 2512*z^3 + 1460*z^4 + 544*z^5 + 127*z^6 + 17*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_113031201_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + x^2 + 3*x^4 + 3*x^8 + x^10 + 2*x^12 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(243 + 979*z + 1737*z^2 + 1760*z^3 + 1111*z^4 + 447*z^5 + 112*z^6 + 16*z^7 + z^8),(311 + 1141*z + 1897*z^2 + 1840*z^3 + 1131*z^4 + 449*z^5 + 112*z^6 + 16*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_113233111_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + x^2 + 3*x^4 + 2*x^6 + 3*x^8 + 3*x^10 + x^12 + x^14 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(179 + 723*z + 1305*z^2 + 1360*z^3 + 891*z^4 + 375*z^5 + 99*z^6 + 15*z^7 + z^8),(503 + 1781*z + 2809*z^2 + 2560*z^3 + 1471*z^4 + 545*z^5 + 127*z^6 + 17*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_113232201_2 (x : Nat) (hx : 2 ≤ x) : Factors (1 + x^2 + 3*x^4 + 2*x^6 + 3*x^8 + 2*x^10 + 2*x^12 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(275 + 1059*z + 1817*z^2 + 1800*z^3 + 1121*z^4 + 448*z^5 + 112*z^6 + 16*z^7 + z^8),(279 + 1061*z + 1817*z^2 + 1800*z^3 + 1121*z^4 + 448*z^5 + 112*z^6 + 16*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_132010231_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 3*x^2 + 2*x^4 + x^8 + 2*x^12 + 3*x^14 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(199 + 815*z + 1454*z^2 + 1478*z^3 + 941*z^4 + 386*z^5 + 100*z^6 + 15*z^7 + z^8),(619 + 2081*z + 3142*z^2 + 2762*z^3 + 1541*z^4 + 558*z^5 + 128*z^6 + 17*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_132011111_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 3*x^2 + 2*x^4 + x^8 + x^10 + x^12 + x^14 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(167 + 703*z + 1294*z^2 + 1358*z^3 + 891*z^4 + 375*z^5 + 99*z^6 + 15*z^7 + z^8),(523 + 1809*z + 2822*z^2 + 2562*z^3 + 1471*z^4 + 545*z^5 + 127*z^6 + 17*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_100020301_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^8 + 3*x^12 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(217 + 888*z + 1598*z^2 + 1648*z^3 + 1062*z^4 + 436*z^5 + 111*z^6 + 16*z^7 + z^8),(361 + 1288*z + 2082*z^2 + 1968*z^3 + 1182*z^4 + 460*z^5 + 113*z^6 + 16*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_102030201_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^4 + 3*x^8 + 2*x^12 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(169 + 728*z + 1382*z^2 + 1496*z^3 + 1003*z^4 + 424*z^5 + 110*z^6 + 16*z^7 + z^8),(441 + 1512*z + 2346*z^2 + 2136*z^3 + 1243*z^4 + 472*z^5 + 114*z^6 + 16*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_101010101_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + x^4 + x^8 + x^12 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(205 + 860*z + 1575*z^2 + 1640*z^3 + 1061*z^4 + 436*z^5 + 111*z^6 + 16*z^7 + z^8),(341 + 1252*z + 2057*z^2 + 1960*z^3 + 1181*z^4 + 460*z^5 + 113*z^6 + 16*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_101030201_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + x^4 + 3*x^8 + 2*x^12 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(269 + 1052*z + 1815*z^2 + 1800*z^3 + 1121*z^4 + 448*z^5 + 112*z^6 + 16*z^7 + z^8),(277 + 1060*z + 1817*z^2 + 1800*z^3 + 1121*z^4 + 448*z^5 + 112*z^6 + 16*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_101232321_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + x^4 + 2*x^6 + 3*x^8 + 2*x^10 + 3*x^12 + 2*x^14 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(333 + 1244*z + 2055*z^2 + 1960*z^3 + 1181*z^4 + 460*z^5 + 113*z^6 + 16*z^7 + z^8),(341 + 1252*z + 2057*z^2 + 1960*z^3 + 1181*z^4 + 460*z^5 + 113*z^6 + 16*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_103020001_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 3*x^4 + 2*x^8 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(157 + 700*z + 1359*z^2 + 1488*z^3 + 1002*z^4 + 424*z^5 + 110*z^6 + 16*z^7 + z^8),(421 + 1476*z + 2321*z^2 + 2128*z^3 + 1242*z^4 + 472*z^5 + 114*z^6 + 16*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_100120121_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + x^6 + 2*x^8 + x^12 + 2*x^14 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(313 + 1204*z + 2026*z^2 + 1951*z^3 + 1180*z^4 + 460*z^5 + 113*z^6 + 16*z^7 + z^8),(329 + 1228*z + 2038*z^2 + 1953*z^3 + 1180*z^4 + 460*z^5 + 113*z^6 + 16*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_102111321_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^4 + x^6 + x^8 + x^10 + 3*x^12 + 2*x^14 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(297 + 1156*z + 1970*z^2 + 1919*z^3 + 1171*z^4 + 459*z^5 + 113*z^6 + 16*z^7 + z^8),(377 + 1340*z + 2142*z^2 + 2001*z^3 + 1191*z^4 + 461*z^5 + 113*z^6 + 16*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_102130311_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^4 + x^6 + 3*x^8 + 3*x^12 + x^14 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(201 + 788*z + 1378*z^2 + 1399*z^3 + 901*z^4 + 376*z^5 + 99*z^6 + 15*z^7 + z^8),(473 + 1708*z + 2734*z^2 + 2521*z^3 + 1461*z^4 + 544*z^5 + 127*z^6 + 17*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_102132321_2 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^4 + x^6 + 3*x^8 + 2*x^10 + 3*x^12 + 2*x^14 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(329 + 1236*z + 2050*z^2 + 1959*z^3 + 1181*z^4 + 460*z^5 + 113*z^6 + 16*z^7 + z^8),(345 + 1260*z + 2062*z^2 + 1961*z^3 + 1181*z^4 + 460*z^5 + 113*z^6 + 16*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_100010001_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + x^8 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(241 + 992*z + 1768*z^2 + 1784*z^3 + 1119*z^4 + 448*z^5 + 112*z^6 + 16*z^7 + z^8),(273 + 1056*z + 1816*z^2 + 1800*z^3 + 1121*z^4 + 448*z^5 + 112*z^6 + 16*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_100210121_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^6 + x^8 + x^12 + 2*x^14 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(305 + 1184*z + 2008*z^2 + 1944*z^3 + 1179*z^4 + 460*z^5 + 113*z^6 + 16*z^7 + z^8),(337 + 1248*z + 2056*z^2 + 1960*z^3 + 1181*z^4 + 460*z^5 + 113*z^6 + 16*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_100020001_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^8 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(257 + 1024*z + 1792*z^2 + 1792*z^3 + 1120*z^4 + 448*z^5 + 112*z^6 + 16*z^7 + z^8),(257 + 1024*z + 1792*z^2 + 1792*z^3 + 1120*z^4 + 448*z^5 + 112*z^6 + 16*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_100220111_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^6 + 2*x^8 + x^12 + x^14 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(193 + 768*z + 1360*z^2 + 1392*z^3 + 900*z^4 + 376*z^5 + 99*z^6 + 15*z^7 + z^8),(449 + 1664*z + 2704*z^2 + 2512*z^3 + 1460*z^4 + 544*z^5 + 127*z^6 + 17*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_100220121_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^6 + 2*x^8 + x^12 + 2*x^14 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(321 + 1216*z + 2032*z^2 + 1952*z^3 + 1180*z^4 + 460*z^5 + 113*z^6 + 16*z^7 + z^8),(321 + 1216*z + 2032*z^2 + 1952*z^3 + 1180*z^4 + 460*z^5 + 113*z^6 + 16*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_102231111_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^4 + 2*x^6 + 3*x^8 + x^10 + x^12 + x^14 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(177 + 720*z + 1304*z^2 + 1360*z^3 + 891*z^4 + 375*z^5 + 99*z^6 + 15*z^7 + z^8),(497 + 1776*z + 2808*z^2 + 2560*z^3 + 1471*z^4 + 545*z^5 + 127*z^6 + 17*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_102231321_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^4 + 2*x^6 + 3*x^8 + x^10 + 3*x^12 + 2*x^14 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(305 + 1168*z + 1976*z^2 + 1920*z^3 + 1171*z^4 + 459*z^5 + 113*z^6 + 16*z^7 + z^8),(369 + 1328*z + 2136*z^2 + 2000*z^3 + 1191*z^4 + 461*z^5 + 113*z^6 + 16*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_102030101_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^4 + 3*x^8 + x^12 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(209 + 864*z + 1576*z^2 + 1640*z^3 + 1061*z^4 + 436*z^5 + 111*z^6 + 16*z^7 + z^8),(337 + 1248*z + 2056*z^2 + 1960*z^3 + 1181*z^4 + 460*z^5 + 113*z^6 + 16*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_102030201_2 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^4 + 3*x^8 + 2*x^12 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(273 + 1056*z + 1816*z^2 + 1800*z^3 + 1121*z^4 + 448*z^5 + 112*z^6 + 16*z^7 + z^8),(273 + 1056*z + 1816*z^2 + 1800*z^3 + 1121*z^4 + 448*z^5 + 112*z^6 + 16*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_102232311_2 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^4 + 2*x^6 + 3*x^8 + 2*x^10 + 3*x^12 + x^14 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(209 + 800*z + 1384*z^2 + 1400*z^3 + 901*z^4 + 376*z^5 + 99*z^6 + 15*z^7 + z^8),(465 + 1696*z + 2728*z^2 + 2520*z^3 + 1461*z^4 + 544*z^5 + 127*z^6 + 17*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_102232321_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^4 + 2*x^6 + 3*x^8 + 2*x^10 + 3*x^12 + 2*x^14 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(337 + 1248*z + 2056*z^2 + 1960*z^3 + 1181*z^4 + 460*z^5 + 113*z^6 + 16*z^7 + z^8),(337 + 1248*z + 2056*z^2 + 1960*z^3 + 1181*z^4 + 460*z^5 + 113*z^6 + 16*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_123013321_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^2 + 3*x^4 + x^8 + 3*x^10 + 3*x^12 + 2*x^14 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(293 + 1148*z + 1965*z^2 + 1918*z^3 + 1171*z^4 + 459*z^5 + 113*z^6 + 16*z^7 + z^8),(389 + 1356*z + 2149*z^2 + 2002*z^3 + 1191*z^4 + 461*z^5 + 113*z^6 + 16*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_121121121_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^2 + x^4 + x^6 + 2*x^8 + x^10 + x^12 + 2*x^14 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(285 + 1128*z + 1947*z^2 + 1911*z^3 + 1170*z^4 + 459*z^5 + 113*z^6 + 16*z^7 + z^8),(365 + 1312*z + 2119*z^2 + 1993*z^3 + 1190*z^4 + 461*z^5 + 113*z^6 + 16*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_123310321_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^2 + 3*x^4 + 3*x^6 + x^8 + 3*x^12 + 2*x^14 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(269 + 1080*z + 1891*z^2 + 1879*z^3 + 1161*z^4 + 458*z^5 + 113*z^6 + 16*z^7 + z^8),(413 + 1424*z + 2223*z^2 + 2041*z^3 + 1201*z^4 + 462*z^5 + 113*z^6 + 16*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_123111201_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^2 + 3*x^4 + x^6 + x^8 + x^10 + 2*x^12 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(237 + 968*z + 1731*z^2 + 1759*z^3 + 1111*z^4 + 447*z^5 + 112*z^6 + 16*z^7 + z^8),(317 + 1152*z + 1903*z^2 + 1841*z^3 + 1131*z^4 + 449*z^5 + 112*z^6 + 16*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_123331111_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^2 + 3*x^4 + 3*x^6 + 3*x^8 + x^10 + x^12 + x^14 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(173 + 712*z + 1299*z^2 + 1359*z^3 + 891*z^4 + 375*z^5 + 99*z^6 + 15*z^7 + z^8),(509 + 1792*z + 2815*z^2 + 2561*z^3 + 1471*z^4 + 545*z^5 + 127*z^6 + 17*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_123333321_2 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^2 + 3*x^4 + 3*x^6 + 3*x^8 + 3*x^10 + 3*x^12 + 2*x^14 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(301 + 1160*z + 1971*z^2 + 1919*z^3 + 1171*z^4 + 459*z^5 + 113*z^6 + 16*z^7 + z^8),(381 + 1344*z + 2143*z^2 + 2001*z^3 + 1191*z^4 + 461*z^5 + 113*z^6 + 16*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_123132201_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^2 + 3*x^4 + x^6 + 3*x^8 + 2*x^10 + 2*x^12 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(269 + 1048*z + 1811*z^2 + 1799*z^3 + 1121*z^4 + 448*z^5 + 112*z^6 + 16*z^7 + z^8),(285 + 1072*z + 1823*z^2 + 1801*z^3 + 1121*z^4 + 448*z^5 + 112*z^6 + 16*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_121202121_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^2 + x^4 + 2*x^6 + 2*x^10 + x^12 + 2*x^14 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(293 + 1156*z + 1985*z^2 + 1936*z^3 + 1178*z^4 + 460*z^5 + 113*z^6 + 16*z^7 + z^8),(357 + 1284*z + 2081*z^2 + 1968*z^3 + 1182*z^4 + 460*z^5 + 113*z^6 + 16*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_121012001_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^2 + x^4 + x^8 + 2*x^10 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(245 + 996*z + 1769*z^2 + 1784*z^3 + 1119*z^4 + 448*z^5 + 112*z^6 + 16*z^7 + z^8),(277 + 1060*z + 1817*z^2 + 1800*z^3 + 1121*z^4 + 448*z^5 + 112*z^6 + 16*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_121232121_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^2 + x^4 + 2*x^6 + 3*x^8 + 2*x^10 + x^12 + 2*x^14 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(309 + 1188*z + 2009*z^2 + 1944*z^3 + 1179*z^4 + 460*z^5 + 113*z^6 + 16*z^7 + z^8),(341 + 1252*z + 2057*z^2 + 1960*z^3 + 1181*z^4 + 460*z^5 + 113*z^6 + 16*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_121021001_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^2 + x^4 + 2*x^8 + x^10 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(229 + 948*z + 1713*z^2 + 1752*z^3 + 1110*z^4 + 447*z^5 + 112*z^6 + 16*z^7 + z^8),(293 + 1108*z + 1873*z^2 + 1832*z^3 + 1130*z^4 + 449*z^5 + 112*z^6 + 16*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_121022001_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^2 + x^4 + 2*x^8 + 2*x^10 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(261 + 1028*z + 1793*z^2 + 1792*z^3 + 1120*z^4 + 448*z^5 + 112*z^6 + 16*z^7 + z^8),(261 + 1028*z + 1793*z^2 + 1792*z^3 + 1120*z^4 + 448*z^5 + 112*z^6 + 16*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_123231201_2 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^2 + 3*x^4 + 2*x^6 + 3*x^8 + x^10 + 2*x^12 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(245 + 980*z + 1737*z^2 + 1760*z^3 + 1111*z^4 + 447*z^5 + 112*z^6 + 16*z^7 + z^8),(309 + 1140*z + 1897*z^2 + 1840*z^3 + 1131*z^4 + 449*z^5 + 112*z^6 + 16*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_123232101_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^2 + 3*x^4 + 2*x^6 + 3*x^8 + 2*x^10 + x^12 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(213 + 868*z + 1577*z^2 + 1640*z^3 + 1061*z^4 + 436*z^5 + 111*z^6 + 16*z^7 + z^8),(341 + 1252*z + 2057*z^2 + 1960*z^3 + 1181*z^4 + 460*z^5 + 113*z^6 + 16*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem shape_123232201_1 (x : Nat) (hx : 2 ≤ x) : Factors (1 + 2*x^2 + 3*x^4 + 2*x^6 + 3*x^8 + 2*x^10 + 2*x^12 + x^16) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(277 + 1060*z + 1817*z^2 + 1800*z^3 + 1121*z^4 + 448*z^5 + 112*z^6 + 16*z^7 + z^8),(277 + 1060*z + 1817*z^2 + 1800*z^3 + 1121*z^4 + 448*z^5 + 112*z^6 + 16*z^7 + z^8),by omega,by omega,?_⟩
  rw [hz]
  grind only

end ProofNodes.Series
