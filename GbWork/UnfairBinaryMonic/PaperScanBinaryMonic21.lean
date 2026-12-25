import GbWork.UnfairBinaryMonic.PaperScanBinaryMonic12
import GbWork.UnfairBinaryMonic.PaperScanBinaryMonic13
import GbWork.UnfairBinaryMonic.PaperScanBinaryMonic14
import GbWork.UnfairBinaryMonic.PaperScanBinaryMonic16
import GbWork.UnfairBinaryMonic.PaperScanBinaryMonic17RP1c
import GbWork.UnfairBinaryMonic.PaperScanBinaryMonic18
import GbWork.UnfairBinaryMonic.PaperScanBinaryMonic19
import GbWork.UnfairBinaryMonic.PaperScanBinaryMonic20
open PaperScanDeg7Weld

/-- All degree-seven component theorems, supplied by the physically imported
olean modules (no hypotheses left). -/
def deg7Inputs : Deg7Inputs where
  cls := @PaperScanDeg7Class.end_diagonal_classification_poly_eight
  bin_norm := @PaperScanDeg7.binaryMonic_deg_seven_of_binary_normalized
  no_k3 := @PaperScanDeg7C.no_binary_shape_k3
  no_k4 := @PaperScanDeg7C.no_binary_shape_k4
  no_24 := @PaperScanDeg7G.no_binary_shape_24
  no_35 := @PaperScanDeg7G.no_binary_shape_35
  no_k5_high := @PaperScanDeg7H.no_binary_shape_k5_high
  no_k5_mid := @PaperScanDeg7H.no_binary_shape_k5_mid
  no_k5_lower := @PaperScanDeg7I.no_k5_lower
  no_k5_upper := @PaperScanDeg7IUpper.no_k5_upper
  no_k5_half := @PaperScanDeg7K.no_k5_at_half
  no_c2 := @PaperScanDeg7D.no_binary_shape_c2
  no_c3 := @PaperScanDeg7D.no_binary_shape_c3
  k2_dual := @PaperScanDeg7K.k2_dual
  deg6 := @PaperScanDeg6.binaryMonic_deg_six

/-- Degree-seven binary-factor theorem with every component discharged by
imported compiled modules. -/
theorem binaryMonic_deg_seven_unconditional
    (P Q : Polynomial ℝ) (hP : P.Monic) (hQ : Q.Monic)
    (hPdeg : P.natDegree = 7)
    (hPnn : ∀ i, 0 ≤ P.coeff i) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hR : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) :
    (∀ i, P.coeff i = 0 ∨ P.coeff i = 1) ∧
      (∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1) :=
  PaperScanDeg7Weld.binaryMonic_deg_seven deg7Inputs P Q hP hQ hPdeg hPnn hQnn hR

#print axioms binaryMonic_deg_seven_unconditional
