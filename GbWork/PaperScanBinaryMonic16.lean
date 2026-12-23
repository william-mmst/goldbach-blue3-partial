import Mathlib

open Polynomial

set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000

noncomputable section

namespace PaperScanDeg7I

private lemma pos_of_mul_pos {P c : ℝ} (hc : 0 < c) (h : 0 < c * P) : 0 < P := by nlinarith

private def prev (q : ℕ → ℝ) (d n : ℕ) : ℝ :=
  if d ≤ n then q (n - d) else 0

private lemma coeff_5 (Q : Polynomial ℝ) (t : ℝ) (n : ℕ) :
    ((X ^ 7 + C t * X ^ 5 + C 1) * Q).coeff n =
      Q.coeff n + t * prev Q.coeff 5 n + prev Q.coeff 7 n := by
  simp only [prev, add_mul, mul_assoc, coeff_add, coeff_C_mul,
    coeff_X_pow_mul', one_mul]
  split_ifs <;> ring


private lemma forced_val {q S : ℝ} (hq : 0 ≤ q) (hS : 0 < S)
    (h : q + S = 0 ∨ q + S = 1) : q = 1 - S := by
  rcases h with h | h <;> linarith

private lemma kill_gt {q S : ℝ} (hq : 0 ≤ q) (hS : 1 < S)
    (h : q + S = 0 ∨ q + S = 1) : False := by
  rcases h with h | h <;> linarith

private lemma step_pos {q S d : ℝ} (hq : 0 ≤ q) (h : q + S = 0 ∨ q + S = 1)
    (hS : S = d) (hd : 0 < d) : q = 1 - d := by
  rw [hS] at h; exact forced_val hq hd h

private lemma step_kill {q S d : ℝ} (hq : 0 ≤ q) (h : q + S = 0 ∨ q + S = 1)
    (hS : S = d) (hd : 1 < d) : False := by
  rw [hS] at h; exact kill_gt hq hd h

private lemma free_split {q S : ℝ} (h : q + S = 0 ∨ q + S = 1) (hS : S = 0) :
    q = 0 ∨ q = 1 := by
  rw [hS, add_zero] at h; exact h

def d0(x:ℝ):ℝ:=-10*x^3 + 6*x^2 - 2*x + 1
def d1(x:ℝ):ℝ:=-10*x^4 + 22*x^3 - 9*x^2 + 3*x
def d2(x:ℝ):ℝ:=-10*x^4 + 7*x^3 - 4*x^2 + 2*x
def d3(x:ℝ):ℝ:=-10*x^4 + 7*x^3 - 4*x^2 + 3*x
def d4(x:ℝ):ℝ:=-10*x^4 + 7*x^3 - 9*x^2 + 3*x
def d7(x:ℝ):ℝ:=-11*x^11 + 10*x^10 - 9*x^9 + 8*x^8 - 7*x^7 + 6*x^6 - 5*x^5 - 115*x^4 + 50*x^3 - 16*x^2 + 4*x
def d8(x:ℝ):ℝ:=-11*x^11 + 10*x^10 - 9*x^9 + 8*x^8 - 7*x^7 + 6*x^6 - 5*x^5 - 60*x^4 + 40*x^3 - 16*x^2 + 4*x
def d10(x:ℝ):ℝ:=-11*x^4 + 7*x^3 - 4*x^2 + 2*x
def d11(x:ℝ):ℝ:=-120*x^6 + 85*x^5 - 46*x^4 + 22*x^3 - 9*x^2 + 3*x
def d12(x:ℝ):ℝ:=-13*x^13 + 12*x^12 - 11*x^11 + 10*x^10 - 9*x^9 + 8*x^8 - 7*x^7 - 582*x^6 + 296*x^5 - 130*x^4 + 50*x^3 - 16*x^2 + 4*x
def d14(x:ℝ):ℝ:=-13*x^3 + 6*x^2 - 2*x + 1
def d17(x:ℝ):ℝ:=-147*x^6 + 86*x^5 - 46*x^4 + 22*x^3 - 9*x^2 + 3*x
def d18(x:ℝ):ℝ:=-15*x^15 + 14*x^14 - 13*x^13 + 12*x^12 - 11*x^11 + 10*x^10 - 9*x^9 - 2038*x^8 + 1163*x^7 - 610*x^6 + 296*x^5 - 130*x^4 + 50*x^3 - 16*x^2 + 2*x + 1
def d19(x:ℝ):ℝ:=-164*x^9 + 128*x^8 - 91*x^7 + 62*x^6 - 40*x^5 + 24*x^4 - 13*x^3 + 3*x^2
def d21(x:ℝ):ℝ:=-174*x^9 + 128*x^8 - 91*x^7 + 62*x^6 - 40*x^5 + 24*x^4 - 13*x^3 - 10*x^2 + 5*x
def d23(x:ℝ):ℝ:=-21*x^6 + 16*x^5 - 11*x^4 + 7*x^3 - 4*x^2 + 2*x
def d25(x:ℝ):ℝ:=-22*x^6 + 16*x^5 - 11*x^4 + 7*x^3 - 4*x^2 + 2*x
def d27(x:ℝ):ℝ:=-297*x^11 + 230*x^10 - 174*x^9 + 128*x^8 - 91*x^7 + 62*x^6 - 40*x^5 - 225*x^4 + 95*x^3 - 25*x^2 + 5*x
def d28(x:ℝ):ℝ:=-3*x^2 + 2*x
def d29(x:ℝ):ℝ:=-3*x^2 + 3*x
def d30(x:ℝ):ℝ:=-3*x^3 + 2*x^2
def d31(x:ℝ):ℝ:=-3*x^3 + 2*x^2 - 2*x + 1
def d32(x:ℝ):ℝ:=-3*x^3 + 2*x^2 - x + 1
def d33(x:ℝ):ℝ:=-3*x^3 + 6*x^2 - 2*x + 1
def d35(x:ℝ):ℝ:=-31*x^4 + 21*x^3 - 9*x^2 + 3*x
def d36(x:ℝ):ℝ:=-322*x^8 + 238*x^7 - 148*x^6 + 86*x^5 - 46*x^4 + 22*x^3 - 9*x^2 + 3*x
def d37(x:ℝ):ℝ:=-34*x^5 + 24*x^4 - 13*x^3 + 6*x^2 - 2*x + 1
def d38(x:ℝ):ℝ:=-35*x^4 + 22*x^3 - 9*x^2 + 3*x
def d39(x:ℝ):ℝ:=-35*x^5 + 24*x^4 - 13*x^3 + 6*x^2 - 2*x + 1
def d40(x:ℝ):ℝ:=-36*x^8 + 29*x^7 - 22*x^6 + 16*x^5 - 11*x^4 + 7*x^3 - 4*x^2 + 2*x
def d41(x:ℝ):ℝ:=-36*x^8 + 29*x^7 - 22*x^6 + 16*x^5 - 11*x^4 + 7*x^3 - 4*x^2 + x + 1
def d43(x:ℝ):ℝ:=-366*x^8 + 239*x^7 - 148*x^6 + 86*x^5 - 46*x^4 + 22*x^3 - 9*x^2 + x + 1
def d44(x:ℝ):ℝ:=-37*x^8 + 29*x^7 - 22*x^6 + 16*x^5 - 11*x^4 + 7*x^3 - 4*x^2 + 1
def d45(x:ℝ):ℝ:=-4*x^2 + 2*x
def d46(x:ℝ):ℝ:=-40*x^5 + 24*x^4 - 13*x^3 + 6*x^2 - 2*x + 1
def d48(x:ℝ):ℝ:=-45*x^4 + 22*x^3 - 9*x^2 + 3*x
def d50(x:ℝ):ℝ:=-5*x^2 + 3*x
def d51(x:ℝ):ℝ:=-5*x^5 + 24*x^4 - 13*x^3 + 6*x^2 - 2*x + 1
def d52(x:ℝ):ℝ:=-5*x^5 + 4*x^4 - 13*x^3 + 6*x^2 - 2*x + 1
def d53(x:ℝ):ℝ:=-5*x^5 + 4*x^4 - 3*x^3 + 2*x^2
def d54(x:ℝ):ℝ:=-5*x^5 + 4*x^4 - 3*x^3 + 2*x^2 - 2*x + 1
def d55(x:ℝ):ℝ:=-5*x^5 + 4*x^4 - 3*x^3 + 2*x^2 - x + 1
def d56(x:ℝ):ℝ:=-5*x^5 + 4*x^4 - 3*x^3 + 6*x^2 - 2*x + 1
def d59(x:ℝ):ℝ:=-55*x^10 + 46*x^9 - 37*x^8 + 29*x^7 - 22*x^6 + 16*x^5 - 11*x^4 - 14*x^3 + 10*x^2 - 4*x + 1
def d61(x:ℝ):ℝ:=-56*x^10 + 46*x^9 - 37*x^8 + 29*x^7 - 22*x^6 + 16*x^5 - 11*x^4 - 50*x^3 + 20*x^2 - 4*x + 1
def d64(x:ℝ):ℝ:=-7*x^7 + 6*x^6 - 5*x^5 + 4*x^4 - 3*x^3 + 2*x^2
def d66(x:ℝ):ℝ:=-7*x^7 + 6*x^6 - 5*x^5 + 4*x^4 - 3*x^3 + 2*x^2 - x + 1
def d70(x:ℝ):ℝ:=-79*x^12 + 67*x^11 - 56*x^10 + 46*x^9 - 37*x^8 + 29*x^7 - 22*x^6 - 440*x^5 + 200*x^4 - 70*x^3 + 20*x^2 - 4*x + 1
def d71(x:ℝ):ℝ:=-8*x^2 + 3*x
def d72(x:ℝ):ℝ:=-83*x^7 + 62*x^6 - 40*x^5 + 24*x^4 - 13*x^3 + 6*x^2 - 2*x + 1
def d73(x:ℝ):ℝ:=-9*x^3 + 6*x^2 - 2*x + 1
def d75(x:ℝ):ℝ:=-9*x^9 + 8*x^8 - 7*x^7 + 6*x^6 - 5*x^5 + 4*x^4 - 3*x^3 - 10*x^2 + 4*x
def d77(x:ℝ):ℝ:=-9*x^9 + 8*x^8 - 7*x^7 + 6*x^6 - 5*x^5 + 4*x^4 - 3*x^3 - x^2 + x
def d79(x:ℝ):ℝ:=-91*x^7 + 62*x^6 - 40*x^5 + 24*x^4 - 13*x^3 + 6*x^2 - 2*x + 1
def d81(x:ℝ):ℝ:=-x^10 + x^9 - x^8 + x^7 - x^6 + x^5 - x^4 - 14*x^3 + 9*x^2 - 3*x + 1
def d83(x:ℝ):ℝ:=-x^10 + x^9 - x^8 + x^7 - x^6 + x^5 - x^4 - 30*x^3 + 12*x^2 - 3*x + 1
def d86(x:ℝ):ℝ:=-x^12 + x^11 - x^10 + x^9 - x^8 + x^7 - x^6 - 110*x^5 + 75*x^4 - 34*x^3 + 12*x^2 - 3*x + 1
def d87(x:ℝ):ℝ:=-x^12 + x^11 - x^10 + x^9 - x^8 + x^7 - x^6 - 160*x^5 + 80*x^4 - 34*x^3 + 12*x^2 - 3*x + 1
def d90(x:ℝ):ℝ:=-x^14 + x^13 - x^12 + x^11 - x^10 + x^9 - x^8 - 545*x^7 + 314*x^6 - 166*x^5 + 80*x^4 - 34*x^3 + 12*x^2 - 3*x + 1
def d93(x:ℝ):ℝ:=-x^2 + 2*x
def d94(x:ℝ):ℝ:=-x^2 + x
def d95(x:ℝ):ℝ:=-x^2 + x + 1
def d97(x:ℝ):ℝ:=-x^4 + 7*x^3 - 4*x^2 + 2*x
def d98(x:ℝ):ℝ:=-x^4 + x^3 + 3*x^2 - 2*x + 1
def d99(x:ℝ):ℝ:=-x^4 + x^3 - 4*x^2 + 2*x
def d100(x:ℝ):ℝ:=-x^4 + x^3 - x^2 + 1
def d101(x:ℝ):ℝ:=-x^4 + x^3 - x^2 + 2*x
def d102(x:ℝ):ℝ:=-x^4 + x^3 - x^2 + x
def d103(x:ℝ):ℝ:=-x^4 + x^3 - x^2 + x + 1
def d105(x:ℝ):ℝ:=-x^6 + 16*x^5 - 11*x^4 + 7*x^3 - 4*x^2 + 2*x
def d106(x:ℝ):ℝ:=-x^6 + x^5 - 11*x^4 + 7*x^3 - 4*x^2 + 2*x
def d107(x:ℝ):ℝ:=-x^6 + x^5 - x^4 + 7*x^3 - 4*x^2 + 2*x
def d108(x:ℝ):ℝ:=-x^6 + x^5 - x^4 + x^3 + 3*x^2 - 2*x + 1
def d109(x:ℝ):ℝ:=-x^6 + x^5 - x^4 + x^3 - 4*x^2 + 2*x
def d110(x:ℝ):ℝ:=-x^6 + x^5 - x^4 + x^3 - x^2 + 1
def d111(x:ℝ):ℝ:=-x^6 + x^5 - x^4 + x^3 - x^2 + 2*x
def d112(x:ℝ):ℝ:=-x^6 + x^5 - x^4 + x^3 - x^2 + x
def d113(x:ℝ):ℝ:=-x^6 + x^5 - x^4 + x^3 - x^2 + x + 1
def d116(x:ℝ):ℝ:=-x^8 + 29*x^7 - 22*x^6 + 16*x^5 - 11*x^4 + 7*x^3 - 4*x^2 + x + 1
def d117(x:ℝ):ℝ:=-x^8 + x^7 - 22*x^6 + 16*x^5 - 11*x^4 + 7*x^3 - 4*x^2 + x + 1
def d118(x:ℝ):ℝ:=-x^8 + x^7 - x^6 + 16*x^5 - 11*x^4 + 7*x^3 - 4*x^2 + x + 1
def d119(x:ℝ):ℝ:=-x^8 + x^7 - x^6 + x^5 - 11*x^4 + 7*x^3 - 4*x^2 + x + 1
def d120(x:ℝ):ℝ:=-x^8 + x^7 - x^6 + x^5 - x^4 + 7*x^3 - 4*x^2 + x + 1
def d121(x:ℝ):ℝ:=-x^8 + x^7 - x^6 + x^5 - x^4 + x^3 + 3*x^2 - 3*x + 1
def d122(x:ℝ):ℝ:=-x^8 + x^7 - x^6 + x^5 - x^4 + x^3 - 4*x^2 + x + 1
def d123(x:ℝ):ℝ:=-x^8 + x^7 - x^6 + x^5 - x^4 + x^3 - x^2 + 1
def d124(x:ℝ):ℝ:=-x^8 + x^7 - x^6 + x^5 - x^4 + x^3 - x^2 + x
def d125(x:ℝ):ℝ:=-x^8 + x^7 - x^6 + x^5 - x^4 + x^3 - x^2 + x + 1
def d126(x:ℝ):ℝ:=-x^8 + x^7 - x^6 + x^5 - x^4 + x^3 - x^2 - x + 1
def d129(x:ℝ):ℝ:=1
def d130(x:ℝ):ℝ:=-2*x + 1
def d131(x:ℝ):ℝ:=-x + 1
def d132(x:ℝ):ℝ:=-x^2 + 1
def d135(x:ℝ):ℝ:=10*x^10 - 9*x^9 + 8*x^8 - 7*x^7 + 6*x^6 - 5*x^5 + 4*x^4 + 15*x^3 - 10*x^2 + 4*x
def d136(x:ℝ):ℝ:=10*x^10 - 9*x^9 + 8*x^8 - 7*x^7 + 6*x^6 - 5*x^5 + 4*x^4 + 40*x^3 - 16*x^2 + 4*x
def d138(x:ℝ):ℝ:=119*x^8 - 91*x^7 + 62*x^6 - 40*x^5 + 24*x^4 - 13*x^3 + 6*x^2 - 2*x + 1
def d139(x:ℝ):ℝ:=12*x^12 - 11*x^11 + 10*x^10 - 9*x^9 + 8*x^8 - 7*x^7 + 6*x^6 + 170*x^5 - 115*x^4 + 50*x^3 - 16*x^2 + 4*x
def d140(x:ℝ):ℝ:=12*x^12 - 11*x^11 + 10*x^10 - 9*x^9 + 8*x^8 - 7*x^7 + 6*x^6 + 275*x^5 - 130*x^4 + 50*x^3 - 16*x^2 + 4*x
def d142(x:ℝ):ℝ:=12*x^3 - 8*x^2 + 3*x
def d144(x:ℝ):ℝ:=128*x^8 - 91*x^7 + 62*x^6 - 40*x^5 + 24*x^4 - 13*x^3 + 6*x^2
def d146(x:ℝ):ℝ:=14*x^14 - 13*x^13 + 12*x^12 - 11*x^11 + 10*x^10 - 9*x^9 + 8*x^8 + 1127*x^7 - 610*x^6 + 296*x^5 - 130*x^4 + 50*x^3 - 16*x^2 + 4*x
def d147(x:ℝ):ℝ:=15*x^3 - 9*x^2 + 3*x
def d148(x:ℝ):ℝ:=15*x^5 - 11*x^4 + 7*x^3 - 4*x^2 + 2*x
def d152(x:ℝ):ℝ:=16*x^5 - 11*x^4 + 7*x^3 - 4*x^2 + 2*x
def d154(x:ℝ):ℝ:=19*x^4 - 13*x^3 + 6*x^2 - 2*x + 1
def d156(x:ℝ):ℝ:=2*x
def d157(x:ℝ):ℝ:=2*x^2
def d158(x:ℝ):ℝ:=2*x^2 - 2*x + 1
def d159(x:ℝ):ℝ:=2*x^2 - x + 1
def d161(x:ℝ):ℝ:=20*x^4 - 13*x^3 + 6*x^2 - 2*x + 1
def d162(x:ℝ):ℝ:=203*x^7 - 147*x^6 + 86*x^5 - 46*x^4 + 22*x^3 - 9*x^2 + 3*x
def d163(x:ℝ):ℝ:=21*x^3 - 9*x^2 + 3*x
def d164(x:ℝ):ℝ:=230*x^10 - 174*x^9 + 128*x^8 - 91*x^7 + 62*x^6 - 40*x^5 + 24*x^4 + 60*x^3 - 25*x^2 + 5*x
def d165(x:ℝ):ℝ:=238*x^7 - 148*x^6 + 86*x^5 - 46*x^4 + 22*x^3 - 9*x^2 + 3*x
def d166(x:ℝ):ℝ:=24*x^4 - 13*x^3 + 6*x^2 - 2*x + 1
def d167(x:ℝ):ℝ:=28*x^7 - 22*x^6 + 16*x^5 - 11*x^4 + 7*x^3 - 4*x^2 + 2*x
def d169(x:ℝ):ℝ:=29*x^7 - 22*x^6 + 16*x^5 - 11*x^4 + 7*x^3 - 4*x^2 + 2*x
def d170(x:ℝ):ℝ:=3*x^2 - 2*x + 1
def d173(x:ℝ):ℝ:=4*x^2 - 2*x + 1
def d175(x:ℝ):ℝ:=4*x^4 - 13*x^3 + 6*x^2 - 2*x + 1
def d176(x:ℝ):ℝ:=4*x^4 - 3*x^3 + 2*x^2
def d177(x:ℝ):ℝ:=4*x^4 - 3*x^3 + 2*x^2 - 2*x + 1
def d178(x:ℝ):ℝ:=4*x^4 - 3*x^3 + 2*x^2 - x + 1
def d179(x:ℝ):ℝ:=4*x^4 - 3*x^3 + 6*x^2 - 2*x + 1
def d181(x:ℝ):ℝ:=45*x^9 - 37*x^8 + 29*x^7 - 22*x^6 + 16*x^5 - 11*x^4 + 7*x^3 - x^2 + 1
def d182(x:ℝ):ℝ:=46*x^9 - 37*x^8 + 29*x^7 - 22*x^6 + 16*x^5 - 11*x^4 + 7*x^3 + 10*x^2 - 4*x + 1
def d183(x:ℝ):ℝ:=486*x^9 - 366*x^8 + 239*x^7 - 148*x^6 + 86*x^5 - 46*x^4 + 22*x^3 - 6*x^2 + x + 1
def d184(x:ℝ):ℝ:=540*x^9 - 367*x^8 + 239*x^7 - 148*x^6 + 86*x^5 - 46*x^4 + 22*x^3 + 9*x^2 - 5*x + 1
def d185(x:ℝ):ℝ:=55*x^6 - 40*x^5 + 24*x^4 - 13*x^3 + 6*x^2 - 2*x + 1
def d188(x:ℝ):ℝ:=6*x^2 - 2*x + 1
def d189(x:ℝ):ℝ:=6*x^3 - 4*x^2 + 2*x
def d190(x:ℝ):ℝ:=6*x^3 - 4*x^2 + 3*x
def d191(x:ℝ):ℝ:=6*x^3 - 9*x^2 + 3*x
def d194(x:ℝ):ℝ:=6*x^6 - 5*x^5 + 4*x^4 - 3*x^3 + 2*x^2
def d195(x:ℝ):ℝ:=6*x^6 - 5*x^5 + 4*x^4 - 3*x^3 + 2*x^2 - x + 1
def d197(x:ℝ):ℝ:=62*x^6 - 40*x^5 + 24*x^4 - 13*x^3 + 6*x^2 - 2*x + 1
def d198(x:ℝ):ℝ:=65*x^5 - 45*x^4 + 22*x^3 - 9*x^2 + 3*x
def d200(x:ℝ):ℝ:=67*x^11 - 56*x^10 + 46*x^9 - 37*x^8 + 29*x^7 - 22*x^6 + 16*x^5 + 165*x^4 - 70*x^3 + 20*x^2 - 4*x + 1
def d201(x:ℝ):ℝ:=7*x^3 - 4*x^2 + 2*x
def d204(x:ℝ):ℝ:=8*x^8 - 7*x^7 + 6*x^6 - 5*x^5 + 4*x^4 - 3*x^3 + 2*x^2
def d205(x:ℝ):ℝ:=8*x^8 - 7*x^7 + 6*x^6 - 5*x^5 + 4*x^4 - 3*x^3 + 2*x^2 + x
def d206(x:ℝ):ℝ:=8*x^8 - 7*x^7 + 6*x^6 - 5*x^5 + 4*x^4 - 3*x^3 + 2*x^2 - x + 1
def d209(x:ℝ):ℝ:=85*x^5 - 46*x^4 + 22*x^3 - 9*x^2 + 3*x
def d211(x:ℝ):ℝ:=x
def d212(x:ℝ):ℝ:=x + 1
def d215(x:ℝ):ℝ:=x^11 - x^10 + x^9 - x^8 + x^7 - x^6 + x^5 + 45*x^4 - 30*x^3 + 12*x^2 - 3*x + 1
def d217(x:ℝ):ℝ:=x^11 - x^10 + x^9 - x^8 + x^7 - x^6 + x^5 + 75*x^4 - 34*x^3 + 12*x^2 - 3*x + 1
def d219(x:ℝ):ℝ:=x^13 - x^12 + x^11 - x^10 + x^9 - x^8 + x^7 + 230*x^6 - 160*x^5 + 80*x^4 - 34*x^3 + 12*x^2 - 3*x + 1
def d220(x:ℝ):ℝ:=x^13 - x^12 + x^11 - x^10 + x^9 - x^8 + x^7 + 307*x^6 - 166*x^5 + 80*x^4 - 34*x^3 + 12*x^2 - 3*x + 1
def d222(x:ℝ):ℝ:=x^15 - x^14 + x^13 - x^12 + x^11 - x^10 + x^9 + 911*x^8 - 553*x^7 + 314*x^6 - 166*x^5 + 80*x^4 - 34*x^3 + 12*x^2 - x
def d225(x:ℝ):ℝ:=x^3 + 3*x^2 - 2*x + 1
def d226(x:ℝ):ℝ:=x^3 - 4*x^2 + 2*x
def d227(x:ℝ):ℝ:=x^3 - x^2 + 1
def d228(x:ℝ):ℝ:=x^3 - x^2 + 2*x
def d229(x:ℝ):ℝ:=x^3 - x^2 + x
def d230(x:ℝ):ℝ:=x^3 - x^2 + x + 1
def d232(x:ℝ):ℝ:=x^5 - 11*x^4 + 7*x^3 - 4*x^2 + 2*x
def d233(x:ℝ):ℝ:=x^5 - x^4 + 7*x^3 - 4*x^2 + 2*x
def d234(x:ℝ):ℝ:=x^5 - x^4 + x^3 + 3*x^2 - 2*x + 1
def d235(x:ℝ):ℝ:=x^5 - x^4 + x^3 - 4*x^2 + 2*x
def d236(x:ℝ):ℝ:=x^5 - x^4 + x^3 - x^2 + 1
def d237(x:ℝ):ℝ:=x^5 - x^4 + x^3 - x^2 + 2*x
def d238(x:ℝ):ℝ:=x^5 - x^4 + x^3 - x^2 + x
def d239(x:ℝ):ℝ:=x^5 - x^4 + x^3 - x^2 + x + 1
def d241(x:ℝ):ℝ:=x^7 - 22*x^6 + 16*x^5 - 11*x^4 + 7*x^3 - 4*x^2 + 2*x
def d242(x:ℝ):ℝ:=x^7 - x^6 + 16*x^5 - 11*x^4 + 7*x^3 - 4*x^2 + 2*x
def d244(x:ℝ):ℝ:=x^7 - x^6 + x^5 - 11*x^4 + 7*x^3 - 4*x^2 + 2*x
def d245(x:ℝ):ℝ:=x^7 - x^6 + x^5 - x^4 + 7*x^3 - 4*x^2 + 2*x
def d246(x:ℝ):ℝ:=x^7 - x^6 + x^5 - x^4 + x^3 + 3*x^2 - 2*x + 1
def d247(x:ℝ):ℝ:=x^7 - x^6 + x^5 - x^4 + x^3 - 4*x^2 + 2*x
def d248(x:ℝ):ℝ:=x^7 - x^6 + x^5 - x^4 + x^3 - x^2 + 1
def d249(x:ℝ):ℝ:=x^7 - x^6 + x^5 - x^4 + x^3 - x^2 + 2*x
def d250(x:ℝ):ℝ:=x^7 - x^6 + x^5 - x^4 + x^3 - x^2 + x
def d251(x:ℝ):ℝ:=x^7 - x^6 + x^5 - x^4 + x^3 - x^2 + x + 1
def d256(x:ℝ):ℝ:=x^9 - x^8 + x^7 - x^6 + x^5 - x^4 + x^3 + 2*x^2 - x + 1
def d257(x:ℝ):ℝ:=x^9 - x^8 + x^7 - x^6 + x^5 - x^4 + x^3 + 5*x^2 - 3*x + 1
def d258(x:ℝ):ℝ:=x^9 - x^8 + x^7 - x^6 + x^5 - x^4 + x^3 + 9*x^2 - 3*x + 1
private lemma i0 (t : ℝ) : t * 0 + 0 = 0 := by ring
private lemma i1 (t : ℝ) : t * 1 + 0 = d211 t := by unfold d211; ring
private lemma i2 (t : ℝ) : t * 0 + 1 = d129 t := by unfold d129; ring
private lemma i3 (t : ℝ) : t * (1 - d211 t) + 0 = d94 t := by unfold d211 d94; ring
private lemma i4 (t : ℝ) : t * (1 - d129 t) + (1 - d211 t) = d131 t := by unfold d129 d131 d211; ring
private lemma i5 (t : ℝ) : t * 0 + (1 - d129 t) = 0 := by unfold d129; ring
private lemma i6 (t : ℝ) : t * (1 - d94 t) + 0 = d229 t := by unfold d229 d94; ring
private lemma i7 (t : ℝ) : t * (1 - d131 t) + (1 - d94 t) = d159 t := by unfold d131 d159 d94; ring
private lemma i8 (t : ℝ) : t * 0 + (1 - d131 t) = d211 t := by unfold d131 d211; ring
private lemma i9 (t : ℝ) : t * (1 - d229 t) + 0 = d102 t := by unfold d102 d229; ring
private lemma i10 (t : ℝ) : t * (1 - d159 t) + (1 - d229 t) = d32 t := by unfold d159 d229 d32; ring
private lemma i11 (t : ℝ) : t * (1 - d211 t) + (1 - d159 t) = d28 t := by unfold d159 d211 d28; ring
private lemma i12 (t : ℝ) : t * (1 - d102 t) + 0 = d238 t := by unfold d102 d238; ring
private lemma i13 (t : ℝ) : t * 0 + (1 - d211 t) = d131 t := by unfold d131 d211; ring
private lemma i14 (t : ℝ) : t * (1 - d32 t) + (1 - d102 t) = d178 t := by unfold d102 d178 d32; ring
private lemma i15 (t : ℝ) : t * (1 - d28 t) + (1 - d32 t) = d189 t := by unfold d189 d28 d32; ring
private lemma i16 (t : ℝ) : t * (1 - d238 t) + 0 = d112 t := by unfold d112 d238; ring
private lemma i17 (t : ℝ) : t * (1 - d131 t) + (1 - d28 t) = d173 t := by unfold d131 d173 d28; ring
private lemma i18 (t : ℝ) : t * (1 - d178 t) + (1 - d238 t) = d55 t := by unfold d178 d238 d55; ring
private lemma i19 (t : ℝ) : t * (1 - d189 t) + (1 - d178 t) = d2 t := by unfold d178 d189 d2; ring
private lemma i20 (t : ℝ) : t * (1 - d112 t) + 0 = d250 t := by unfold d112 d250; ring
private lemma i21 (t : ℝ) : t * (1 - d173 t) + (1 - d189 t) = d0 t := by unfold d0 d173 d189; ring
private lemma i22 (t : ℝ) : t * (1 - d55 t) + (1 - d112 t) = d195 t := by unfold d112 d195 d55; ring
private lemma i23 (t : ℝ) : t * (1 - d211 t) + (1 - d173 t) = d50 t := by unfold d173 d211 d50; ring
private lemma i24 (t : ℝ) : t * (1 - d2 t) + (1 - d55 t) = d148 t := by unfold d148 d2 d55; ring
private lemma i25 (t : ℝ) : t * (1 - d250 t) + (1 - d211 t) = d123 t := by unfold d123 d211 d250; ring
private lemma i26 (t : ℝ) : t * (1 - d0 t) + (1 - d2 t) = d161 t := by unfold d0 d161 d2; ring
private lemma i27 (t : ℝ) : t * (1 - d195 t) + (1 - d250 t) = d66 t := by unfold d195 d250 d66; ring
private lemma i28 (t : ℝ) : t * (1 - d50 t) + (1 - d0 t) = d147 t := by unfold d0 d147 d50; ring
private lemma i29 (t : ℝ) : t * (1 - d148 t) + (1 - d195 t) = d23 t := by unfold d148 d195 d23; ring
private lemma i30 (t : ℝ) : t * (1 - d123 t) + (1 - d50 t) = d257 t := by unfold d123 d257 d50; ring
private lemma i31 (t : ℝ) : t * (1 - d161 t) + (1 - d148 t) = d39 t := by unfold d148 d161 d39; ring
private lemma i32 (t : ℝ) : t * (1 - d66 t) + (1 - d123 t) = d204 t := by unfold d123 d204 d66; ring
private lemma i33 (t : ℝ) : t * (1 - d147 t) + (1 - d161 t) = d38 t := by unfold d147 d161 d38; ring
private lemma i34 (t : ℝ) : t * (1 - d23 t) + (1 - d66 t) = d167 t := by unfold d167 d23 d66; ring
private lemma i35 (t : ℝ) : t * (1 - d167 t) + (1 - d204 t) = d41 t := by unfold d167 d204 d41; ring
private lemma i36 (t : ℝ) : t * (1 - d112 t) + 1 = d251 t := by unfold d112 d251; ring
private lemma i37 (t : ℝ) : t * (1 - d238 t) + 1 = d113 t := by unfold d113 d238; ring
private lemma i38 (t : ℝ) : t * 1 + (1 - d211 t) = d129 t := by unfold d129 d211; ring
private lemma i39 (t : ℝ) : t * (1 - d129 t) + (1 - d28 t) = d170 t := by unfold d129 d170 d28; ring
private lemma i40 (t : ℝ) : t * (1 - d129 t) + (1 - d129 t) = 0 := by unfold d129; ring
private lemma i41 (t : ℝ) : t * (1 - d112 t) + (1 - d129 t) = d250 t := by unfold d112 d129 d250; ring
private lemma i42 (t : ℝ) : t * (1 - d170 t) + (1 - d189 t) = d73 t := by unfold d170 d189 d73; ring
private lemma i43 (t : ℝ) : t * 0 + (1 - d170 t) = d28 t := by unfold d170 d28; ring
private lemma i44 (t : ℝ) : t * (1 - d250 t) + 0 = d124 t := by unfold d124 d250; ring
private lemma i45 (t : ℝ) : t * (1 - d73 t) + (1 - d2 t) = d154 t := by unfold d154 d2 d73; ring
private lemma i46 (t : ℝ) : t * (1 - d28 t) + (1 - d73 t) = d142 t := by unfold d142 d28 d73; ring
private lemma i47 (t : ℝ) : t * (1 - d124 t) + (1 - d28 t) = d256 t := by unfold d124 d256 d28; ring
private lemma i48 (t : ℝ) : t * (1 - d154 t) + (1 - d148 t) = d37 t := by unfold d148 d154 d37; ring
private lemma i49 (t : ℝ) : t * (1 - d66 t) + (1 - d124 t) = d206 t := by unfold d124 d206 d66; ring
private lemma i50 (t : ℝ) : t * (1 - d142 t) + (1 - d154 t) = d35 t := by unfold d142 d154 d35; ring
private lemma i51 (t : ℝ) : t * (1 - d256 t) + (1 - d142 t) = d81 t := by unfold d142 d256 d81; ring
private lemma i52 (t : ℝ) : t * (1 - d37 t) + (1 - d23 t) = d185 t := by unfold d185 d23 d37; ring
private lemma i53 (t : ℝ) : t * (1 - d206 t) + (1 - d256 t) = d77 t := by unfold d206 d256 d77; ring
private lemma i54 (t : ℝ) : t * (1 - d35 t) + (1 - d37 t) = d198 t := by unfold d198 d35 d37; ring
private lemma i55 (t : ℝ) : t * (1 - d167 t) + (1 - d206 t) = d40 t := by unfold d167 d206 d40; ring
private lemma i56 (t : ℝ) : t * (1 - d81 t) + (1 - d35 t) = d215 t := by unfold d215 d35 d81; ring
private lemma i57 (t : ℝ) : t * (1 - d185 t) + (1 - d167 t) = d72 t := by unfold d167 d185 d72; ring
private lemma i58 (t : ℝ) : t * (1 - d77 t) + (1 - d81 t) = d135 t := by unfold d135 d77 d81; ring
private lemma i59 (t : ℝ) : t * (1 - d198 t) + (1 - d185 t) = d11 t := by unfold d11 d185 d198; ring
private lemma i60 (t : ℝ) : t * (1 - d40 t) + (1 - d77 t) = d181 t := by unfold d181 d40 d77; ring
private lemma i61 (t : ℝ) : t * (1 - d215 t) + (1 - d198 t) = d86 t := by unfold d198 d215 d86; ring
private lemma i62 (t : ℝ) : t * (1 - d72 t) + (1 - d40 t) = d138 t := by unfold d138 d40 d72; ring
private lemma i63 (t : ℝ) : t * (1 - d135 t) + (1 - d215 t) = d8 t := by unfold d135 d215 d8; ring
private lemma i64 (t : ℝ) : t * (1 - d11 t) + (1 - d72 t) = d162 t := by unfold d11 d162 d72; ring
private lemma i65 (t : ℝ) : t * (1 - d181 t) + (1 - d135 t) = d59 t := by unfold d135 d181 d59; ring
private lemma i66 (t : ℝ) : t * (1 - d86 t) + (1 - d11 t) = d219 t := by unfold d11 d219 d86; ring
private lemma i67 (t : ℝ) : t * (1 - d138 t) + (1 - d181 t) = d19 t := by unfold d138 d181 d19; ring
private lemma i68 (t : ℝ) : t * (1 - d8 t) + (1 - d86 t) = d139 t := by unfold d139 d8 d86; ring
private lemma i69 (t : ℝ) : t * (1 - d162 t) + (1 - d138 t) = d36 t := by unfold d138 d162 d36; ring
private lemma i70 (t : ℝ) : t * (1 - d36 t) + (1 - d19 t) = d183 t := by unfold d183 d19 d36; ring
private lemma i71 (t : ℝ) : t * (1 - d250 t) + 1 = d125 t := by unfold d125 d250; ring
private lemma i72 (t : ℝ) : t * 1 + 1 = d212 t := by unfold d212; ring
private lemma i73 (t : ℝ) : t * (1 - d102 t) + 1 = d239 t := by unfold d102 d239; ring
private lemma i74 (t : ℝ) : t * (1 - d211 t) + (1 - d211 t) = d132 t := by unfold d132 d211; ring
private lemma i75 (t : ℝ) : t * (1 - d238 t) + (1 - d129 t) = d112 t := by unfold d112 d129 d238; ring
private lemma i76 (t : ℝ) : t * (1 - d132 t) + (1 - d28 t) = d225 t := by unfold d132 d225 d28; ring
private lemma i77 (t : ℝ) : t * (1 - d131 t) + (1 - d132 t) = d157 t := by unfold d131 d132 d157; ring
private lemma i78 (t : ℝ) : t * (1 - d112 t) + (1 - d131 t) = d249 t := by unfold d112 d131 d249; ring
private lemma i79 (t : ℝ) : t * (1 - d249 t) + (1 - d157 t) = d122 t := by unfold d122 d157 d249; ring
private lemma i80 (t : ℝ) : t * 1 + (1 - d131 t) = d156 t := by unfold d131 d156; ring
private lemma i81 (t : ℝ) : t * (1 - d156 t) + (1 - d159 t) = d45 t := by unfold d156 d159 d45; ring
private lemma i82 (t : ℝ) : t * (1 - d129 t) + (1 - d156 t) = d130 t := by unfold d129 d130 d156; ring
private lemma i83 (t : ℝ) : t * (1 - d45 t) + (1 - d32 t) = d201 t := by unfold d201 d32 d45; ring
private lemma i84 (t : ℝ) : t * (1 - d130 t) + (1 - d45 t) = d188 t := by unfold d130 d188 d45; ring
private lemma i85 (t : ℝ) : t * 0 + (1 - d130 t) = d156 t := by unfold d130 d156; ring
private lemma i86 (t : ℝ) : t * (1 - d201 t) + (1 - d178 t) = d10 t := by unfold d10 d178 d201; ring
private lemma i87 (t : ℝ) : t * (1 - d188 t) + (1 - d201 t) = d14 t := by unfold d14 d188 d201; ring
private lemma i88 (t : ℝ) : t * (1 - d156 t) + (1 - d188 t) = d71 t := by unfold d156 d188 d71; ring
private lemma i89 (t : ℝ) : t * (1 - d10 t) + (1 - d55 t) = d152 t := by unfold d10 d152 d55; ring
private lemma i90 (t : ℝ) : t * (1 - d250 t) + (1 - d156 t) = d126 t := by unfold d126 d156 d250; ring
private lemma i91 (t : ℝ) : t * (1 - d14 t) + (1 - d10 t) = d166 t := by unfold d10 d14 d166; ring
private lemma i92 (t : ℝ) : t * (1 - d71 t) + (1 - d14 t) = d163 t := by unfold d14 d163 d71; ring
private lemma i93 (t : ℝ) : t * (1 - d152 t) + (1 - d195 t) = d25 t := by unfold d152 d195 d25; ring
private lemma i94 (t : ℝ) : t * (1 - d126 t) + (1 - d71 t) = d258 t := by unfold d126 d258 d71; ring
private lemma i95 (t : ℝ) : t * (1 - d166 t) + (1 - d152 t) = d46 t := by unfold d152 d166 d46; ring
private lemma i96 (t : ℝ) : t * (1 - d66 t) + (1 - d126 t) = d205 t := by unfold d126 d205 d66; ring
private lemma i97 (t : ℝ) : t * (1 - d163 t) + (1 - d166 t) = d48 t := by unfold d163 d166 d48; ring
private lemma i98 (t : ℝ) : t * (1 - d25 t) + (1 - d66 t) = d169 t := by unfold d169 d25 d66; ring
private lemma i99 (t : ℝ) : t * (1 - d258 t) + (1 - d163 t) = d83 t := by unfold d163 d258 d83; ring
private lemma i100 (t : ℝ) : t * (1 - d46 t) + (1 - d25 t) = d197 t := by unfold d197 d25 d46; ring
private lemma i101 (t : ℝ) : t * (1 - d205 t) + (1 - d258 t) = d75 t := by unfold d205 d258 d75; ring
private lemma i102 (t : ℝ) : t * (1 - d48 t) + (1 - d46 t) = d209 t := by unfold d209 d46 d48; ring
private lemma i103 (t : ℝ) : t * (1 - d169 t) + (1 - d205 t) = d44 t := by unfold d169 d205 d44; ring
private lemma i104 (t : ℝ) : t * (1 - d83 t) + (1 - d48 t) = d217 t := by unfold d217 d48 d83; ring
private lemma i105 (t : ℝ) : t * (1 - d197 t) + (1 - d169 t) = d79 t := by unfold d169 d197 d79; ring
private lemma i106 (t : ℝ) : t * (1 - d75 t) + (1 - d83 t) = d136 t := by unfold d136 d75 d83; ring
private lemma i107 (t : ℝ) : t * (1 - d209 t) + (1 - d197 t) = d17 t := by unfold d17 d197 d209; ring
private lemma i108 (t : ℝ) : t * (1 - d44 t) + (1 - d75 t) = d182 t := by unfold d182 d44 d75; ring
private lemma i109 (t : ℝ) : t * (1 - d217 t) + (1 - d209 t) = d87 t := by unfold d209 d217 d87; ring
private lemma i110 (t : ℝ) : t * (1 - d79 t) + (1 - d44 t) = d144 t := by unfold d144 d44 d79; ring
private lemma i111 (t : ℝ) : t * (1 - d136 t) + (1 - d217 t) = d7 t := by unfold d136 d217 d7; ring
private lemma i112 (t : ℝ) : t * (1 - d17 t) + (1 - d79 t) = d165 t := by unfold d165 d17 d79; ring
private lemma i113 (t : ℝ) : t * (1 - d182 t) + (1 - d136 t) = d61 t := by unfold d136 d182 d61; ring
private lemma i114 (t : ℝ) : t * (1 - d87 t) + (1 - d17 t) = d220 t := by unfold d17 d220 d87; ring
private lemma i115 (t : ℝ) : t * (1 - d144 t) + (1 - d182 t) = d21 t := by unfold d144 d182 d21; ring
private lemma i116 (t : ℝ) : t * (1 - d7 t) + (1 - d87 t) = d140 t := by unfold d140 d7 d87; ring
private lemma i117 (t : ℝ) : t * (1 - d165 t) + (1 - d144 t) = d43 t := by unfold d144 d165 d43; ring
private lemma i118 (t : ℝ) : t * (1 - d61 t) + (1 - d7 t) = d200 t := by unfold d200 d61 d7; ring
private lemma i119 (t : ℝ) : t * (1 - d220 t) + (1 - d165 t) = d90 t := by unfold d165 d220 d90; ring
private lemma i120 (t : ℝ) : t * (1 - d21 t) + (1 - d61 t) = d164 t := by unfold d164 d21 d61; ring
private lemma i121 (t : ℝ) : t * (1 - d140 t) + (1 - d220 t) = d12 t := by unfold d12 d140 d220; ring
private lemma i122 (t : ℝ) : t * (1 - d43 t) + (1 - d21 t) = d184 t := by unfold d184 d21 d43; ring
private lemma i123 (t : ℝ) : t * (1 - d200 t) + (1 - d140 t) = d70 t := by unfold d140 d200 d70; ring
private lemma i124 (t : ℝ) : t * (1 - d90 t) + (1 - d43 t) = d222 t := by unfold d222 d43 d90; ring
private lemma i125 (t : ℝ) : t * (1 - d164 t) + (1 - d200 t) = d27 t := by unfold d164 d200 d27; ring
private lemma i126 (t : ℝ) : t * (1 - d12 t) + (1 - d90 t) = d146 t := by unfold d12 d146 d90; ring
private lemma i127 (t : ℝ) : t * (1 - d146 t) + (1 - d222 t) = d18 t := by unfold d146 d18 d222; ring
private lemma i128 (t : ℝ) : t * (1 - d229 t) + 1 = d103 t := by unfold d103 d229; ring
private lemma i129 (t : ℝ) : t * (1 - d102 t) + (1 - d129 t) = d238 t := by unfold d102 d129 d238; ring
private lemma i130 (t : ℝ) : t * (1 - d94 t) + (1 - d211 t) = d227 t := by unfold d211 d227 d94; ring
private lemma i131 (t : ℝ) : t * (1 - d238 t) + (1 - d131 t) = d111 t := by unfold d111 d131 d238; ring
private lemma i132 (t : ℝ) : t * (1 - d227 t) + (1 - d28 t) = d98 t := by unfold d227 d28 d98; ring
private lemma i133 (t : ℝ) : t * (1 - d159 t) + (1 - d227 t) = d30 t := by unfold d159 d227 d30; ring
private lemma i134 (t : ℝ) : t * (1 - d111 t) + (1 - d159 t) = d247 t := by unfold d111 d159 d247; ring
private lemma i135 (t : ℝ) : t * (1 - d247 t) + (1 - d30 t) = d120 t := by unfold d120 d247 d30; ring
private lemma i136 (t : ℝ) : t * (1 - d211 t) + 1 = d95 t := by unfold d211 d95; ring
private lemma i137 (t : ℝ) : t * 1 + (1 - d129 t) = d211 t := by unfold d129 d211; ring
private lemma i138 (t : ℝ) : t * (1 - d211 t) + (1 - d131 t) = d93 t := by unfold d131 d211 d93; ring
private lemma i139 (t : ℝ) : t * (1 - d93 t) + (1 - d159 t) = d226 t := by unfold d159 d226 d93; ring
private lemma i140 (t : ℝ) : t * (1 - d131 t) + (1 - d93 t) = d158 t := by unfold d131 d158 d93; ring
private lemma i141 (t : ℝ) : t * (1 - d226 t) + (1 - d32 t) = d97 t := by unfold d226 d32 d97; ring
private lemma i142 (t : ℝ) : t * (1 - d158 t) + (1 - d226 t) = d33 t := by unfold d158 d226 d33; ring
private lemma i143 (t : ℝ) : t * (1 - d211 t) + (1 - d158 t) = d29 t := by unfold d158 d211 d29; ring
private lemma i144 (t : ℝ) : t * (1 - d97 t) + (1 - d178 t) = d232 t := by unfold d178 d232 d97; ring
private lemma i145 (t : ℝ) : t * (1 - d112 t) + (1 - d211 t) = d248 t := by unfold d112 d211 d248; ring
private lemma i146 (t : ℝ) : t * (1 - d33 t) + (1 - d97 t) = d175 t := by unfold d175 d33 d97; ring
private lemma i147 (t : ℝ) : t * (1 - d29 t) + (1 - d33 t) = d191 t := by unfold d191 d29 d33; ring
private lemma i148 (t : ℝ) : t * (1 - d232 t) + (1 - d55 t) = d105 t := by unfold d105 d232 d55; ring
private lemma i149 (t : ℝ) : t * (1 - d248 t) + (1 - d29 t) = d121 t := by unfold d121 d248 d29; ring
private lemma i150 (t : ℝ) : t * (1 - d175 t) + (1 - d232 t) = d51 t := by unfold d175 d232 d51; ring
private lemma i151 (t : ℝ) : t * (1 - d195 t) + (1 - d248 t) = d64 t := by unfold d195 d248 d64; ring
private lemma i152 (t : ℝ) : t * (1 - d191 t) + (1 - d175 t) = d1 t := by unfold d1 d175 d191; ring
private lemma i153 (t : ℝ) : t * (1 - d105 t) + (1 - d195 t) = d241 t := by unfold d105 d195 d241; ring
private lemma i154 (t : ℝ) : t * (1 - d241 t) + (1 - d64 t) = d116 t := by unfold d116 d241 d64; ring
private lemma i155 (t : ℝ) : t * (1 - d94 t) + 1 = d230 t := by unfold d230 d94; ring
private lemma i156 (t : ℝ) : t * (1 - d229 t) + (1 - d129 t) = d102 t := by unfold d102 d129 d229; ring
private lemma i157 (t : ℝ) : t * (1 - d102 t) + (1 - d131 t) = d237 t := by unfold d102 d131 d237; ring
private lemma i158 (t : ℝ) : t * (1 - d229 t) + (1 - d211 t) = d100 t := by unfold d100 d211 d229; ring
private lemma i159 (t : ℝ) : t * (1 - d237 t) + (1 - d159 t) = d109 t := by unfold d109 d159 d237; ring
private lemma i160 (t : ℝ) : t * (1 - d100 t) + (1 - d28 t) = d234 t := by unfold d100 d234 d28; ring
private lemma i161 (t : ℝ) : t * (1 - d178 t) + (1 - d237 t) = d54 t := by unfold d178 d237 d54; ring
private lemma i162 (t : ℝ) : t * (1 - d32 t) + (1 - d100 t) = d176 t := by unfold d100 d176 d32; ring
private lemma i163 (t : ℝ) : t * (1 - d109 t) + (1 - d32 t) = d245 t := by unfold d109 d245 d32; ring
private lemma i164 (t : ℝ) : t * (1 - d245 t) + (1 - d176 t) = d119 t := by unfold d119 d176 d245; ring
private lemma i165 (t : ℝ) : t * (1 - d211 t) + (1 - d129 t) = d94 t := by unfold d129 d211 d94; ring
private lemma i166 (t : ℝ) : t * (1 - d94 t) + (1 - d131 t) = d228 t := by unfold d131 d228 d94; ring
private lemma i167 (t : ℝ) : t * (1 - d228 t) + (1 - d159 t) = d99 t := by unfold d159 d228 d99; ring
private lemma i168 (t : ℝ) : t * (1 - d159 t) + (1 - d228 t) = d31 t := by unfold d159 d228 d31; ring
private lemma i169 (t : ℝ) : t * (1 - d99 t) + (1 - d32 t) = d233 t := by unfold d233 d32 d99; ring
private lemma i170 (t : ℝ) : t * (1 - d238 t) + (1 - d211 t) = d110 t := by unfold d110 d211 d238; ring
private lemma i171 (t : ℝ) : t * (1 - d31 t) + (1 - d99 t) = d179 t := by unfold d179 d31 d99; ring
private lemma i172 (t : ℝ) : t * (1 - d28 t) + (1 - d31 t) = d190 t := by unfold d190 d28 d31; ring
private lemma i173 (t : ℝ) : t * (1 - d233 t) + (1 - d178 t) = d106 t := by unfold d106 d178 d233; ring
private lemma i174 (t : ℝ) : t * (1 - d110 t) + (1 - d28 t) = d246 t := by unfold d110 d246 d28; ring
private lemma i175 (t : ℝ) : t * (1 - d179 t) + (1 - d233 t) = d52 t := by unfold d179 d233 d52; ring
private lemma i176 (t : ℝ) : t * (1 - d55 t) + (1 - d110 t) = d194 t := by unfold d110 d194 d55; ring
private lemma i177 (t : ℝ) : t * (1 - d190 t) + (1 - d179 t) = d4 t := by unfold d179 d190 d4; ring
private lemma i178 (t : ℝ) : t * (1 - d106 t) + (1 - d55 t) = d242 t := by unfold d106 d242 d55; ring
private lemma i179 (t : ℝ) : t * (1 - d242 t) + (1 - d194 t) = d117 t := by unfold d117 d194 d242; ring
private lemma i180 (t : ℝ) : t * (1 - d94 t) + (1 - d129 t) = d229 t := by unfold d129 d229 d94; ring
private lemma i181 (t : ℝ) : t * (1 - d229 t) + (1 - d131 t) = d101 t := by unfold d101 d131 d229; ring
private lemma i182 (t : ℝ) : t * (1 - d101 t) + (1 - d159 t) = d235 t := by unfold d101 d159 d235; ring
private lemma i183 (t : ℝ) : t * (1 - d102 t) + (1 - d211 t) = d236 t := by unfold d102 d211 d236; ring
private lemma i184 (t : ℝ) : t * (1 - d32 t) + (1 - d101 t) = d177 t := by unfold d101 d177 d32; ring
private lemma i185 (t : ℝ) : t * (1 - d235 t) + (1 - d32 t) = d107 t := by unfold d107 d235 d32; ring
private lemma i186 (t : ℝ) : t * (1 - d236 t) + (1 - d28 t) = d108 t := by unfold d108 d236 d28; ring
private lemma i187 (t : ℝ) : t * (1 - d177 t) + (1 - d235 t) = d56 t := by unfold d177 d235 d56; ring
private lemma i188 (t : ℝ) : t * (1 - d178 t) + (1 - d236 t) = d53 t := by unfold d178 d236 d53; ring
private lemma i189 (t : ℝ) : t * (1 - d189 t) + (1 - d177 t) = d3 t := by unfold d177 d189 d3; ring
private lemma i190 (t : ℝ) : t * (1 - d107 t) + (1 - d178 t) = d244 t := by unfold d107 d178 d244; ring
private lemma i191 (t : ℝ) : t * (1 - d244 t) + (1 - d53 t) = d118 t := by unfold d118 d244 d53; ring
lemma e1{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(7/15:ℝ)):0 < d257 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d257]
 have hy:0<(7/15)-x:=by linarith
 rw[show d257 x=((3^9*5^9:ℝ)/(7^9:ℝ))*((7/15)-x)^9+((292169531250:ℝ)/(7^9:ℝ))*(x-0)*((7/15)-x)^8+((3^7*5^9*233:ℝ)/(7^9:ℝ))*(x-0)^2*((7/15)-x)^7+((288456187500:ℝ)/(7^8:ℝ))*(x-0)^3*((7/15)-x)^6+((390084862500:ℝ)/(7^8:ℝ))*(x-0)^4*((7/15)-x)^5+((370267503750:ℝ)/(7^8:ℝ))*(x-0)^5*((7/15)-x)^4+((249045057000:ℝ)/(7^8:ℝ))*(x-0)^6*((7/15)-x)^3+((800524133550:ℝ)/(7^9:ℝ))*(x-0)^7*((7/15)-x)^2+((225270390585:ℝ)/(7^9:ℝ))*(x-0)^8*((7/15)-x)+((29159895892:ℝ)/(7^9:ℝ))*(x-0)^9 by unfold d257;ring]
 positivity
lemma e3{x:ℝ}(h0:(2/13:ℝ)≤x)(h1:x≤(11/38:ℝ)):0 < d184 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d184]
 have hx:0<x-(2/13):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d184]
 have hy:0<(11/38)-x:=by linarith
 rw[show d184 x=((882981022623236647029248:ℝ)/(67^9:ℝ))*((11/38)-x)^9+((7672000506976277874138880:ℝ)/(67^9:ℝ))*(x-(2/13))*((11/38)-x)^8+((30067122383497639698237824:ℝ)/(67^9:ℝ))*(x-(2/13))^2*((11/38)-x)^7+((69853907184120106555965184:ℝ)/(67^9:ℝ))*(x-(2/13))^3*((11/38)-x)^6+((106084092472503731936645568:ℝ)/(67^9:ℝ))*(x-(2/13))^4*((11/38)-x)^5+((109179240696789994795031968:ℝ)/(67^9:ℝ))*(x-(2/13))^5*((11/38)-x)^4+((76066862538659602792249808:ℝ)/(67^9:ℝ))*(x-(2/13))^6*((11/38)-x)^3+((34538699022004674497011908:ℝ)/(67^9:ℝ))*(x-(2/13))^7*((11/38)-x)^2+((9256148491009691389168310:ℝ)/(67^9:ℝ))*(x-(2/13))^8*((11/38)-x)+((1113374189931422740454198:ℝ)/(67^9:ℝ))*(x-(2/13))^9 by unfold d184;ring]
 positivity
lemma e5{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d225 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d225 x=8*((1/2)-x)^3+16*(x-0)*((1/2)-x)^2+14*(x-0)^2*((1/2)-x)+7*(x-0)^3 by unfold d225;ring]
 positivity
lemma e6{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):1 < d230 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 have hP:0<d230 x - 1:=by
  rw[show d230 x - 1=4*(x-0)*((1/2)-x)^2+6*(x-0)^2*((1/2)-x)+3*(x-0)^3 by unfold d230;ring]
  positivity
 linarith
lemma e7{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d109 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d109 x=64*(x-0)*((1/2)-x)^5+256*(x-0)^2*((1/2)-x)^4+392*(x-0)^3*((1/2)-x)^3+276*(x-0)^4*((1/2)-x)^2+82*(x-0)^5*((1/2)-x)+5*(x-0)^6 by unfold d109;ring]
 positivity
lemma e9{x:ℝ}(h0:(2/13:ℝ)≤x)(h1:x≤(11/38:ℝ)):0 < d70 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d70]
 have hx:0<x-(2/13):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d70]
 have hy:0<(11/38)-x:=by linarith
 rw[show d70 x=((2^12*3*19^12*5257385310883:ℝ)/(67^12:ℝ))*((11/38)-x)^12+((2^13*3*13*19^11*6701*65809*102547:ℝ)/(67^12:ℝ))*(x-(2/13))*((11/38)-x)^11+((2^15*13^2*19^10*419*637979128079:ℝ)/(67^12:ℝ))*(x-(2/13))^2*((11/38)-x)^10+((29622477029925380244423887151096832:ℝ)/(67^12:ℝ))*(x-(2/13))^3*((11/38)-x)^9+((2^10*13^4*19^8*253241071*517502473:ℝ)/(67^12:ℝ))*(x-(2/13))^4*((11/38)-x)^8+((2^9*13^5*19^7*57653*143629*71998547:ℝ)/(67^12:ℝ))*(x-(2/13))^5*((11/38)-x)^7+((114275925871440631474008425819566080:ℝ)/(67^12:ℝ))*(x-(2/13))^6*((11/38)-x)^6+((93885408565668362408674248454764832:ℝ)/(67^12:ℝ))*(x-(2/13))^7*((11/38)-x)^5+((55555136146122123894601900757719696:ℝ)/(67^12:ℝ))*(x-(2/13))^8*((11/38)-x)^4+((22971069269236119867612859950994256:ℝ)/(67^12:ℝ))*(x-(2/13))^9*((11/38)-x)^3+((6250181099435490718576957590039032:ℝ)/(67^12:ℝ))*(x-(2/13))^10*((11/38)-x)^2+((991725523428399769868086757011678:ℝ)/(67^12:ℝ))*(x-(2/13))^11*((11/38)-x)+((67734931461837571112975716293735:ℝ)/(67^12:ℝ))*(x-(2/13))^12 by unfold d70;ring]
 positivity
lemma e11{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(13/28:ℝ)):0 < d167 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d167]
 have hy:0<(13/28)-x:=by linarith
 rw[show d167 x=((2^13*7^6:ℝ)/(13^6:ℝ))*(x-0)*((13/28)-x)^6+((4887744512:ℝ)/(13^6:ℝ))*(x-0)^2*((13/28)-x)^5+((10709151488:ℝ)/(13^6:ℝ))*(x-0)^3*((13/28)-x)^4+((12704259008:ℝ)/(13^6:ℝ))*(x-0)^4*((13/28)-x)^3+((8636873280:ℝ)/(13^6:ℝ))*(x-0)^5*((13/28)-x)^2+((3112820088:ℝ)/(13^6:ℝ))*(x-0)^6*((13/28)-x)+((530168884:ℝ)/(13^6:ℝ))*(x-0)^7 by unfold d167;ring]
 positivity
lemma e13{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(10/31:ℝ)):0 < d220 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d220]
 have hy:0<(10/31)-x:=by linarith
 rw[show d220 x=((31^13:ℝ)/(2^13*5^13:ℝ))*((10/31)-x)^13+((31^12*373:ℝ)/(2^13*5^13:ℝ))*(x-0)*((10/31)-x)^12+((3^2*23*31^11*157:ℝ)/(2^12*5^13:ℝ))*(x-0)^2*((10/31)-x)^11+((3*19*31^10*61339:ℝ)/(2^12*5^13:ℝ))*(x-0)^3*((10/31)-x)^10+((7^3*31^9*301681:ℝ)/(2^13*5^12:ℝ))*(x-0)^4*((10/31)-x)^9+((31^8*27766318487:ℝ)/(2^13*5^13:ℝ))*(x-0)^5*((10/31)-x)^8+((31^7*47*5908307047:ℝ)/(2^11*5^13:ℝ))*(x-0)^6*((10/31)-x)^7+((23*31^6*364239310343:ℝ)/(2^11*5^13:ℝ))*(x-0)^7*((10/31)-x)^6+((21824089386381023031657:ℝ)/(2^13*5^13:ℝ))*(x-0)^8*((10/31)-x)^5+((2388232289351235047543:ℝ)/(2^13*5^12:ℝ))*(x-0)^9*((10/31)-x)^4+((2375654644922587408213:ℝ)/(2^12*5^13:ℝ))*(x-0)^10*((10/31)-x)^3+((655222461238496555659:ℝ)/(2^12*5^13:ℝ))*(x-0)^11*((10/31)-x)^2+((226855631870544468923:ℝ)/(2^13*5^13:ℝ))*(x-0)^12*((10/31)-x)+((18857265173930312961:ℝ)/(2^13*5^13:ℝ))*(x-0)^13 by unfold d220;ring]
 positivity
lemma e14{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d156 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d156 x=2*(x-0) by unfold d156;ring]
 positivity
lemma e15{x:ℝ}(h0:(2/13:ℝ)≤x)(h1:x≤(11/38:ℝ)):0 < d164 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d164]
 have hx:0<x-(2/13):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d164]
 have hy:0<(11/38)-x:=by linarith
 rw[show d164 x=((351967881878934405364496384:ℝ)/(67^10:ℝ))*((11/38)-x)^10+((3734601036945286902633740800:ℝ)/(67^10:ℝ))*(x-(2/13))*((11/38)-x)^9+((17853069134897298369854888192:ℝ)/(67^10:ℝ))*(x-(2/13))^2*((11/38)-x)^8+((50763001829253071927200759296:ℝ)/(67^10:ℝ))*(x-(2/13))^3*((11/38)-x)^7+((95250480585175007974448379904:ℝ)/(67^10:ℝ))*(x-(2/13))^4*((11/38)-x)^6+((123387527378702987187553653888:ℝ)/(67^10:ℝ))*(x-(2/13))^5*((11/38)-x)^5+((111817250254443481971101875776:ℝ)/(67^10:ℝ))*(x-(2/13))^6*((11/38)-x)^4+((69999818907270276451092860168:ℝ)/(67^10:ℝ))*(x-(2/13))^7*((11/38)-x)^3+((28958218572471412313346376392:ℝ)/(67^10:ℝ))*(x-(2/13))^8*((11/38)-x)^2+((7143040236267022369547043740:ℝ)/(67^10:ℝ))*(x-(2/13))^9*((11/38)-x)+((797003378825204850817174514:ℝ)/(67^10:ℝ))*(x-(2/13))^10 by unfold d164;ring]
 positivity
lemma e16{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(13/40:ℝ)):0 < d48 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d48]
 have hy:0<(13/40)-x:=by linarith
 rw[show d48 x=((192000:ℝ)/(2197:ℝ))*(x-0)*((13/40)-x)^3+((388800:ℝ)/(2197:ℝ))*(x-0)^2*((13/40)-x)^2+((350320:ℝ)/(2197:ℝ))*(x-0)^3*((13/40)-x)+((54655:ℝ)/(2197:ℝ))*(x-0)^4 by unfold d48;ring]
 positivity
lemma e17{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d159 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d159 x=4*((1/2)-x)^2+6*(x-0)*((1/2)-x)+4*(x-0)^2 by unfold d159;ring]
 positivity
lemma e20{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(13/40:ℝ)):0 < d205 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d205]
 have hy:0<(13/40)-x:=by linarith
 rw[show d205 x=((2^21*5^7:ℝ)/(13^7:ℝ))*(x-0)*((13/40)-x)^7+((1253376000000:ℝ)/(13^7:ℝ))*(x-0)^2*((13/40)-x)^6+((4027699200000:ℝ)/(13^7:ℝ))*(x-0)^3*((13/40)-x)^5+((7094753280000:ℝ)/(13^7:ℝ))*(x-0)^4*((13/40)-x)^4+((7426001600000:ℝ)/(13^7:ℝ))*(x-0)^5*((13/40)-x)^3+((4630041532800:ℝ)/(13^7:ℝ))*(x-0)^6*((13/40)-x)^2+((1594619879080:ℝ)/(13^7:ℝ))*(x-0)^7*((13/40)-x)+((234491854416:ℝ)/(13^7:ℝ))*(x-0)^8 by unfold d205;ring]
 positivity
lemma e21{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(7/15:ℝ)):0 < d161 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d161]
 have hy:0<(7/15)-x:=by linarith
 rw[show d161 x=((50625:ℝ)/(7^4:ℝ))*((7/15)-x)^4+((155250:ℝ)/(7^4:ℝ))*(x-0)*((7/15)-x)^3+((228150:ℝ)/(7^4:ℝ))*(x-0)^2*((7/15)-x)^2+((126165:ℝ)/(7^4:ℝ))*(x-0)^3*((7/15)-x)+((50660:ℝ)/(7^4:ℝ))*(x-0)^4 by unfold d161;ring]
 positivity
lemma e24{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):1 < d113 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 have hP:0<d113 x - 1:=by
  rw[show d113 x - 1=32*(x-0)*((1/2)-x)^5+144*(x-0)^2*((1/2)-x)^4+264*(x-0)^3*((1/2)-x)^3+244*(x-0)^4*((1/2)-x)^2+114*(x-0)^5*((1/2)-x)+21*(x-0)^6 by unfold d113;ring]
  positivity
 linarith
lemma e26{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(7/19:ℝ)):0 < d106 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d106]
 have hy:0<(7/19)-x:=by linarith
 rw[show d106 x=((2*19^5:ℝ)/(7^5:ℝ))*(x-0)*((7/19)-x)^5+((21112002:ℝ)/(7^5:ℝ))*(x-0)^2*((7/19)-x)^4+((37278665:ℝ)/(7^5:ℝ))*(x-0)^3*((7/19)-x)^3+((33323910:ℝ)/(7^5:ℝ))*(x-0)^4*((7/19)-x)^2+((14544462:ℝ)/(7^5:ℝ))*(x-0)^5*((7/19)-x)+((2322606:ℝ)/(7^5:ℝ))*(x-0)^6 by unfold d106;ring]
 positivity
lemma e27{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(7/18:ℝ)):0 < d53 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d53]
 have hy:0<(7/18)-x:=by linarith
 rw[show d53 x=((11664:ℝ)/(343:ℝ))*(x-0)^2*((7/18)-x)^3+((28188:ℝ)/(343:ℝ))*(x-0)^3*((7/18)-x)^2+((24912:ℝ)/(343:ℝ))*(x-0)^4*((7/18)-x)+((6673:ℝ)/(343:ℝ))*(x-0)^5 by unfold d53;ring]
 positivity
lemma e29{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d177 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d177 x=16*((1/2)-x)^4+48*(x-0)*((1/2)-x)^3+56*(x-0)^2*((1/2)-x)^2+26*(x-0)^3*((1/2)-x)+6*(x-0)^4 by unfold d177;ring]
 positivity
lemma e32{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(11/26:ℝ)):0 < d191 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d191]
 have hy:0<(11/26)-x:=by linarith
 rw[show d191 x=((2028:ℝ)/(121:ℝ))*(x-0)*((11/26)-x)^2+((1482:ℝ)/(121:ℝ))*(x-0)^2*((11/26)-x)+((180:ℝ)/(121:ℝ))*(x-0)^3 by unfold d191;ring]
 positivity
lemma e33{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(4003/12000:ℝ)):0 < d71 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d71]
 have hy:0<(4003/12000)-x:=by linarith
 rw[show d71 x=((36000:ℝ)/(4003:ℝ))*(x-0)*((4003/12000)-x)+((3976:ℝ)/(4003:ℝ))*(x-0)^2 by unfold d71;ring]
 positivity
lemma e35{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d176 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d176 x=8*(x-0)^2*((1/2)-x)^2+10*(x-0)^3*((1/2)-x)+6*(x-0)^4 by unfold d176;ring]
 positivity
lemma e36{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(13/27:ℝ)):0 < d23 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d23]
 have hy:0<(13/27)-x:=by linarith
 rw[show d23 x=((2*3^15:ℝ)/(13^5:ℝ))*(x-0)*((13/27)-x)^5+((115854138:ℝ)/(13^5:ℝ))*(x-0)^2*((13/27)-x)^4+((199723401:ℝ)/(13^5:ℝ))*(x-0)^3*((13/27)-x)^3+((173405772:ℝ)/(13^5:ℝ))*(x-0)^4*((13/27)-x)^2+((79907175:ℝ)/(13^5:ℝ))*(x-0)^5*((13/27)-x)+((11271327:ℝ)/(13^5:ℝ))*(x-0)^6 by unfold d23;ring]
 positivity
lemma e40{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(13/40:ℝ)):0 < d46 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d46]
 have hy:0<(13/40)-x:=by linarith
 rw[show d46 x=((2^15*5^5:ℝ)/(13^5:ℝ))*((13/40)-x)^5+((445440000:ℝ)/(13^5:ℝ))*(x-0)*((13/40)-x)^4+((822656000:ℝ)/(13^5:ℝ))*(x-0)^2*((13/40)-x)^3+((773630400:ℝ)/(13^5:ℝ))*(x-0)^3*((13/40)-x)^2+((376471360:ℝ)/(13^5:ℝ))*(x-0)^4*((13/40)-x)+((67605240:ℝ)/(13^5:ℝ))*(x-0)^5 by unfold d46;ring]
 positivity
lemma e42{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(13/40:ℝ)):0 < d197 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d197]
 have hy:0<(13/40)-x:=by linarith
 rw[show d197 x=((2^18*5^6:ℝ)/(13^6:ℝ))*((13/40)-x)^6+((21913600000:ℝ)/(13^6:ℝ))*(x-0)*((13/40)-x)^5+((50723840000:ℝ)/(13^6:ℝ))*(x-0)^2*((13/40)-x)^4+((63851456000:ℝ)/(13^6:ℝ))*(x-0)^3*((13/40)-x)^3+((46004070400:ℝ)/(13^6:ℝ))*(x-0)^4*((13/40)-x)^2+((17763064000:ℝ)/(13^6:ℝ))*(x-0)^5*((13/40)-x)+((3003471758:ℝ)/(13^6:ℝ))*(x-0)^6 by unfold d197;ring]
 positivity
lemma e43{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d123 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d123 x=256*((1/2)-x)^8+2048*(x-0)*((1/2)-x)^7+7104*(x-0)^2*((1/2)-x)^6+13984*(x-0)^3*((1/2)-x)^5+17104*(x-0)^4*((1/2)-x)^4+13320*(x-0)^5*((1/2)-x)^3+6452*(x-0)^6*((1/2)-x)^2+1778*(x-0)^7*((1/2)-x)+213*(x-0)^8 by unfold d123;ring]
 positivity
lemma e44{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(4003/12000:ℝ)):0 < d10 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d10]
 have hy:0<(4003/12000)-x:=by linarith
 rw[show d10 x=((2^16*3^3*5^9:ℝ)/(4003^3:ℝ))*(x-0)*((4003/12000)-x)^3+((8062272000000:ℝ)/(4003^3:ℝ))*(x-0)^2*((4003/12000)-x)^2+((7102560756000:ℝ)/(4003^3:ℝ))*(x-0)^3*((4003/12000)-x)+((1790703567703:ℝ)/(4003^3:ℝ))*(x-0)^4 by unfold d10;ring]
 positivity
lemma e45{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):1 < d103 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 have hP:0<d103 x - 1:=by
  rw[show d103 x - 1=8*(x-0)*((1/2)-x)^3+20*(x-0)^2*((1/2)-x)^2+18*(x-0)^3*((1/2)-x)+5*(x-0)^4 by unfold d103;ring]
  positivity
 linarith
lemma e47{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(10/23:ℝ)):0 < d81 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d81]
 have hy:0<(10/23)-x:=by linarith
 rw[show d81 x=((23^10:ℝ)/(2^10*5^10:ℝ))*((10/23)-x)^10+((23^9:ℝ)/(2^7*5^8:ℝ))*(x-0)*((10/23)-x)^9+((3^3*23^8*137:ℝ)/(2^10*5^9:ℝ))*(x-0)^2*((10/23)-x)^8+((23^7*3251:ℝ)/(2^4*5^9:ℝ))*(x-0)^3*((10/23)-x)^7+((23^6*43*91099:ℝ)/(2^9*5^9:ℝ))*(x-0)^4*((10/23)-x)^6+((410546263950863:ℝ)/(2^6*5^10:ℝ))*(x-0)^5*((10/23)-x)^5+((102743416907183:ℝ)/(2^9*5^8:ℝ))*(x-0)^6*((10/23)-x)^4+((2098919764909:ℝ)/(7812500:ℝ))*(x-0)^7*((10/23)-x)^3+((174846060309473:ℝ)/(2^10*5^9:ℝ))*(x-0)^8*((10/23)-x)^2+((3790473947967:ℝ)/(2^7*5^9:ℝ))*(x-0)^9*((10/23)-x)+((9169466274659:ℝ)/(2^10*5^10:ℝ))*(x-0)^10 by unfold d81;ring]
 positivity
lemma e52{x:ℝ}(h0:(2/13:ℝ)≤x)(h1:x≤(11/38:ℝ)):0 < d200 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d200]
 have hx:0<x-(2/13):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d200]
 have hy:0<(11/38)-x:=by linarith
 rw[show d200 x=((2^11*19^11*5441*229468189:ℝ)/(67^11:ℝ))*((11/38)-x)^11+((2^11*13*19^11*1049392725989:ℝ)/(67^11:ℝ))*(x-(2/13))*((11/38)-x)^10+((2^11*13^2*19^9*5783*25166527051:ℝ)/(67^11:ℝ))*(x-(2/13))^2*((11/38)-x)^9+((49017326905257832549300843503104:ℝ)/(67^11:ℝ))*(x-(2/13))^3*((11/38)-x)^8+((99258179798602385019999613583744:ℝ)/(67^11:ℝ))*(x-(2/13))^4*((11/38)-x)^7+((141849051924022287700095990422400:ℝ)/(67^11:ℝ))*(x-(2/13))^5*((11/38)-x)^6+((2^7*13^6*19^5*95513821165731523:ℝ)/(67^11:ℝ))*(x-(2/13))^6*((11/38)-x)^5+((108579210966046733459009738200432:ℝ)/(67^11:ℝ))*(x-(2/13))^7*((11/38)-x)^4+((57072980330834361042364659272712:ℝ)/(67^11:ℝ))*(x-(2/13))^8*((11/38)-x)^3+((20215598489735678738365215867152:ℝ)/(67^11:ℝ))*(x-(2/13))^9*((11/38)-x)^2+((4342352625376221837588625002468:ℝ)/(67^11:ℝ))*(x-(2/13))^10*((11/38)-x)+((13^11*192271*1243064527207:ℝ)/(67^11:ℝ))*(x-(2/13))^11 by unfold d200;ring]
 positivity
lemma e54{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(11/34:ℝ)):0 < d182 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d182]
 have hy:0<(11/34)-x:=by linarith
 rw[show d182 x=((2^9*17^9:ℝ)/(11^9:ℝ))*((11/34)-x)^9+((2^9*17^8*131:ℝ)/(11^9:ℝ))*(x-0)*((11/34)-x)^8+((1620765538743552:ℝ)/(11^9:ℝ))*(x-0)^2*((11/34)-x)^7+((3359395020014656:ℝ)/(11^9:ℝ))*(x-0)^3*((11/34)-x)^6+((4663803470062368:ℝ)/(11^9:ℝ))*(x-0)^4*((11/34)-x)^5+((4557210270884320:ℝ)/(11^9:ℝ))*(x-0)^5*((11/34)-x)^4+((3151321859895568:ℝ)/(11^9:ℝ))*(x-0)^6*((11/34)-x)^3+((1479770609595468:ℝ)/(11^9:ℝ))*(x-0)^7*((11/34)-x)^2+((422712147904286:ℝ)/(11^9:ℝ))*(x-0)^8*((11/34)-x)+((55174571388828:ℝ)/(11^9:ℝ))*(x-0)^9 by unfold d182;ring]
 positivity
lemma e56{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(7/19:ℝ)):1 < d117 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d117]
 have hy:0<(7/19)-x:=by linarith
 have hP:0<d117 x - 1:=by
  rw[show d117 x - 1=((19^7:ℝ)/(7^7:ℝ))*(x-0)*((7/19)-x)^7+((3*5*19^6:ℝ)/(7^6:ℝ))*(x-0)^2*((7/19)-x)^6+((1673842924:ℝ)/(7^6:ℝ))*(x-0)^3*((7/19)-x)^5+((311858153:ℝ)/(7^5:ℝ))*(x-0)^4*((7/19)-x)^4+((1675646841:ℝ)/(7^6:ℝ))*(x-0)^5*((7/19)-x)^3+((744550587:ℝ)/(7^6:ℝ))*(x-0)^6*((7/19)-x)^2+((165551199:ℝ)/(7^6:ℝ))*(x-0)^7*((7/19)-x)+((65613833:ℝ)/(7^7:ℝ))*(x-0)^8 by unfold d117;ring]
  positivity
 linarith
lemma e58{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d101 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d101 x=16*(x-0)*((1/2)-x)^3+44*(x-0)^2*((1/2)-x)^2+42*(x-0)^3*((1/2)-x)+13*(x-0)^4 by unfold d101;ring]
 positivity
lemma e59{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d178 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d178 x=16*((1/2)-x)^4+56*(x-0)*((1/2)-x)^3+80*(x-0)^2*((1/2)-x)^2+50*(x-0)^3*((1/2)-x)+14*(x-0)^4 by unfold d178;ring]
 positivity
lemma e60{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(11/34:ℝ)):0 < d61 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d61]
 have hy:0<(11/34)-x:=by linarith
 rw[show d61 x=((2^10*17^10:ℝ)/(11^10:ℝ))*((11/34)-x)^10+((2^12*17^9*37:ℝ)/(11^10:ℝ))*(x-0)*((11/34)-x)^9+((2^12*13*17^8*197:ℝ)/(11^10:ℝ))*(x-0)^2*((11/34)-x)^8+((182627154991797504:ℝ)/(11^10:ℝ))*(x-0)^3*((11/34)-x)^7+((305397923122871360:ℝ)/(11^10:ℝ))*(x-0)^4*((11/34)-x)^6+((350839293075068544:ℝ)/(11^10:ℝ))*(x-0)^5*((11/34)-x)^5+((273879221003087712:ℝ)/(11^10:ℝ))*(x-0)^6*((11/34)-x)^4+((138994923770328504:ℝ)/(11^10:ℝ))*(x-0)^7*((11/34)-x)^3+((41506542139996308:ℝ)/(11^10:ℝ))*(x-0)^8*((11/34)-x)^2+((5641110417735220:ℝ)/(11^10:ℝ))*(x-0)^9*((11/34)-x)+((50504550991808:ℝ)/(11^10:ℝ))*(x-0)^10 by unfold d61;ring]
 positivity
lemma e61{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d229 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d229 x=4*(x-0)*((1/2)-x)^2+6*(x-0)^2*((1/2)-x)+3*(x-0)^3 by unfold d229;ring]
 positivity
lemma e64{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(10/23:ℝ)):0 < d37 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d37]
 have hy:0<(10/23)-x:=by linarith
 rw[show d37 x=((23^5:ℝ)/(100000:ℝ))*((10/23)-x)^5+((5316979:ℝ)/(20000:ℝ))*(x-0)*((10/23)-x)^4+((985527:ℝ)/(2000:ℝ))*(x-0)^2*((10/23)-x)^3+((4580611:ℝ)/(10000:ℝ))*(x-0)^3*((10/23)-x)^2+((4692207:ℝ)/(20000:ℝ))*(x-0)^4*((10/23)-x)+((3382723:ℝ)/(100000:ℝ))*(x-0)^5 by unfold d37;ring]
 positivity
lemma e65{x:ℝ}(h0:(2/13:ℝ)≤x)(h1:x≤(11/38:ℝ)):0 < d27 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d27]
 have hx:0<x-(2/13):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d27]
 have hy:0<(11/38)-x:=by linarith
 rw[show d27 x=((2^12*3*19^11*117869558909:ℝ)/(67^11:ℝ))*((11/38)-x)^11+((2^10*13*19^10*23229518223343:ℝ)/(67^11:ℝ))*(x-(2/13))*((11/38)-x)^10+((9568010777808579617638805702144:ℝ)/(67^11:ℝ))*(x-(2/13))^2*((11/38)-x)^9+((28581921119126753123833187952384:ℝ)/(67^11:ℝ))*(x-(2/13))^3*((11/38)-x)^8+((56003789196650472110091169524864:ℝ)/(67^11:ℝ))*(x-(2/13))^4*((11/38)-x)^7+((75252368520027658935998298640000:ℝ)/(67^11:ℝ))*(x-(2/13))^5*((11/38)-x)^6+((70274496171065717185735776866560:ℝ)/(67^11:ℝ))*(x-(2/13))^6*((11/38)-x)^5+((45090044837663898856850681392752:ℝ)/(67^11:ℝ))*(x-(2/13))^7*((11/38)-x)^4+((19075607708398998417699005825312:ℝ)/(67^11:ℝ))*(x-(2/13))^8*((11/38)-x)^3+((4843578228257074611661681922792:ℝ)/(67^11:ℝ))*(x-(2/13))^9*((11/38)-x)^2+((582223793139806244046826541088:ℝ)/(67^11:ℝ))*(x-(2/13))^10*((11/38)-x)+((7*11*13^11*65359154306629:ℝ)/(67^11:ℝ))*(x-(2/13))^11 by unfold d27;ring]
 positivity
lemma e66{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(7/19:ℝ)):0 < d242 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d242]
 have hy:0<(7/19)-x:=by linarith
 rw[show d242 x=((2*19^6:ℝ)/(7^6:ℝ))*(x-0)*((7/19)-x)^6+((495219800:ℝ)/(7^6:ℝ))*(x-0)^2*((7/19)-x)^5+((19^4*8513:ℝ)/(7^6:ℝ))*(x-0)^3*((7/19)-x)^4+((1341448925:ℝ)/(7^6:ℝ))*(x-0)^4*((7/19)-x)^3+((922500483:ℝ)/(7^6:ℝ))*(x-0)^5*((7/19)-x)^2+((346477122:ℝ)/(7^6:ℝ))*(x-0)^6*((7/19)-x)+((57248578:ℝ)/(7^6:ℝ))*(x-0)^7 by unfold d242;ring]
 positivity
lemma e67{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(8/19:ℝ)):0 < d64 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d64]
 have hy:0<(8/19)-x:=by linarith
 rw[show d64 x=((19^5:ℝ)/(2^14:ℝ))*(x-0)^2*((8/19)-x)^5+((19^4*83:ℝ)/(2^14:ℝ))*(x-0)^3*((8/19)-x)^4+((9691767:ℝ)/(8192:ℝ))*(x-0)^4*((8/19)-x)^3+((8774827:ℝ)/(8192:ℝ))*(x-0)^5*((8/19)-x)^2+((8068255:ℝ)/(2^14:ℝ))*(x-0)^6*((8/19)-x)+((1446903:ℝ)/(2^14:ℝ))*(x-0)^7 by unfold d64;ring]
 positivity
lemma e68{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(13/40:ℝ)):0 < d75 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d75]
 have hy:0<(13/40)-x:=by linarith
 rw[show d75 x=((2^26*5^8:ℝ)/(13^8:ℝ))*(x-0)*((13/40)-x)^8+((2^22*5^9*23:ℝ)/(13^8:ℝ))*(x-0)^2*((13/40)-x)^7+((582832128000000:ℝ)/(13^8:ℝ))*(x-0)^3*((13/40)-x)^6+((1009163059200000:ℝ)/(13^8:ℝ))*(x-0)^4*((13/40)-x)^5+((1062519795200000:ℝ)/(13^8:ℝ))*(x-0)^5*((13/40)-x)^4+((688680125312000:ℝ)/(13^8:ℝ))*(x-0)^6*((13/40)-x)^3+((262749016475200:ℝ)/(13^8:ℝ))*(x-0)^7*((13/40)-x)^2+((51537589339840:ℝ)/(13^8:ℝ))*(x-0)^8*((13/40)-x)+((3474092600151:ℝ)/(13^8:ℝ))*(x-0)^9 by unfold d75;ring]
 positivity
lemma e69{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d110 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d110 x=64*((1/2)-x)^6+384*(x-0)*((1/2)-x)^5+944*(x-0)^2*((1/2)-x)^4+1224*(x-0)^3*((1/2)-x)^3+884*(x-0)^4*((1/2)-x)^2+338*(x-0)^5*((1/2)-x)+53*(x-0)^6 by unfold d110;ring]
 positivity
lemma e71{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(7/18:ℝ)):0 < d244 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d244]
 have hy:0<(7/18)-x:=by linarith
 rw[show d244 x=((68024448:ℝ)/(7^6:ℝ))*(x-0)*((7/18)-x)^6+((355238784:ℝ)/(7^6:ℝ))*(x-0)^2*((7/18)-x)^5+((791833968:ℝ)/(7^6:ℝ))*(x-0)^3*((7/18)-x)^4+((953432856:ℝ)/(7^6:ℝ))*(x-0)^4*((7/18)-x)^3+((642093804:ℝ)/(7^6:ℝ))*(x-0)^5*((7/18)-x)^2+((222875154:ℝ)/(7^6:ℝ))*(x-0)^6*((7/18)-x)+((29712223:ℝ)/(7^6:ℝ))*(x-0)^7 by unfold d244;ring]
 positivity
lemma e74{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(7/18:ℝ)):1 < d118 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d118]
 have hy:0<(7/18)-x:=by linarith
 have hP:0<d118 x - 1:=by
  rw[show d118 x - 1=((2^7*3^14:ℝ)/(7^7:ℝ))*(x-0)*((7/18)-x)^7+((68024448:ℝ)/(7^5:ℝ))*(x-0)^2*((7/18)-x)^6+((1112955552:ℝ)/(7^6:ℝ))*(x-0)^3*((7/18)-x)^5+((1426728816:ℝ)/(7^6:ℝ))*(x-0)^4*((7/18)-x)^4+((1071688320:ℝ)/(7^6:ℝ))*(x-0)^5*((7/18)-x)^3+((477562716:ℝ)/(7^6:ℝ))*(x-0)^6*((7/18)-x)^2+((127307286:ℝ)/(7^6:ℝ))*(x-0)^7*((7/18)-x)+((131815919:ℝ)/(7^7:ℝ))*(x-0)^8 by unfold d118;ring]
  positivity
 linarith
lemma e77{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(4003/12000:ℝ)):0 < d152 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d152]
 have hy:0<(4003/12000)-x:=by linarith
 rw[show d152 x=((2^21*3^4*5^12:ℝ)/(4003^4:ℝ))*(x-0)*((4003/12000)-x)^4+((138219264000000000:ℝ)/(4003^4:ℝ))*(x-0)^2*((4003/12000)-x)^3+((181977993072000000:ℝ)/(4003^4:ℝ))*(x-0)^3*((4003/12000)-x)^2+((106719171884436000:ℝ)/(4003^4:ℝ))*(x-0)^4*((4003/12000)-x)+((25596744643349296:ℝ)/(4003^4:ℝ))*(x-0)^5 by unfold d152;ring]
 positivity
lemma e78{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d157 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d157 x=2*(x-0)^2 by unfold d157;ring]
 positivity
lemma e79{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(7/15:ℝ)):0 < d147 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d147]
 have hy:0<(7/15)-x:=by linarith
 rw[show d147 x=((675:ℝ)/(49:ℝ))*(x-0)*((7/15)-x)^2+((405:ℝ)/(49:ℝ))*(x-0)^2*((7/15)-x)+((465:ℝ)/(49:ℝ))*(x-0)^3 by unfold d147;ring]
 positivity
lemma e80{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(7/18:ℝ)):0 < d56 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d56]
 have hy:0<(7/18)-x:=by linarith
 rw[show d56 x=((1889568:ℝ)/(7^5:ℝ))*((7/18)-x)^5+((7978176:ℝ)/(7^5:ℝ))*(x-0)*((7/18)-x)^4+((14731632:ℝ)/(7^5:ℝ))*(x-0)^2*((7/18)-x)^3+((14888124:ℝ)/(7^5:ℝ))*(x-0)^3*((7/18)-x)^2+((8219088:ℝ)/(7^5:ℝ))*(x-0)^4*((7/18)-x)+((1889953:ℝ)/(7^5:ℝ))*(x-0)^5 by unfold d56;ring]
 positivity
lemma e85{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d173 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d173 x=4*((1/2)-x)^2+4*(x-0)*((1/2)-x)+4*(x-0)^2 by unfold d173;ring]
 positivity
lemma e88{x:ℝ}(h0:(3/16:ℝ)≤x)(h1:x≤(13/30:ℝ)):1 < d181 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d181]
 have hx:0<x-(3/16):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d181]
 have hy:0<(13/30)-x:=by linarith
 have hP:0<d181 x - 1:=by
  rw[show d181 x - 1=((885878585947265625:ℝ)/(59^9:ℝ))*((13/30)-x)^9+((104452347460584375000:ℝ)/(59^9:ℝ))*(x-(3/16))*((13/30)-x)^8+((1022984875065240000000:ℝ)/(59^9:ℝ))*(x-(3/16))^2*((13/30)-x)^7+((4405356270127296000000:ℝ)/(59^9:ℝ))*(x-(3/16))^3*((13/30)-x)^6+((10660168757170713600000:ℝ)/(59^9:ℝ))*(x-(3/16))^4*((13/30)-x)^5+((15839181804975022080000:ℝ)/(59^9:ℝ))*(x-(3/16))^5*((13/30)-x)^4+((14835269643460411392000:ℝ)/(59^9:ℝ))*(x-(3/16))^6*((13/30)-x)^3+((8586335240466097766400:ℝ)/(59^9:ℝ))*(x-(3/16))^7*((13/30)-x)^2+((2823006482755139665920:ℝ)/(59^9:ℝ))*(x-(3/16))^8*((13/30)-x)+((407379808820291174400:ℝ)/(59^9:ℝ))*(x-(3/16))^9 by unfold d181;ring]
  positivity
 linarith
lemma e89{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(11/34:ℝ)):0 < d136 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d136]
 have hy:0<(11/34)-x:=by linarith
 rw[show d136 x=((2^11*17^9:ℝ)/(11^9:ℝ))*(x-0)*((11/34)-x)^9+((2^11*17^8*131:ℝ)/(11^9:ℝ))*(x-0)^2*((11/34)-x)^8+((6483062154974208:ℝ)/(11^9:ℝ))*(x-0)^3*((11/34)-x)^7+((13388232847793920:ℝ)/(11^9:ℝ))*(x-0)^4*((11/34)-x)^6+((18385074068329824:ℝ)/(11^9:ℝ))*(x-0)^5*((11/34)-x)^5+((17605867849459712:ℝ)/(11^9:ℝ))*(x-0)^6*((11/34)-x)^4+((11833487961291464:ℝ)/(11^9:ℝ))*(x-0)^7*((11/34)-x)^3+((5377900838423928:ℝ)/(11^9:ℝ))*(x-0)^8*((11/34)-x)^2+((1487619616345030:ℝ)/(11^9:ℝ))*(x-0)^9*((11/34)-x)+((188621803474724:ℝ)/(11^9:ℝ))*(x-0)^10 by unfold d136;ring]
 positivity
lemma e90{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d99 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d99 x=16*(x-0)*((1/2)-x)^3+32*(x-0)^2*((1/2)-x)^2+18*(x-0)^3*((1/2)-x)+(x-0)^4 by unfold d99;ring]
 positivity
lemma e92{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(11/34:ℝ)):0 < d144 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d144]
 have hy:0<(11/34)-x:=by linarith
 rw[show d144 x=((9268826496:ℝ)/(11^6:ℝ))*(x-0)^2*((11/34)-x)^6+((49115693344:ℝ)/(11^6:ℝ))*(x-0)^3*((11/34)-x)^5+((110426789024:ℝ)/(11^6:ℝ))*(x-0)^4*((11/34)-x)^4+((133834207616:ℝ)/(11^6:ℝ))*(x-0)^5*((11/34)-x)^3+((92115774456:ℝ)/(11^6:ℝ))*(x-0)^6*((11/34)-x)^2+((33972282622:ℝ)/(11^6:ℝ))*(x-0)^7*((11/34)-x)+((5337553414:ℝ)/(11^6:ℝ))*(x-0)^8 by unfold d144;ring]
 positivity
lemma e93{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(13/27:ℝ)):0 < d66 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d66]
 have hy:0<(13/27)-x:=by linarith
 rw[show d66 x=((3^21:ℝ)/(13^7:ℝ))*((13/27)-x)^7+((68186006064:ℝ)/(13^7:ℝ))*(x-0)*((13/27)-x)^6+((194298549687:ℝ)/(13^7:ℝ))*(x-0)^2*((13/27)-x)^5+((311312291949:ℝ)/(13^7:ℝ))*(x-0)^3*((13/27)-x)^4+((302120094753:ℝ)/(13^7:ℝ))*(x-0)^4*((13/27)-x)^3+((176995992753:ℝ)/(13^7:ℝ))*(x-0)^5*((13/27)-x)^2+((58063627629:ℝ)/(13^7:ℝ))*(x-0)^6*((13/27)-x)+((8009094887:ℝ)/(13^7:ℝ))*(x-0)^7 by unfold d66;ring]
 positivity
lemma e94{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d93 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d93 x=4*(x-0)*((1/2)-x)+3*(x-0)^2 by unfold d93;ring]
 positivity
lemma e97{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d249 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d249 x=128*(x-0)*((1/2)-x)^6+736*(x-0)^2*((1/2)-x)^5+1776*(x-0)^3*((1/2)-x)^4+2296*(x-0)^4*((1/2)-x)^3+1676*(x-0)^5*((1/2)-x)^2+654*(x-0)^6*((1/2)-x)+107*(x-0)^7 by unfold d249;ring]
 positivity
lemma e103{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(10/23:ℝ)):0 < d35 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d35]
 have hy:0<(10/23)-x:=by linarith
 rw[show d35 x=((36501:ℝ)/(1000:ℝ))*(x-0)*((10/23)-x)^3+((61893:ℝ)/(1000:ℝ))*(x-0)^2*((10/23)-x)^2+((62583:ℝ)/(1000:ℝ))*(x-0)^3*((10/23)-x)+((6191:ℝ)/(1000:ℝ))*(x-0)^4 by unfold d35;ring]
 positivity
lemma e104{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(13/40:ℝ)):0 < d258 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d258]
 have hy:0<(13/40)-x:=by linarith
 rw[show d258 x=((2^27*5^9:ℝ)/(13^9:ℝ))*((13/40)-x)^9+((2^24*3*5^8*107:ℝ)/(13^9:ℝ))*(x-0)*((13/40)-x)^8+((7641661440000000:ℝ)/(13^9:ℝ))*(x-0)^2*((13/40)-x)^7+((16616968192000000:ℝ)/(13^9:ℝ))*(x-0)^3*((13/40)-x)^6+((24001363865600000:ℝ)/(13^9:ℝ))*(x-0)^4*((13/40)-x)^5+((23982149358080000:ℝ)/(13^9:ℝ))*(x-0)^5*((13/40)-x)^4+((16583280900544000:ℝ)/(13^9:ℝ))*(x-0)^6*((13/40)-x)^3+((7624480166779200:ℝ)/(13^9:ℝ))*(x-0)^7*((13/40)-x)^2+((2101390979017560:ℝ)/(13^9:ℝ))*(x-0)^8*((13/40)-x)+((262548472801733:ℝ)/(13^9:ℝ))*(x-0)^9 by unfold d258;ring]
 positivity
lemma e105{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(7/19:ℝ)):0 < d179 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d179]
 have hy:0<(7/19)-x:=by linarith
 rw[show d179 x=((19^4:ℝ)/(7^4:ℝ))*((7/19)-x)^4+((425258:ℝ)/(7^4:ℝ))*(x-0)*((7/19)-x)^3+((599982:ℝ)/(7^4:ℝ))*(x-0)^2*((7/19)-x)^2+((425923:ℝ)/(7^4:ℝ))*(x-0)^3*((7/19)-x)+((130482:ℝ)/(7^4:ℝ))*(x-0)^4 by unfold d179;ring]
 positivity
lemma e107{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d195 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d195 x=64*((1/2)-x)^6+352*(x-0)*((1/2)-x)^5+832*(x-0)^2*((1/2)-x)^4+1064*(x-0)^3*((1/2)-x)^3+776*(x-0)^4*((1/2)-x)^2+302*(x-0)^5*((1/2)-x)+52*(x-0)^6 by unfold d195;ring]
 positivity
lemma e108{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d226 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d226 x=8*(x-0)*((1/2)-x)^2+8*(x-0)^2*((1/2)-x)+(x-0)^3 by unfold d226;ring]
 positivity
lemma e109{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d100 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d100 x=16*((1/2)-x)^4+64*(x-0)*((1/2)-x)^3+92*(x-0)^2*((1/2)-x)^2+58*(x-0)^3*((1/2)-x)+13*(x-0)^4 by unfold d100;ring]
 positivity
lemma e110{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d228 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d228 x=8*(x-0)*((1/2)-x)^2+14*(x-0)^2*((1/2)-x)+7*(x-0)^3 by unfold d228;ring]
 positivity
lemma e112{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(11/26:ℝ)):0 < d175 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d175]
 have hy:0<(11/26)-x:=by linarith
 rw[show d175 x=((456976:ℝ)/(11^4:ℝ))*((11/26)-x)^4+((1441232:ℝ)/(11^4:ℝ))*(x-0)*((11/26)-x)^3+((2072616:ℝ)/(11^4:ℝ))*(x-0)^2*((11/26)-x)^2+((1199562:ℝ)/(11^4:ℝ))*(x-0)^3*((11/26)-x)+((169766:ℝ)/(11^4:ℝ))*(x-0)^4 by unfold d175;ring]
 positivity
lemma e114{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(8/19:ℝ)):0 < d51 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d51]
 have hy:0<(8/19)-x:=by linarith
 rw[show d51 x=((19^5:ℝ)/(2^15:ℝ))*((8/19)-x)^5+((19^4*79:ℝ)/(2^15:ℝ))*(x-0)*((8/19)-x)^4+((9527151:ℝ)/(2^14:ℝ))*(x-0)^2*((8/19)-x)^3+((8874463:ℝ)/(2^14:ℝ))*(x-0)^3*((8/19)-x)^2+((9003663:ℝ)/(2^15:ℝ))*(x-0)^4*((8/19)-x)+((2325939:ℝ)/(2^15:ℝ))*(x-0)^5 by unfold d51;ring]
 positivity
lemma e115{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d31 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d31 x=8*((1/2)-x)^3+16*(x-0)*((1/2)-x)^2+12*(x-0)^2*((1/2)-x)+(x-0)^3 by unfold d31;ring]
 positivity
lemma e118{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(7/19:ℝ)):0 < d190 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d190]
 have hy:0<(7/19)-x:=by linarith
 rw[show d190 x=((1083:ℝ)/(49:ℝ))*(x-0)*((7/19)-x)^2+((1634:ℝ)/(49:ℝ))*(x-0)^2*((7/19)-x)+((845:ℝ)/(49:ℝ))*(x-0)^3 by unfold d190;ring]
 positivity
lemma e120{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d97 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d97 x=16*(x-0)*((1/2)-x)^3+32*(x-0)^2*((1/2)-x)^2+30*(x-0)^3*((1/2)-x)+13*(x-0)^4 by unfold d97;ring]
 positivity
lemma e121{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d98 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d98 x=16*((1/2)-x)^4+48*(x-0)*((1/2)-x)^3+60*(x-0)^2*((1/2)-x)^2+42*(x-0)^3*((1/2)-x)+13*(x-0)^4 by unfold d98;ring]
 positivity
lemma e122{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d45 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d45 x=4*(x-0)*((1/2)-x) by unfold d45;ring]
 positivity
lemma e124{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d50 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d50 x=6*(x-0)*((1/2)-x)+(x-0)^2 by unfold d50;ring]
 positivity
lemma e131{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(11/26:ℝ)):0 < d248 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d248]
 have hy:0<(11/26)-x:=by linarith
 rw[show d248 x=((2^7*13^7:ℝ)/(11^7:ℝ))*((11/26)-x)^7+((2^7*7*13^7:ℝ)/(11^7:ℝ))*(x-0)*((11/26)-x)^6+((167230367200:ℝ)/(11^7:ℝ))*(x-0)^2*((11/26)-x)^5+((274533358736:ℝ)/(11^7:ℝ))*(x-0)^3*((11/26)-x)^4+((268912501208:ℝ)/(11^7:ℝ))*(x-0)^4*((11/26)-x)^3+((157277838900:ℝ)/(11^7:ℝ))*(x-0)^5*((11/26)-x)^2+((50867068694:ℝ)/(11^7:ℝ))*(x-0)^6*((11/26)-x)+((7027365581:ℝ)/(11^7:ℝ))*(x-0)^7 by unfold d248;ring]
 positivity
lemma e133{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(7/19:ℝ)):0 < d52 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d52]
 have hy:0<(7/19)-x:=by linarith
 rw[show d52 x=((19^5:ℝ)/(7^5:ℝ))*((7/19)-x)^5+((10556001:ℝ)/(7^5:ℝ))*(x-0)*((7/19)-x)^4+((19479560:ℝ)/(7^5:ℝ))*(x-0)^2*((7/19)-x)^3+((18253965:ℝ)/(7^5:ℝ))*(x-0)^3*((7/19)-x)^2+((8095235:ℝ)/(7^5:ℝ))*(x-0)^4*((7/19)-x)+((1156893:ℝ)/(7^5:ℝ))*(x-0)^5 by unfold d52;ring]
 positivity
lemma e136{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d250 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d250 x=64*(x-0)*((1/2)-x)^6+352*(x-0)^2*((1/2)-x)^5+816*(x-0)^3*((1/2)-x)^4+1016*(x-0)^4*((1/2)-x)^3+716*(x-0)^5*((1/2)-x)^2+270*(x-0)^6*((1/2)-x)+43*(x-0)^7 by unfold d250;ring]
 positivity
lemma e137{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(7/19:ℝ)):0 < d4 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d4]
 have hy:0<(7/19)-x:=by linarith
 rw[show d4 x=((20577:ℝ)/(343:ℝ))*(x-0)*((7/19)-x)^3+((38988:ℝ)/(343:ℝ))*(x-0)^2*((7/19)-x)^2+((22762:ℝ)/(343:ℝ))*(x-0)^3*((7/19)-x)+((921:ℝ)/(343:ℝ))*(x-0)^4 by unfold d4;ring]
 positivity
lemma e139{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d233 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d233 x=32*(x-0)*((1/2)-x)^4+96*(x-0)^2*((1/2)-x)^3+124*(x-0)^3*((1/2)-x)^2+86*(x-0)^4*((1/2)-x)+27*(x-0)^5 by unfold d233;ring]
 positivity
lemma e140{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(7/15:ℝ)):0 < d38 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d38]
 have hy:0<(7/15)-x:=by linarith
 rw[show d38 x=((10125:ℝ)/(343:ℝ))*(x-0)*((7/15)-x)^3+((16200:ℝ)/(343:ℝ))*(x-0)^2*((7/15)-x)^2+((18195:ℝ)/(343:ℝ))*(x-0)^3*((7/15)-x)+((115:ℝ)/(343:ℝ))*(x-0)^4 by unfold d38;ring]
 positivity
lemma e141{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(7/18:ℝ)):0 < d3 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d3]
 have hy:0<(7/18)-x:=by linarith
 rw[show d3 x=((17496:ℝ)/(343:ℝ))*(x-0)*((7/18)-x)^3+((43416:ℝ)/(343:ℝ))*(x-0)^2*((7/18)-x)^2+((40518:ℝ)/(343:ℝ))*(x-0)^3*((7/18)-x)+((11168:ℝ)/(343:ℝ))*(x-0)^4 by unfold d3;ring]
 positivity
lemma e142{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(8/19:ℝ)):0 < d1 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d1]
 have hy:0<(8/19)-x:=by linarith
 rw[show d1 x=((20577:ℝ)/(512:ℝ))*(x-0)*((8/19)-x)^3+((35739:ℝ)/(512:ℝ))*(x-0)^2*((8/19)-x)^2+((36499:ℝ)/(512:ℝ))*(x-0)^3*((8/19)-x)+((16217:ℝ)/(512:ℝ))*(x-0)^4 by unfold d1;ring]
 positivity
lemma e145{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(8/19:ℝ)):0 < d241 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d241]
 have hy:0<(8/19)-x:=by linarith
 rw[show d241 x=((19^6:ℝ)/(2^17:ℝ))*(x-0)*((8/19)-x)^6+((7^2*19^5:ℝ)/(2^16:ℝ))*(x-0)^2*((8/19)-x)^5+((536792199:ℝ)/(2^17:ℝ))*(x-0)^3*((8/19)-x)^4+((160548613:ℝ)/(2^15:ℝ))*(x-0)^4*((8/19)-x)^3+((438548215:ℝ)/(2^17:ℝ))*(x-0)^5*((8/19)-x)^2+((79910067:ℝ)/(2^16:ℝ))*(x-0)^6*((8/19)-x)+((22417065:ℝ)/(2^17:ℝ))*(x-0)^7 by unfold d241;ring]
 positivity
lemma e146{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(11/34:ℝ)):0 < d7 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d7]
 have hy:0<(11/34)-x:=by linarith
 rw[show d7 x=((2^12*17^10:ℝ)/(11^10:ℝ))*(x-0)*((11/34)-x)^10+((2^14*17^9*37:ℝ)/(11^10:ℝ))*(x-0)^2*((11/34)-x)^9+((2^9*17^8*127*631:ℝ)/(11^10:ℝ))*(x-0)^3*((11/34)-x)^8+((2^7*17^7*13034039:ℝ)/(11^10:ℝ))*(x-0)^4*((11/34)-x)^7+((1082561286304377664:ℝ)/(11^10:ℝ))*(x-0)^5*((11/34)-x)^6+((1169995881175478848:ℝ)/(11^10:ℝ))*(x-0)^6*((11/34)-x)^5+((861025609601700624:ℝ)/(11^10:ℝ))*(x-0)^7*((11/34)-x)^4+((415023382477545728:ℝ)/(11^10:ℝ))*(x-0)^8*((11/34)-x)^3+((119228853934902716:ℝ)/(11^10:ℝ))*(x-0)^9*((11/34)-x)^2+((16044846931558804:ℝ)/(11^10:ℝ))*(x-0)^10*((11/34)-x)+((254545725436149:ℝ)/(11^10:ℝ))*(x-0)^11 by unfold d7;ring]
 positivity
lemma e147{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d131 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d131 x=2*((1/2)-x)+(x-0) by unfold d131;ring]
 positivity
lemma e149{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d55 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d55 x=32*((1/2)-x)^5+144*(x-0)*((1/2)-x)^4+272*(x-0)^2*((1/2)-x)^3+260*(x-0)^3*((1/2)-x)^2+128*(x-0)^4*((1/2)-x)+23*(x-0)^5 by unfold d55;ring]
 positivity
lemma e155{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(3997/12000:ℝ)):0 < d166 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d166]
 have hy:0<(3997/12000)-x:=by linarith
 rw[show d166 x=((2^20*3^4*5^12:ℝ)/(7^4*571^4:ℝ))*((3997/12000)-x)^4+((69130368000000000:ℝ)/(7^4*571^4:ℝ))*(x-0)*((3997/12000)-x)^3+((96778375776000000:ℝ)/(7^4*571^4:ℝ))*(x-0)^2*((3997/12000)-x)^2+((59148094708212000:ℝ)/(7^4*571^4:ℝ))*(x-0)^3*((3997/12000)-x)+((16889675657845944:ℝ)/(7^4*571^4:ℝ))*(x-0)^4 by unfold d166;ring]
 positivity
lemma e156{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(11/26:ℝ)):0 < d232 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d232]
 have hy:0<(11/26)-x:=by linarith
 rw[show d232 x=((913952:ℝ)/(11^4:ℝ))*(x-0)*((11/26)-x)^4+((2882464:ℝ)/(11^4:ℝ))*(x-0)^2*((11/26)-x)^3+((3736252:ℝ)/(11^4:ℝ))*(x-0)^3*((11/26)-x)^2+((2100254:ℝ)/(11^4:ℝ))*(x-0)^4*((11/26)-x)+((347155:ℝ)/(11^4:ℝ))*(x-0)^5 by unfold d232;ring]
 positivity
lemma e159{x:ℝ}(h0:(2/13:ℝ)≤x)(h1:x≤(11/38:ℝ)):0 < d12 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d12]
 have hx:0<x-(2/13):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d12]
 have hy:0<(11/38)-x:=by linarith
 rw[show d12 x=((2^16*3^5*13*19^13*37*9851*11959:ℝ)/(67^13:ℝ))*((11/38)-x)^13+((2^14*3*13*19^12*769*470032791871:ℝ)/(67^13:ℝ))*(x-(2/13))*((11/38)-x)^12+((2^13*11*13^2*19^11*1783330287158657:ℝ)/(67^13:ℝ))*(x-(2/13))^2*((11/38)-x)^11+((2^11*11*13^3*19^10*39263842310105057:ℝ)/(67^13:ℝ))*(x-(2/13))^3*((11/38)-x)^10+((2^10*3*13^4*19^9*339467*3170185499231:ℝ)/(67^13:ℝ))*(x-(2/13))^4*((11/38)-x)^9+((2^11*13^5*19^8*14593*296442689454827:ℝ)/(67^13:ℝ))*(x-(2/13))^5*((11/38)-x)^8+((75544722973821854596492116923248941056:ℝ)/(67^13:ℝ))*(x-(2/13))^6*((11/38)-x)^7+((76237324190773016994165945543708026048:ℝ)/(67^13:ℝ))*(x-(2/13))^7*((11/38)-x)^6+((57373870805708544756509894802123380928:ℝ)/(67^13:ℝ))*(x-(2/13))^8*((11/38)-x)^5+((2^4*13^9*19^4*43*33409192757490271847:ℝ)/(67^13:ℝ))*(x-(2/13))^9*((11/38)-x)^4+((12556732553071395172477928768639965120:ℝ)/(67^13:ℝ))*(x-(2/13))^10*((11/38)-x)^3+((3348335889475605122156266824287867420:ℝ)/(67^13:ℝ))*(x-(2/13))^11*((11/38)-x)^2+((538116784298529740133134730025572660:ℝ)/(67^13:ℝ))*(x-(2/13))^12*((11/38)-x)+((5^2*7*11*13^13*3461*19416174337453:ℝ)/(67^13:ℝ))*(x-(2/13))^13 by unfold d12;ring]
 positivity
lemma e160{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d107 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d107 x=64*(x-0)*((1/2)-x)^5+256*(x-0)^2*((1/2)-x)^4+440*(x-0)^3*((1/2)-x)^3+420*(x-0)^4*((1/2)-x)^2+226*(x-0)^5*((1/2)-x)+53*(x-0)^6 by unfold d107;ring]
 positivity
lemma e161{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(4003/12000:ℝ)):0 < d188 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d188]
 have hy:0<(4003/12000)-x:=by linarith
 rw[show d188 x=((144000000:ℝ)/(4003^2:ℝ))*((4003/12000)-x)^2+((191928000:ℝ)/(4003^2:ℝ))*(x-0)*((4003/12000)-x)+((144072054:ℝ)/(4003^2:ℝ))*(x-0)^2 by unfold d188;ring]
 positivity
lemma e162{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d189 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d189 x=8*(x-0)*((1/2)-x)^2+8*(x-0)^2*((1/2)-x)+6*(x-0)^3 by unfold d189;ring]
 positivity
lemma e163{x:ℝ}(h0:(2/13:ℝ)≤x)(h1:x≤(10/31:ℝ)):0 < d43 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d43]
 have hx:0<x-(2/13):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d43]
 have hy:0<(10/31)-x:=by linarith
 rw[show d43 x=((11*31^8*359*12163:ℝ)/(2^16*17^7:ℝ))*((10/31)-x)^8+((80729101315524180805:ℝ)/(2^14*17^7:ℝ))*(x-(2/13))*((10/31)-x)^7+((138706347769155847135:ℝ)/(2^13*17^7:ℝ))*(x-(2/13))^2*((10/31)-x)^6+((542990366882836942797:ℝ)/(2^14*17^7:ℝ))*(x-(2/13))^3*((10/31)-x)^5+((1324486961357234272871:ℝ)/(2^15*17^7:ℝ))*(x-(2/13))^4*((10/31)-x)^4+((515317720040564172823:ℝ)/(2^14*17^7:ℝ))*(x-(2/13))^5*((10/31)-x)^3+((31215578234929590853:ℝ)/(2^11*17^7:ℝ))*(x-(2/13))^6*((10/31)-x)^2+((68813809281606718199:ℝ)/(2^14*17^7:ℝ))*(x-(2/13))^7*((10/31)-x)+((13^8*64793*622571:ℝ)/(2^16*17^7:ℝ))*(x-(2/13))^8 by unfold d43;ring]
 positivity
lemma e164{x:ℝ}(h0:(2/13:ℝ)≤x)(h1:x≤(11/38:ℝ)):0 < d90 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d90]
 have hx:0<x-(2/13):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d90]
 have hy:0<(11/38)-x:=by linarith
 rw[show d90 x=((2^14*19^14*23*1301*1459*4463*14797:ℝ)/(67^14:ℝ))*((11/38)-x)^14+((2^13*11*13*17*19^13*593*75743*13878127:ℝ)/(67^14:ℝ))*(x-(2/13))*((11/38)-x)^13+((3354990474197871681566531359216301891584:ℝ)/(67^14:ℝ))*(x-(2/13))^2*((11/38)-x)^12+((13277905368676912858900115930325766041600:ℝ)/(67^14:ℝ))*(x-(2/13))^3*((11/38)-x)^11+((2^13*5*7*13^4*19^10*33071*21771308349997:ℝ)/(67^14:ℝ))*(x-(2/13))^4*((11/38)-x)^10+((71610688333052505848284228476713301425152:ℝ)/(67^14:ℝ))*(x-(2/13))^5*((11/38)-x)^9+((106432433532572823998956842623403249930240:ℝ)/(67^14:ℝ))*(x-(2/13))^6*((11/38)-x)^8+((2^7*3*13^7*19^7*5596940611350654505543:ℝ)/(67^14:ℝ))*(x-(2/13))^7*((11/38)-x)^7+((104537358887313808311856008035872971498944:ℝ)/(67^14:ℝ))*(x-(2/13))^8*((11/38)-x)^6+((69054192106361741195919399640804010961056:ℝ)/(67^14:ℝ))*(x-(2/13))^9*((11/38)-x)^5+((2^4*7*13^10*19^5*17518183*51055341040169:ℝ)/(67^14:ℝ))*(x-(2/13))^10*((11/38)-x)^4+((12303446172082048987485106043563075514856:ℝ)/(67^14:ℝ))*(x-(2/13))^11*((11/38)-x)^3+((3039442026243637622946917434763073665772:ℝ)/(67^14:ℝ))*(x-(2/13))^12*((11/38)-x)^2+((2*11*13^13*19*131*27807149004844051231:ℝ)/(67^14:ℝ))*(x-(2/13))^13*((11/38)-x)+((3^2*7*13^14*1483*88078397183754457:ℝ)/(67^14:ℝ))*(x-(2/13))^14 by unfold d90;ring]
 positivity
lemma e166{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(4003/12000:ℝ)):0 < d126 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d126]
 have hy:0<(4003/12000)-x:=by linarith
 rw[show d126 x=((2^40*3^8*5^24:ℝ)/(4003^8:ℝ))*((4003/12000)-x)^8+((2^35*3^7*5^21*91997:ℝ)/(4003^8:ℝ))*(x-0)*((4003/12000)-x)^7+((2^30*3^6*5^18*1601*2298391:ℝ)/(4003^8:ℝ))*(x-0)^2*((4003/12000)-x)^6+((2^25*3^5*5^15*769*47161*2304403:ℝ)/(4003^8:ℝ))*(x-0)^3*((4003/12000)-x)^5+((24435272917082168688384000000000000:ℝ)/(4003^8:ℝ))*(x-0)^4*((4003/12000)-x)^4+((18241900574037917873315904000000000:ℝ)/(4003^8:ℝ))*(x-0)^5*((4003/12000)-x)^3+((8442047475849346689443799024000000:ℝ)/(4003^8:ℝ))*(x-0)^6*((4003/12000)-x)^2+((2211574994424623410735907018244000:ℝ)/(4003^8:ℝ))*(x-0)^7*((4003/12000)-x)+((250651628160578629832773332253439:ℝ)/(4003^8:ℝ))*(x-0)^8 by unfold d126;ring]
 positivity
lemma e168{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(10/31:ℝ)):0 < d21 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d21]
 have hy:0<(10/31)-x:=by linarith
 rw[show d21 x=((31^8:ℝ)/(2^8*5^7:ℝ))*(x-0)*((10/31)-x)^8+((3*19*31^7:ℝ)/(5000000:ℝ))*(x-0)^2*((10/31)-x)^7+((4949608028937:ℝ)/(5000000:ℝ))*(x-0)^3*((10/31)-x)^6+((8739878588129:ℝ)/(5000000:ℝ))*(x-0)^4*((10/31)-x)^5+((3759549633127:ℝ)/(2000000:ℝ))*(x-0)^5*((10/31)-x)^4+((31^4*6768569:ℝ)/(5000000:ℝ))*(x-0)^6*((10/31)-x)^3+((2472157063457:ℝ)/(5000000:ℝ))*(x-0)^7*((10/31)-x)^2+((515551901407:ℝ)/(5000000:ℝ))*(x-0)^8*((10/31)-x)+((159332682961:ℝ)/(2^8*5^7:ℝ))*(x-0)^9 by unfold d21;ring]
 positivity
lemma e170{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d245 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d245 x=128*(x-0)*((1/2)-x)^6+640*(x-0)^2*((1/2)-x)^5+1392*(x-0)^3*((1/2)-x)^4+1720*(x-0)^4*((1/2)-x)^3+1292*(x-0)^5*((1/2)-x)^2+558*(x-0)^6*((1/2)-x)+107*(x-0)^7 by unfold d245;ring]
 positivity
lemma e171{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d111 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d111 x=64*(x-0)*((1/2)-x)^5+304*(x-0)^2*((1/2)-x)^4+584*(x-0)^3*((1/2)-x)^3+564*(x-0)^4*((1/2)-x)^2+274*(x-0)^5*((1/2)-x)+53*(x-0)^6 by unfold d111;ring]
 positivity
lemma e173{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(12/37:ℝ)):0 < d209 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d209]
 have hy:0<(12/37)-x:=by linarith
 rw[show d209 x=((37^4:ℝ)/(6912:ℝ))*(x-0)*((12/37)-x)^4+((354571:ℝ)/(432:ℝ))*(x-0)^2*((12/37)-x)^3+((401117:ℝ)/(384:ℝ))*(x-0)^3*((12/37)-x)^2+((492137:ℝ)/(864:ℝ))*(x-0)^4*((12/37)-x)+((1103485:ℝ)/(6912:ℝ))*(x-0)^5 by unfold d209;ring]
 positivity
lemma e174{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d2 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d2 x=16*(x-0)*((1/2)-x)^3+32*(x-0)^2*((1/2)-x)^2+30*(x-0)^3*((1/2)-x)+4*(x-0)^4 by unfold d2;ring]
 positivity
lemma e177{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(7/19:ℝ)):0 < d246 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d246]
 have hy:0<(7/19)-x:=by linarith
 rw[show d246 x=((19^7:ℝ)/(7^7:ℝ))*((7/19)-x)^7+((17*19^6:ℝ)/(7^6:ℝ))*(x-0)*((7/19)-x)^6+((2169062724:ℝ)/(7^6:ℝ))*(x-0)^2*((7/19)-x)^5+((3324358389:ℝ)/(7^6:ℝ))*(x-0)^3*((7/19)-x)^4+((3130694524:ℝ)/(7^6:ℝ))*(x-0)^4*((7/19)-x)^3+((1822342801:ℝ)/(7^6:ℝ))*(x-0)^5*((7/19)-x)^2+((87030108:ℝ)/(7^5:ℝ))*(x-0)^6*((7/19)-x)+((632103141:ℝ)/(7^7:ℝ))*(x-0)^7 by unfold d246;ring]
 positivity
lemma e179{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d234 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d234 x=32*((1/2)-x)^5+128*(x-0)*((1/2)-x)^4+216*(x-0)^2*((1/2)-x)^3+204*(x-0)^3*((1/2)-x)^2+110*(x-0)^4*((1/2)-x)+27*(x-0)^5 by unfold d234;ring]
 positivity
lemma e180{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d112 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d112 x=32*(x-0)*((1/2)-x)^5+144*(x-0)^2*((1/2)-x)^4+264*(x-0)^3*((1/2)-x)^3+244*(x-0)^4*((1/2)-x)^2+114*(x-0)^5*((1/2)-x)+21*(x-0)^6 by unfold d112;ring]
 positivity
lemma e181{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(10/23:ℝ)):0 < d206 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d206]
 have hy:0<(10/23)-x:=by linarith
 rw[show d206 x=((23^8:ℝ)/(2^8*5^8:ℝ))*((10/23)-x)^8+((3*23^7*29:ℝ)/(2^7*5^8:ℝ))*(x-0)*((10/23)-x)^7+((23^6*6701:ℝ)/(2^7*5^8:ℝ))*(x-0)^2*((10/23)-x)^6+((23^5*43*6917:ℝ)/(2^7*5^8:ℝ))*(x-0)^3*((10/23)-x)^5+((232441811261:ℝ)/(5000000:ℝ))*(x-0)^4*((10/23)-x)^4+((1815735297643:ℝ)/(2^7*5^8:ℝ))*(x-0)^5*((10/23)-x)^3+((890398480499:ℝ)/(2^7*5^8:ℝ))*(x-0)^6*((10/23)-x)^2+((250255041379:ℝ)/(2^7*5^8:ℝ))*(x-0)^7*((10/23)-x)+((62035019611:ℝ)/(2^8*5^8:ℝ))*(x-0)^8 by unfold d206;ring]
 positivity
lemma e183{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d227 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d227 x=8*((1/2)-x)^3+24*(x-0)*((1/2)-x)^2+22*(x-0)^2*((1/2)-x)+7*(x-0)^3 by unfold d227;ring]
 positivity
lemma e185{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(11/26:ℝ)):0 < d33 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d33]
 have hy:0<(11/26)-x:=by linarith
 rw[show d33 x=((17576:ℝ)/(1331:ℝ))*((11/26)-x)^3+((37856:ℝ)/(1331:ℝ))*(x-0)*((11/26)-x)^2+((41860:ℝ)/(1331:ℝ))*(x-0)^2*((11/26)-x)+((17587:ℝ)/(1331:ℝ))*(x-0)^3 by unfold d33;ring]
 positivity
lemma e187{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(10/23:ℝ)):0 < d256 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d256]
 have hy:0<(10/23)-x:=by linarith
 rw[show d256 x=((23^9:ℝ)/(2^9*5^9:ℝ))*((10/23)-x)^9+((23^8*197:ℝ)/(2^9*5^9:ℝ))*(x-0)*((10/23)-x)^8+((19*23^7*229:ℝ)/(2^7*5^9:ℝ))*(x-0)^2*((10/23)-x)^7+((23^6*226777:ℝ)/(2^7*5^9:ℝ))*(x-0)^3*((10/23)-x)^6+((99107601184189:ℝ)/(2^8*5^9:ℝ))*(x-0)^4*((10/23)-x)^5+((98944014530819:ℝ)/(2^8*5^9:ℝ))*(x-0)^5*((10/23)-x)^4+((33423325703633:ℝ)/(2^7*5^9:ℝ))*(x-0)^6*((10/23)-x)^3+((14732071111597:ℝ)/(2^7*5^9:ℝ))*(x-0)^7*((10/23)-x)^2+((15362364340487:ℝ)/(2^9*5^9:ℝ))*(x-0)^8*((10/23)-x)+((1802487457053:ℝ)/(2^9*5^9:ℝ))*(x-0)^9 by unfold d256;ring]
 positivity
lemma e188{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d54 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d54 x=32*((1/2)-x)^5+128*(x-0)*((1/2)-x)^4+208*(x-0)^2*((1/2)-x)^3+164*(x-0)^3*((1/2)-x)^2+64*(x-0)^4*((1/2)-x)+7*(x-0)^5 by unfold d54;ring]
 positivity
lemma e190{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d247 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d247 x=128*(x-0)*((1/2)-x)^6+640*(x-0)^2*((1/2)-x)^5+1296*(x-0)^3*((1/2)-x)^4+1336*(x-0)^4*((1/2)-x)^3+716*(x-0)^5*((1/2)-x)^2+174*(x-0)^6*((1/2)-x)+11*(x-0)^7 by unfold d247;ring]
 positivity
lemma e191{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(13/27:ℝ)):0 < d142 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d142]
 have hy:0<(13/27)-x:=by linarith
 rw[show d142 x=((3^7:ℝ)/(169:ℝ))*(x-0)*((13/27)-x)^2+((1566:ℝ)/(169:ℝ))*(x-0)^2*((13/27)-x)+((1407:ℝ)/(169:ℝ))*(x-0)^3 by unfold d142;ring]
 positivity
lemma e192{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(7/15:ℝ)):0 < d39 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d39]
 have hy:0<(7/15)-x:=by linarith
 rw[show d39 x=((759375:ℝ)/(7^5:ℝ))*((7/15)-x)^5+((3088125:ℝ)/(7^5:ℝ))*(x-0)*((7/15)-x)^4+((5751000:ℝ)/(7^5:ℝ))*(x-0)^2*((7/15)-x)^3+((5314725:ℝ)/(7^5:ℝ))*(x-0)^3*((7/15)-x)^2+((2796435:ℝ)/(7^5:ℝ))*(x-0)^4*((7/15)-x)+((315715:ℝ)/(7^5:ℝ))*(x-0)^5 by unfold d39;ring]
 positivity
lemma e194{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d158 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d158 x=4*((1/2)-x)^2+4*(x-0)*((1/2)-x)+2*(x-0)^2 by unfold d158;ring]
 positivity
lemma e195{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d148 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d148 x=32*(x-0)*((1/2)-x)^4+96*(x-0)^2*((1/2)-x)^3+124*(x-0)^3*((1/2)-x)^2+66*(x-0)^4*((1/2)-x)+21*(x-0)^5 by unfold d148;ring]
 positivity
lemma e196{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(14/29:ℝ)):0 < d154 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d154]
 have hy:0<(14/29)-x:=by linarith
 rw[show d154 x=((29^4:ℝ)/(38416:ℝ))*((14/29)-x)^4+((268279:ℝ)/(4802:ℝ))*(x-0)*((14/29)-x)^3+((1592013:ℝ)/(19208:ℝ))*(x-0)^2*((14/29)-x)^2+((215499:ℝ)/(4802:ℝ))*(x-0)^3*((14/29)-x)+((708821:ℝ)/(38416:ℝ))*(x-0)^4 by unfold d154;ring]
 positivity
lemma e197{x:ℝ}(h0:(2/13:ℝ)≤x)(h1:x≤(11/38:ℝ)):0 < d146 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d146]
 have hx:0<x-(2/13):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d146]
 have hy:0<(11/38)-x:=by linarith
 rw[show d146 x=((2^17*19^14*18757*56401*170111:ℝ)/(67^14:ℝ))*((11/38)-x)^14+((2^15*3*13*19^13*1489*3415470451583:ℝ)/(67^14:ℝ))*(x-(2/13))*((11/38)-x)^13+((2^14*13^2*19^12*59*137*37032744179183:ℝ)/(67^14:ℝ))*(x-(2/13))^2*((11/38)-x)^12+((7557895119339503310138749561188165570560:ℝ)/(67^14:ℝ))*(x-(2/13))^3*((11/38)-x)^11+((2^11*7*13^4*19^10*953*98953*90244495139:ℝ)/(67^14:ℝ))*(x-(2/13))^4*((11/38)-x)^10+((43851101723127231544728799126346365679616:ℝ)/(67^14:ℝ))*(x-(2/13))^5*((11/38)-x)^9+((2^11*13^6*19^9*21140016783153441751:ℝ)/(67^14:ℝ))*(x-(2/13))^6*((11/38)-x)^8+((2^7*3*13^7*19^8*179*1077997270303162663:ℝ)/(67^14:ℝ))*(x-(2/13))^7*((11/38)-x)^7+((70796071609690675721500855139007072778752:ℝ)/(67^14:ℝ))*(x-(2/13))^8*((11/38)-x)^6+((48390683116825154801097784175558926929248:ℝ)/(67^14:ℝ))*(x-(2/13))^9*((11/38)-x)^5+((24840804233514880573590989780961554757472:ℝ)/(67^14:ℝ))*(x-(2/13))^10*((11/38)-x)^4+((9294266796848391864084859949065926502792:ℝ)/(67^14:ℝ))*(x-(2/13))^11*((11/38)-x)^3+((2398238896923696975264747416535265897472:ℝ)/(67^14:ℝ))*(x-(2/13))^12*((11/38)-x)^2+((382406957125155984562013415108950267510:ℝ)/(67^14:ℝ))*(x-(2/13))^13*((11/38)-x)+((28460854910894642917607694640676319516:ℝ)/(67^14:ℝ))*(x-(2/13))^14 by unfold d146;ring]
 positivity
lemma e200{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d132 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d132 x=4*((1/2)-x)^2+8*(x-0)*((1/2)-x)+3*(x-0)^2 by unfold d132;ring]
 positivity
lemma e201{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(11/26:ℝ)):0 < d105 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d105]
 have hy:0<(11/26)-x:=by linarith
 rw[show d105 x=((23762752:ℝ)/(11^5:ℝ))*(x-0)*((11/26)-x)^5+((98706816:ℝ)/(11^5:ℝ))*(x-0)^2*((11/26)-x)^4+((172086616:ℝ)/(11^5:ℝ))*(x-0)^3*((11/26)-x)^3+((151749156:ℝ)/(11^5:ℝ))*(x-0)^4*((11/26)-x)^2+((69342624:ℝ)/(11^5:ℝ))*(x-0)^5*((11/26)-x)+((14574969:ℝ)/(11^5:ℝ))*(x-0)^6 by unfold d105;ring]
 positivity
lemma e202{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(13/30:ℝ)):0 < d40 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d40]
 have hy:0<(13/30)-x:=by linarith
 rw[show d40 x=((43740000000:ℝ)/(13^7:ℝ))*(x-0)*((13/30)-x)^7+((268272000000:ℝ)/(13^7:ℝ))*(x-0)^2*((13/30)-x)^6+((719838900000:ℝ)/(13^7:ℝ))*(x-0)^3*((13/30)-x)^5+((1086439230000:ℝ)/(13^7:ℝ))*(x-0)^4*((13/30)-x)^4+((994246272000:ℝ)/(13^7:ℝ))*(x-0)^5*((13/30)-x)^3+((549600834600:ℝ)/(13^7:ℝ))*(x-0)^6*((13/30)-x)^2+((170676597030:ℝ)/(13^7:ℝ))*(x-0)^7*((13/30)-x)+((21930757818:ℝ)/(13^7:ℝ))*(x-0)^8 by unfold d40;ring]
 positivity
lemma e203{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(8/23:ℝ)):1 < d119 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d119]
 have hy:0<(8/23)-x:=by linarith
 have hP:0<d119 x - 1:=by
  rw[show d119 x - 1=((23^7:ℝ)/(2^21:ℝ))*(x-0)*((8/23)-x)^7+((3*23^6*43:ℝ)/(2^21:ℝ))*(x-0)^2*((8/23)-x)^6+((45961925363:ℝ)/(2^21:ℝ))*(x-0)^3*((8/23)-x)^5+((60953007733:ℝ)/(2^21:ℝ))*(x-0)^4*((8/23)-x)^4+((47006316309:ℝ)/(2^21:ℝ))*(x-0)^5*((8/23)-x)^3+((19954711059:ℝ)/(2^21:ℝ))*(x-0)^6*((8/23)-x)^2+((3644906577:ℝ)/(2^21:ℝ))*(x-0)^7*((8/23)-x)+((11528071:ℝ)/(2^21:ℝ))*(x-0)^8 by unfold d119;ring]
  positivity
 linarith
lemma e206{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(3997/12000:ℝ)):0 < d163 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d163]
 have hy:0<(3997/12000)-x:=by linarith
 rw[show d163 x=((432000000:ℝ)/(15976009:ℝ))*(x-0)*((3997/12000)-x)^2+((432324000:ℝ)/(15976009:ℝ))*(x-0)^2*((3997/12000)-x)+((335820189:ℝ)/(15976009:ℝ))*(x-0)^3 by unfold d163;ring]
 positivity
lemma e207{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(11/26:ℝ)):0 < d29 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d29]
 have hy:0<(11/26)-x:=by linarith
 rw[show d29 x=((78:ℝ)/(11:ℝ))*(x-0)*((11/26)-x)+((45:ℝ)/(11:ℝ))*(x-0)^2 by unfold d29;ring]
 positivity
lemma e209{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d0 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d0 x=8*((1/2)-x)^3+16*(x-0)*((1/2)-x)^2+20*(x-0)^2*((1/2)-x)+2*(x-0)^3 by unfold d0;ring]
 positivity
lemma e210{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(11/26:ℝ)):0 < d121 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d121]
 have hy:0<(11/26)-x:=by linarith
 rw[show d121 x=((2^8*13^8:ℝ)/(11^8:ℝ))*((11/26)-x)^8+((1405566780800:ℝ)/(11^8:ℝ))*(x-0)*((11/26)-x)^7+((4103946084160:ℝ)/(11^8:ℝ))*(x-0)^2*((11/26)-x)^6+((6816903835872:ℝ)/(11^8:ℝ))*(x-0)^3*((11/26)-x)^5+((7095580139024:ℝ)/(11^8:ℝ))*(x-0)^4*((11/26)-x)^4+((4794512801208:ℝ)/(11^8:ℝ))*(x-0)^5*((11/26)-x)^3+((2088451679236:ℝ)/(11^8:ℝ))*(x-0)^6*((11/26)-x)^2+((546998553998:ℝ)/(11^8:ℝ))*(x-0)^7*((11/26)-x)+((66962646001:ℝ)/(11^8:ℝ))*(x-0)^8 by unfold d121;ring]
 positivity
lemma e212{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d236 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d236 x=32*((1/2)-x)^5+160*(x-0)*((1/2)-x)^4+312*(x-0)^2*((1/2)-x)^3+300*(x-0)^3*((1/2)-x)^2+142*(x-0)^4*((1/2)-x)+27*(x-0)^5 by unfold d236;ring]
 positivity
lemma e213{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):1 < d125 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 have hP:0<d125 x - 1:=by
  rw[show d125 x - 1=128*(x-0)*((1/2)-x)^7+832*(x-0)^2*((1/2)-x)^6+2336*(x-0)^3*((1/2)-x)^5+3664*(x-0)^4*((1/2)-x)^4+3464*(x-0)^5*((1/2)-x)^3+1972*(x-0)^6*((1/2)-x)^2+626*(x-0)^7*((1/2)-x)+85*(x-0)^8 by unfold d125;ring]
  positivity
 linarith
lemma e214{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(4003/12000:ℝ)):0 < d14 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d14]
 have hy:0<(4003/12000)-x:=by linarith
 rw[show d14 x=((2^15*3^3*5^9:ℝ)/(4003^3:ℝ))*((4003/12000)-x)^3+((4031136000000:ℝ)/(4003^3:ℝ))*(x-0)*((4003/12000)-x)^2+((4032000648000:ℝ)/(4003^3:ℝ))*(x-0)^2*((4003/12000)-x)+((894991243649:ℝ)/(4003^3:ℝ))*(x-0)^3 by unfold d14;ring]
 positivity
lemma e215{x:ℝ}(h0:(2/13:ℝ)≤x)(h1:x≤(11/38:ℝ)):0 < d222 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d222]
 have hx:0<x-(2/13):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d222]
 have hy:0<(11/38)-x:=by linarith
 rw[show d222 x=((2^16*3*7*19^15*31*383*4126685243:ℝ)/(67^15:ℝ))*((11/38)-x)^15+((2^14*7*13*19^14*73*220424590258259:ℝ)/(67^15:ℝ))*(x-(2/13))*((11/38)-x)^14+((2^15*3^2*13^2*19^13*131*592070433294793:ℝ)/(67^15:ℝ))*(x-(2/13))^2*((11/38)-x)^13+((2^13*7*13^3*19^12*2991796006390540649:ℝ)/(67^15:ℝ))*(x-(2/13))^3*((11/38)-x)^12+((2911411610378079442328337247274724010844160:ℝ)/(67^15:ℝ))*(x-(2/13))^4*((11/38)-x)^11+((2^11*7*13^5*19^10*47*4788331650194826469:ℝ)/(67^15:ℝ))*(x-(2/13))^5*((11/38)-x)^10+((2^11*3*5*13^6*19^9*571*507714849428047223:ℝ)/(67^15:ℝ))*(x-(2/13))^6*((11/38)-x)^9+((2^8*13^7*19^8*1043338631*70309857590879:ℝ)/(67^15:ℝ))*(x-(2/13))^7*((11/38)-x)^8+((22274180866565094175985936232165410449646976:ℝ)/(67^15:ℝ))*(x-(2/13))^8*((11/38)-x)^7+((2^6*3*13^9*19^6*3115156669*64175356933687:ℝ)/(67^15:ℝ))*(x-(2/13))^9*((11/38)-x)^6+((12627782361594725872373386329386480628200800:ℝ)/(67^15:ℝ))*(x-(2/13))^10*((11/38)-x)^5+((6278678874888292801797832593010714789815632:ℝ)/(67^15:ℝ))*(x-(2/13))^11*((11/38)-x)^4+((2280666653771611172994758162125278928989272:ℝ)/(67^15:ℝ))*(x-(2/13))^12*((11/38)-x)^3+((2^2*13^13*19^2*878467*1488431800395290011:ℝ)/(67^15:ℝ))*(x-(2/13))^13*((11/38)-x)^2+((2*13^14*19*317*57707171*32363283422903:ℝ)/(67^15:ℝ))*(x-(2/13))^14*((11/38)-x)+((3*11*13^15*1429*1777*901097*1654612789:ℝ)/(67^15:ℝ))*(x-(2/13))^15 by unfold d222;ring]
 positivity
lemma e216{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(7/15:ℝ)):0 < d204 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d204]
 have hy:0<(7/15)-x:=by linarith
 rw[show d204 x=((22781250:ℝ)/(7^6:ℝ))*(x-0)^2*((7/15)-x)^6+((120740625:ℝ)/(7^6:ℝ))*(x-0)^3*((7/15)-x)^5+((271906875:ℝ)/(7^6:ℝ))*(x-0)^4*((7/15)-x)^4+((330058125:ℝ)/(7^6:ℝ))*(x-0)^5*((7/15)-x)^3+((227661975:ℝ)/(7^6:ℝ))*(x-0)^6*((7/15)-x)^2+((83996715:ℝ)/(7^6:ℝ))*(x-0)^7*((7/15)-x)+((13386557:ℝ)/(7^6:ℝ))*(x-0)^8 by unfold d204;ring]
 positivity
lemma e217{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d211 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d211 x=(x-0) by unfold d211;ring]
 positivity
lemma e218{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d129 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d129 x=1 by unfold d129;ring]
 positivity
lemma e219{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(11/34:ℝ)):0 < d165 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d165]
 have hy:0<(11/34)-x:=by linarith
 rw[show d165 x=((4634413248:ℝ)/(11^6:ℝ))*(x-0)*((11/34)-x)^6+((23308372512:ℝ)/(11^6:ℝ))*(x-0)^2*((11/34)-x)^5+((50582990272:ℝ)/(11^6:ℝ))*(x-0)^3*((11/34)-x)^4+((59530074224:ℝ)/(11^6:ℝ))*(x-0)^4*((11/34)-x)^3+((40115357096:ℝ)/(11^6:ℝ))*(x-0)^5*((11/34)-x)^2+((14426660904:ℝ)/(11^6:ℝ))*(x-0)^6*((11/34)-x)+((2353978542:ℝ)/(11^6:ℝ))*(x-0)^7 by unfold d165;ring]
 positivity
lemma e221{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(11/34:ℝ)):0 < d17 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d17]
 have hy:0<(11/34)-x:=by linarith
 rw[show d17 x=((136306272:ℝ)/(11^5:ℝ))*(x-0)*((11/34)-x)^5+((549234096:ℝ)/(11^5:ℝ))*(x-0)^2*((11/34)-x)^4+((938500912:ℝ)/(11^5:ℝ))*(x-0)^3*((11/34)-x)^3+((812383624:ℝ)/(11^5:ℝ))*(x-0)^4*((11/34)-x)^2+((367479820:ℝ)/(11^5:ℝ))*(x-0)^5*((11/34)-x)+((56994787:ℝ)/(11^5:ℝ))*(x-0)^6 by unfold d17;ring]
 positivity
lemma e222{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d235 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d235 x=32*(x-0)*((1/2)-x)^4+96*(x-0)^2*((1/2)-x)^3+100*(x-0)^3*((1/2)-x)^2+38*(x-0)^4*((1/2)-x)+3*(x-0)^5 by unfold d235;ring]
 positivity
lemma e225{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(13/40:ℝ)):0 < d169 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d169]
 have hy:0<(13/40)-x:=by linarith
 rw[show d169 x=((2^19*5^6:ℝ)/(13^6:ℝ))*(x-0)*((13/40)-x)^6+((43827200000:ℝ)/(13^6:ℝ))*(x-0)^2*((13/40)-x)^5+((99284480000:ℝ)/(13^6:ℝ))*(x-0)^3*((13/40)-x)^4+((121159232000:ℝ)/(13^6:ℝ))*(x-0)^4*((13/40)-x)^3+((83893977600:ℝ)/(13^6:ℝ))*(x-0)^5*((13/40)-x)^2+((31137441360:ℝ)/(13^6:ℝ))*(x-0)^6*((13/40)-x)+((4893393221:ℝ)/(13^6:ℝ))*(x-0)^7 by unfold d169;ring]
 positivity
lemma e227{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d170 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d170 x=4*((1/2)-x)^2+4*(x-0)*((1/2)-x)+3*(x-0)^2 by unfold d170;ring]
 positivity
lemma e228{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d94 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d94 x=2*(x-0)*((1/2)-x)+(x-0)^2 by unfold d94;ring]
 positivity
lemma e229{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):1 < d251 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 have hP:0<d251 x - 1:=by
  rw[show d251 x - 1=64*(x-0)*((1/2)-x)^6+352*(x-0)^2*((1/2)-x)^5+816*(x-0)^3*((1/2)-x)^4+1016*(x-0)^4*((1/2)-x)^3+716*(x-0)^5*((1/2)-x)^2+270*(x-0)^6*((1/2)-x)+43*(x-0)^7 by unfold d251;ring]
  positivity
 linarith
lemma e230{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(7/19:ℝ)):0 < d194 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d194]
 have hy:0<(7/19)-x:=by linarith
 rw[show d194 x=((260642:ℝ)/(7^4:ℝ))*(x-0)^2*((7/19)-x)^4+((898529:ℝ)/(7^4:ℝ))*(x-0)^3*((7/19)-x)^3+((1202491:ℝ)/(7^4:ℝ))*(x-0)^4*((7/19)-x)^2+((719378:ℝ)/(7^4:ℝ))*(x-0)^5*((7/19)-x)+((169180:ℝ)/(7^4:ℝ))*(x-0)^6 by unfold d194;ring]
 positivity
lemma e231{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(11/34:ℝ)):0 < d87 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d87]
 have hy:0<(11/34)-x:=by linarith
 rw[show d87 x=((2^12*17^12:ℝ)/(11^12:ℝ))*((11/34)-x)^12+((2^11*3*5^3*17^11:ℝ)/(11^12:ℝ))*(x-0)*((11/34)-x)^11+((2^11*3*17^10*991:ℝ)/(11^11:ℝ))*(x-0)^2*((11/34)-x)^10+((2^10*17^10*53*353:ℝ)/(11^11:ℝ))*(x-0)^3*((11/34)-x)^9+((2^10*17^8*11598469:ℝ)/(11^11:ℝ))*(x-0)^4*((11/34)-x)^8+((2^12*17^7*283*267929:ℝ)/(11^11:ℝ))*(x-0)^5*((11/34)-x)^7+((143882530891904860480:ℝ)/(11^11:ℝ))*(x-0)^6*((11/34)-x)^6+((119799751732334964384:ℝ)/(11^11:ℝ))*(x-0)^7*((11/34)-x)^5+((72653893181523177008:ℝ)/(11^11:ℝ))*(x-0)^8*((11/34)-x)^4+((31040183825599659016:ℝ)/(11^11:ℝ))*(x-0)^9*((11/34)-x)^3+((8744694895806900300:ℝ)/(11^11:ℝ))*(x-0)^10*((11/34)-x)^2+((15650477373953249510:ℝ)/(11^12:ℝ))*(x-0)^11*((11/34)-x)+((1056144638972201593:ℝ)/(11^12:ℝ))*(x-0)^12 by unfold d87;ring]
 positivity
lemma e233{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(8/19:ℝ)):1 < d116 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d116]
 have hy:0<(8/19)-x:=by linarith
 have hP:0<d116 x - 1:=by
  rw[show d116 x - 1=((19^7:ℝ)/(2^21:ℝ))*(x-0)*((8/19)-x)^7+((19^6*101:ℝ)/(2^21:ℝ))*(x-0)^2*((8/19)-x)^6+((10847789719:ℝ)/(2^21:ℝ))*(x-0)^3*((8/19)-x)^5+((13515981873:ℝ)/(2^21:ℝ))*(x-0)^4*((8/19)-x)^4+((9782710481:ℝ)/(2^21:ℝ))*(x-0)^5*((8/19)-x)^3+((3966690743:ℝ)/(2^21:ℝ))*(x-0)^6*((8/19)-x)^2+((807371997:ℝ)/(2^21:ℝ))*(x-0)^7*((8/19)-x)+((95340187:ℝ)/(2^21:ℝ))*(x-0)^8 by unfold d116;ring]
  positivity
 linarith
lemma e234{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):1 < d239 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 have hP:0<d239 x - 1:=by
  rw[show d239 x - 1=16*(x-0)*((1/2)-x)^4+56*(x-0)^2*((1/2)-x)^3+76*(x-0)^3*((1/2)-x)^2+46*(x-0)^4*((1/2)-x)+11*(x-0)^5 by unfold d239;ring]
  positivity
 linarith
lemma e235{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d201 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d201 x=8*(x-0)*((1/2)-x)^2+8*(x-0)^2*((1/2)-x)+7*(x-0)^3 by unfold d201;ring]
 positivity
lemma e236{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d73 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d73 x=8*((1/2)-x)^3+16*(x-0)*((1/2)-x)^2+20*(x-0)^2*((1/2)-x)+3*(x-0)^3 by unfold d73;ring]
 positivity
lemma e237{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d124 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d124 x=128*(x-0)*((1/2)-x)^7+832*(x-0)^2*((1/2)-x)^6+2336*(x-0)^3*((1/2)-x)^5+3664*(x-0)^4*((1/2)-x)^4+3464*(x-0)^5*((1/2)-x)^3+1972*(x-0)^6*((1/2)-x)^2+626*(x-0)^7*((1/2)-x)+85*(x-0)^8 by unfold d124;ring]
 positivity
lemma e238{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d108 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d108 x=64*((1/2)-x)^6+320*(x-0)*((1/2)-x)^5+688*(x-0)^2*((1/2)-x)^4+840*(x-0)^3*((1/2)-x)^3+628*(x-0)^4*((1/2)-x)^2+274*(x-0)^5*((1/2)-x)+53*(x-0)^6 by unfold d108;ring]
 positivity
lemma e241{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d30 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d30 x=4*(x-0)^2*((1/2)-x)+(x-0)^3 by unfold d30;ring]
 positivity
lemma e242{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(13/30:ℝ)):0 < d185 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d185]
 have hy:0<(13/30)-x:=by linarith
 rw[show d185 x=((729000000:ℝ)/(13^6:ℝ))*((13/30)-x)^6+((3742200000:ℝ)/(13^6:ℝ))*(x-0)*((13/30)-x)^5+((8597340000:ℝ)/(13^6:ℝ))*(x-0)^2*((13/30)-x)^4+((10776213000:ℝ)/(13^6:ℝ))*(x-0)^3*((13/30)-x)^3+((7848516600:ℝ)/(13^6:ℝ))*(x-0)^4*((13/30)-x)^2+((2975202600:ℝ)/(13^6:ℝ))*(x-0)^5*((13/30)-x)+((584233495:ℝ)/(13^6:ℝ))*(x-0)^6 by unfold d185;ring]
 positivity
lemma e245{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(12/37:ℝ)):0 < d217 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d217]
 have hy:0<(12/37)-x:=by linarith
 rw[show d217 x=((37^11:ℝ)/(2^22*3^11:ℝ))*((12/37)-x)^11+((7*37^10*53:ℝ)/(2^22*3^11:ℝ))*(x-0)*((12/37)-x)^10+((37^9*63703:ℝ)/(2^22*3^11:ℝ))*(x-0)^2*((12/37)-x)^9+((13*23*37^8*41*181:ℝ)/(2^22*3^10:ℝ))*(x-0)^3*((12/37)-x)^8+((5*37^7*15632651:ℝ)/(2^21*3^10:ℝ))*(x-0)^4*((12/37)-x)^7+((37^6*313*12444941:ℝ)/(2^21*3^10:ℝ))*(x-0)^5*((12/37)-x)^6+((9736390904543063537:ℝ)/(2^21*3^10:ℝ))*(x-0)^6*((12/37)-x)^5+((6897767304321500239:ℝ)/(2^21*3^10:ℝ))*(x-0)^7*((12/37)-x)^4+((7023118543388702587:ℝ)/(2^22*3^10:ℝ))*(x-0)^8*((12/37)-x)^3+((7410246759497681767:ℝ)/(2^22*3^11:ℝ))*(x-0)^9*((12/37)-x)^2+((1632723711531604535:ℝ)/(2^22*3^11:ℝ))*(x-0)^10*((12/37)-x)+((171137598585953401:ℝ)/(2^22*3^11:ℝ))*(x-0)^11 by unfold d217;ring]
 positivity
lemma e246{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(12/37:ℝ)):0 < d79 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d79]
 have hy:0<(12/37)-x:=by linarith
 rw[show d79 x=((37^7:ℝ)/(35831808:ℝ))*((12/37)-x)^7+((5*37^6*47:ℝ)/(35831808:ℝ))*(x-0)*((12/37)-x)^6+((5*37^5*1619:ℝ)/(11943936:ℝ))*(x-0)^2*((12/37)-x)^5+((2656418933951:ℝ)/(35831808:ℝ))*(x-0)^3*((12/37)-x)^4+((2547002375591:ℝ)/(35831808:ℝ))*(x-0)^4*((12/37)-x)^3+((492810422755:ℝ)/(11943936:ℝ))*(x-0)^5*((12/37)-x)^2+((481442110891:ℝ)/(35831808:ℝ))*(x-0)^6*((12/37)-x)+((66337756501:ℝ)/(35831808:ℝ))*(x-0)^7 by unfold d79;ring]
 positivity
lemma e247{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):1 < d212 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 have hP:0<d212 x - 1:=by
  rw[show d212 x - 1=(x-0) by unfold d212;ring]
  positivity
 linarith
lemma e248{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d238 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d238 x=16*(x-0)*((1/2)-x)^4+56*(x-0)^2*((1/2)-x)^3+76*(x-0)^3*((1/2)-x)^2+46*(x-0)^4*((1/2)-x)+11*(x-0)^5 by unfold d238;ring]
 positivity
lemma e249{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d102 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d102 x=8*(x-0)*((1/2)-x)^3+20*(x-0)^2*((1/2)-x)^2+18*(x-0)^3*((1/2)-x)+5*(x-0)^4 by unfold d102;ring]
 positivity
lemma e250{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(13/30:ℝ)):0 < d77 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d77]
 have hy:0<(13/30)-x:=by linarith
 rw[show d77 x=((2^8*3^8*5^8:ℝ)/(13^8:ℝ))*(x-0)*((13/30)-x)^8+((4964490000000:ℝ)/(13^8:ℝ))*(x-0)^2*((13/30)-x)^7+((16011027000000:ℝ)/(13^8:ℝ))*(x-0)^3*((13/30)-x)^6+((28767020400000:ℝ)/(13^8:ℝ))*(x-0)^4*((13/30)-x)^5+((31384174950000:ℝ)/(13^8:ℝ))*(x-0)^5*((13/30)-x)^4+((21131635266000:ℝ)/(13^8:ℝ))*(x-0)^6*((13/30)-x)^3+((8447736201300:ℝ)/(13^8:ℝ))*(x-0)^7*((13/30)-x)^2+((1780756048680:ℝ)/(13^8:ℝ))*(x-0)^8*((13/30)-x)+((137521986891:ℝ)/(13^8:ℝ))*(x-0)^9 by unfold d77;ring]
 positivity
lemma e251{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(10/31:ℝ)):0 < d140 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d140]
 have hy:0<(10/31)-x:=by linarith
 rw[show d140 x=((31^11:ℝ)/(2^9*5^11:ℝ))*(x-0)*((10/31)-x)^11+((7*31^10*43:ℝ)/(2^9*5^11:ℝ))*(x-0)^2*((10/31)-x)^10+((19*31^9*439:ℝ)/(2^9*5^10:ℝ))*(x-0)^3*((10/31)-x)^9+((31^8*700393:ℝ)/(2^9*5^10:ℝ))*(x-0)^4*((10/31)-x)^8+((3*31^7*41*160681:ℝ)/(2^8*5^10:ℝ))*(x-0)^5*((10/31)-x)^7+((17*31^6*231528643:ℝ)/(2^8*5^11:ℝ))*(x-0)^6*((10/31)-x)^6+((3243402007030916421:ℝ)/(2^8*5^11:ℝ))*(x-0)^7*((10/31)-x)^5+((438762027097921083:ℝ)/(2^8*5^10:ℝ))*(x-0)^8*((10/31)-x)^4+((429266501155644963:ℝ)/(2^9*5^10:ℝ))*(x-0)^9*((10/31)-x)^3+((146917964271604281:ℝ)/(2^9*5^10:ℝ))*(x-0)^10*((10/31)-x)^2+((160346439546858991:ℝ)/(2^9*5^11:ℝ))*(x-0)^11*((10/31)-x)+((16965478585391541:ℝ)/(2^9*5^11:ℝ))*(x-0)^12 by unfold d140;ring]
 positivity
lemma e252{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d28 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d28 x=4*(x-0)*((1/2)-x)+(x-0)^2 by unfold d28;ring]
 positivity
lemma e254{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(13/40:ℝ)):0 < d83 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d83]
 have hy:0<(13/40)-x:=by linarith
 rw[show d83 x=((2^30*5^10:ℝ)/(13^10:ℝ))*((13/40)-x)^10+((2^27*5^9*19^2:ℝ)/(13^10:ℝ))*(x-0)*((13/40)-x)^9+((2^26*3*5^8*4999:ℝ)/(13^10:ℝ))*(x-0)^2*((13/40)-x)^8+((2^22*3*5^9*40111:ℝ)/(13^10:ℝ))*(x-0)^3*((13/40)-x)^7+((1639657631744000000:ℝ)/(13^10:ℝ))*(x-0)^4*((13/40)-x)^6+((1871078671667200000:ℝ)/(13^10:ℝ))*(x-0)^5*((13/40)-x)^5+((1464651693544960000:ℝ)/(13^10:ℝ))*(x-0)^6*((13/40)-x)^4+((763827473092928000:ℝ)/(13^10:ℝ))*(x-0)^7*((13/40)-x)^3+((247738082951870400:ℝ)/(13^10:ℝ))*(x-0)^8*((13/40)-x)^2+((43028423512771720:ℝ)/(13^10:ℝ))*(x-0)^9*((13/40)-x)+((2665825373577471:ℝ)/(13^10:ℝ))*(x-0)^10 by unfold d83;ring]
 positivity
lemma e256{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(5/19:ℝ)):1 < d122 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d122]
 have hy:0<(5/19)-x:=by linarith
 have hP:0<d122 x - 1:=by
  rw[show d122 x - 1=((19^7:ℝ)/(5^7:ℝ))*(x-0)*((5/19)-x)^7+((19^6*113:ℝ)/(5^7:ℝ))*(x-0)^2*((5/19)-x)^6+((13187703274:ℝ)/(5^7:ℝ))*(x-0)^3*((5/19)-x)^5+((3492993763:ℝ)/(5^6:ℝ))*(x-0)^4*((5/19)-x)^4+((2605061918:ℝ)/(5^6:ℝ))*(x-0)^5*((5/19)-x)^3+((5190558719:ℝ)/(5^7:ℝ))*(x-0)^6*((5/19)-x)^2+((866849578:ℝ)/(5^7:ℝ))*(x-0)^7*((5/19)-x)+((1943969:ℝ)/(5^7:ℝ))*(x-0)^8 by unfold d122;ring]
  positivity
 linarith
lemma e257{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d237 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d237 x=32*(x-0)*((1/2)-x)^4+120*(x-0)^2*((1/2)-x)^3+172*(x-0)^3*((1/2)-x)^2+110*(x-0)^4*((1/2)-x)+27*(x-0)^5 by unfold d237;ring]
 positivity
lemma e258{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):1 < d120 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 have hP:0<d120 x - 1:=by
  rw[show d120 x - 1=128*(x-0)*((1/2)-x)^7+640*(x-0)^2*((1/2)-x)^6+1376*(x-0)^3*((1/2)-x)^5+1744*(x-0)^4*((1/2)-x)^4+1544*(x-0)^5*((1/2)-x)^3+1012*(x-0)^6*((1/2)-x)^2+434*(x-0)^7*((1/2)-x)+85*(x-0)^8 by unfold d120;ring]
  positivity
 linarith
lemma e259{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):1 < d95 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 have hP:0<d95 x - 1:=by
  rw[show d95 x - 1=2*(x-0)*((1/2)-x)+(x-0)^2 by unfold d95;ring]
  positivity
 linarith
lemma e261{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d32 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d32 x=8*((1/2)-x)^3+20*(x-0)*((1/2)-x)^2+20*(x-0)^2*((1/2)-x)+5*(x-0)^3 by unfold d32;ring]
 positivity
lemma e265{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(13/30:ℝ)):0 < d198 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d198]
 have hy:0<(13/30)-x:=by linarith
 rw[show d198 x=((2430000:ℝ)/(13^4:ℝ))*(x-0)*((13/30)-x)^4+((6561000:ℝ)/(13^4:ℝ))*(x-0)^2*((13/30)-x)^3+((8449200:ℝ)/(13^4:ℝ))*(x-0)^3*((13/30)-x)^2+((3969450:ℝ)/(13^4:ℝ))*(x-0)^4*((13/30)-x)+((1507715:ℝ)/(13^4:ℝ))*(x-0)^5 by unfold d198;ring]
 positivity
lemma e266{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(10/23:ℝ)):1 < d41 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d41]
 have hy:0<(10/23)-x:=by linarith
 have hP:0<d41 x - 1:=by
  rw[show d41 x - 1=((23^7:ℝ)/(2^7*5^7:ℝ))*(x-0)*((10/23)-x)^7+((11^2*23^6:ℝ)/(2^7*5^7:ℝ))*(x-0)^2*((10/23)-x)^6+((40478161127:ℝ)/(2^7*5^7:ℝ))*(x-0)^3*((10/23)-x)^5+((9959261349:ℝ)/(2000000:ℝ))*(x-0)^4*((10/23)-x)^4+((7085659289:ℝ)/(2000000:ℝ))*(x-0)^5*((10/23)-x)^3+((13941055987:ℝ)/(2^7*5^7:ℝ))*(x-0)^6*((10/23)-x)^2+((2698921269:ℝ)/(2^7*5^7:ℝ))*(x-0)^7*((10/23)-x)+((498987:ℝ)/(2^7*5^7:ℝ))*(x-0)^8 by unfold d41;ring]
  positivity
 linarith
lemma e267{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(3997/12000:ℝ)):0 < d25 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d25]
 have hy:0<(3997/12000)-x:=by linarith
 rw[show d25 x=((2^26*3^5*5^15:ℝ)/(7^5*571^5:ℝ))*(x-0)*((3997/12000)-x)^5+((2^22*3^4*5^12*26003:ℝ)/(7^5*571^5:ℝ))*(x-0)^2*((3997/12000)-x)^4+((3843777132864000000000:ℝ)/(7^5*571^5:ℝ))*(x-0)^3*((3997/12000)-x)^3+((3466066331562768000000:ℝ)/(7^5*571^5:ℝ))*(x-0)^4*((3997/12000)-x)^2+((1588657302338607552000:ℝ)/(7^5*571^5:ℝ))*(x-0)^5*((3997/12000)-x)+((284795625014843917346:ℝ)/(7^5*571^5:ℝ))*(x-0)^6 by unfold d25;ring]
 positivity
lemma e268{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d130 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d130 x=2*((1/2)-x) by unfold d130;ring]
 positivity
lemma e269{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(12/37:ℝ)):0 < d44 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d44]
 have hy:0<(12/37)-x:=by linarith
 rw[show d44 x=((37^8:ℝ)/(2^16*3^8:ℝ))*((12/37)-x)^8+((37^8:ℝ)/(53747712:ℝ))*(x-0)*((12/37)-x)^7+((37^6*9439:ℝ)/(2^14*3^8:ℝ))*(x-0)^2*((12/37)-x)^6+((37^5*181*1879:ℝ)/(53747712:ℝ))*(x-0)^3*((12/37)-x)^5+((37^4*613*98999:ℝ)/(2^15*3^8:ℝ))*(x-0)^4*((12/37)-x)^4+((21752654639191:ℝ)/(53747712:ℝ))*(x-0)^5*((12/37)-x)^3+((20629881533527:ℝ)/(2^14*3^8:ℝ))*(x-0)^6*((12/37)-x)^2+((2772529144921:ℝ)/(53747712:ℝ))*(x-0)^7*((12/37)-x)+((2580188656609:ℝ)/(2^16*3^8:ℝ))*(x-0)^8 by unfold d44;ring]
 positivity
lemma e271{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(3/16:ℝ)):0 < d59 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d59]
 have hy:0<(3/16)-x:=by linarith
 rw[show d59 x=((2^40:ℝ)/(3^10:ℝ))*((3/16)-x)^10+((2^38*37:ℝ)/(3^10:ℝ))*(x-0)*((3/16)-x)^9+((2^33*61:ℝ)/(729:ℝ))*(x-0)^2*((3/16)-x)^8+((2^29*5*7*1867:ℝ)/(3^9:ℝ))*(x-0)^3*((3/16)-x)^7+((57242099384320:ℝ)/(3^9:ℝ))*(x-0)^4*((3/16)-x)^6+((792606015488:ℝ)/(243:ℝ))*(x-0)^5*((3/16)-x)^5+((50098530549760:ℝ)/(3^9:ℝ))*(x-0)^6*((3/16)-x)^4+((26835083677696:ℝ)/(3^9:ℝ))*(x-0)^7*((3/16)-x)^3+((349316520704:ℝ)/(729:ℝ))*(x-0)^8*((3/16)-x)^2+((5882667618976:ℝ)/(3^10:ℝ))*(x-0)^9*((3/16)-x)+((548242532689:ℝ)/(3^10:ℝ))*(x-0)^10 by unfold d59;ring]
 positivity
lemma e272{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(3/16:ℝ)):0 < d86 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d86]
 have hy:0<(3/16)-x:=by linarith
 rw[show d86 x=((2^48:ℝ)/(3^12:ℝ))*((3/16)-x)^12+((2^44*61:ℝ)/(3^11:ℝ))*(x-0)*((3/16)-x)^11+((2^42*5*257:ℝ)/(3^11:ℝ))*(x-0)^2*((3/16)-x)^10+((2^37*7^2*8069:ℝ)/(3^12:ℝ))*(x-0)^3*((3/16)-x)^9+((2^32*61*50047:ℝ)/(3^10:ℝ))*(x-0)^4*((3/16)-x)^8+((2^29*7*107*50527:ℝ)/(3^10:ℝ))*(x-0)^5*((3/16)-x)^7+((2^24*5*823548361:ℝ)/(3^11:ℝ))*(x-0)^6*((3/16)-x)^6+((19229547990876160:ℝ)/(3^10:ℝ))*(x-0)^7*((3/16)-x)^5+((11738303092424704:ℝ)/(3^10:ℝ))*(x-0)^8*((3/16)-x)^4+((45960462770778112:ℝ)/(3^12:ℝ))*(x-0)^9*((3/16)-x)^3+((4507177265876224:ℝ)/(3^11:ℝ))*(x-0)^10*((3/16)-x)^2+((804743524308112:ℝ)/(3^11:ℝ))*(x-0)^11*((3/16)-x)+((197714425522879:ℝ)/(3^12:ℝ))*(x-0)^12 by unfold d86;ring]
 positivity
lemma e273{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(1/5:ℝ)):0 < d215 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d215]
 have hy:0<(1/5)-x:=by linarith
 rw[show d215 x=5^11*((1/5)-x)^11+507812500*(x-0)*((1/5)-x)^10+5^9*1237*(x-0)^2*((1/5)-x)^9+6937500000*(x-0)^3*((1/5)-x)^8+13351171875*(x-0)^4*((1/5)-x)^7+18071500000*(x-0)^5*((1/5)-x)^6+17546575000*(x-0)^6*((1/5)-x)^5+12217016250*(x-0)^7*((1/5)-x)^4+5976846125*(x-0)^8*((1/5)-x)^3+1956847150*(x-0)^9*((1/5)-x)^2+386017795*(x-0)^10*((1/5)-x)+34778646*(x-0)^11 by unfold d215;ring]
 positivity
lemma e274{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(3/16:ℝ)):0 < d181 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d181]
 have hy:0<(3/16)-x:=by linarith
 rw[show d181 x=((2^36:ℝ)/(3^9:ℝ))*((3/16)-x)^9+((2^36:ℝ)/(3^7:ℝ))*(x-0)*((3/16)-x)^8+((2^28*11*31:ℝ)/(729:ℝ))*(x-0)^2*((3/16)-x)^7+((1919565168640:ℝ)/(3^8:ℝ))*(x-0)^3*((3/16)-x)^6+((958445649920:ℝ)/(3^7:ℝ))*(x-0)^4*((3/16)-x)^5+((319157174272:ℝ)/(729:ℝ))*(x-0)^5*((3/16)-x)^4+((1914302488576:ℝ)/(3^8:ℝ))*(x-0)^6*((3/16)-x)^3+((273637271296:ℝ)/(3^7:ℝ))*(x-0)^7*((3/16)-x)^2+((22843279376:ℝ)/(729:ℝ))*(x-0)^8*((3/16)-x)+((68742520471:ℝ)/(3^9:ℝ))*(x-0)^9 by unfold d181;ring]
 positivity
lemma e275{x:ℝ}(h0:(2/13:ℝ)≤x)(h1:x≤(1/5:ℝ)):1 < d18 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d18]
 have hx:0<x-(2/13):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d18]
 have hy:0<(1/5)-x:=by linarith
 have hP:0<d18 x - 1:=by
  rw[show d18 x - 1=((2^2*5^15*81597539402653:ℝ)/(3^13:ℝ))*((1/5)-x)^15+((2*5^14*13*907288024967369:ℝ)/(3^13:ℝ))*(x-(2/13))*((1/5)-x)^14+((968215466362876938476562500:ℝ)/(3^13:ℝ))*(x-(2/13))^2*((1/5)-x)^13+((4016965662396530416015625000:ℝ)/(3^13:ℝ))*(x-(2/13))^3*((1/5)-x)^12+((11494759764270370439160156250:ℝ)/(3^13:ℝ))*(x-(2/13))^4*((1/5)-x)^11+((24021245194839369225429687500:ℝ)/(3^13:ℝ))*(x-(2/13))^5*((1/5)-x)^10+((12617214960211829396457031250:ℝ)/(3^12:ℝ))*(x-(2/13))^6*((1/5)-x)^9+((5^8*13^7*17*1063*34442344759:ℝ)/(3^12:ℝ))*(x-(2/13))^7*((1/5)-x)^8+((2^7*5^7*13^8*829399*2107663:ℝ)/(3^12:ℝ))*(x-(2/13))^8*((1/5)-x)^7+((30878976205012670822384984375:ℝ)/(3^13:ℝ))*(x-(2/13))^9*((1/5)-x)^6+((2*5^6*7*13^10*103*5489091143:ℝ)/(3^13:ℝ))*(x-(2/13))^10*((1/5)-x)^5+((7059538459470744744841175000:ℝ)/(3^13:ℝ))*(x-(2/13))^11*((1/5)-x)^4+((2^2*5^4*13^12*1619*22447807:ℝ)/(3^13:ℝ))*(x-(2/13))^12*((1/5)-x)^3+((2^6*5^2*13^13*892482559:ℝ)/(3^13:ℝ))*(x-(2/13))^13*((1/5)-x)^2+((2^2*5*13^14*191*601*5927:ℝ)/(3^13:ℝ))*(x-(2/13))^14*((1/5)-x)+((5*13^15*3921023:ℝ)/(3^12:ℝ))*(x-(2/13))^15 by unfold d18;ring]
  positivity
 linarith
lemma e276{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(3/16:ℝ)):0 < d138 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d138]
 have hy:0<(3/16)-x:=by linarith
 rw[show d138 x=((2^32:ℝ)/(3^8:ℝ))*((3/16)-x)^8+((2^29*61:ℝ)/(3^8:ℝ))*(x-0)*((3/16)-x)^7+((109890764800:ℝ)/(3^8:ℝ))*(x-0)^2*((3/16)-x)^6+((2^20*201953:ℝ)/(3^8:ℝ))*(x-0)^3*((3/16)-x)^5+((2^19*488573:ℝ)/(3^8:ℝ))*(x-0)^4*((3/16)-x)^4+((199055409152:ℝ)/(3^8:ℝ))*(x-0)^5*((3/16)-x)^3+((97001803264:ℝ)/(3^8:ℝ))*(x-0)^6*((3/16)-x)^2+((27091142000:ℝ)/(3^8:ℝ))*(x-0)^7*((3/16)-x)+((3319030087:ℝ)/(3^8:ℝ))*(x-0)^8 by unfold d138;ring]
 positivity
lemma e277{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(1/5:ℝ)):0 < d72 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d72]
 have hy:0<(1/5)-x:=by linarith
 rw[show d72 x=5^7*((1/5)-x)^7+515625*(x-0)*((1/5)-x)^6+1471875*(x-0)^2*((1/5)-x)^5+2351250*(x-0)^3*((1/5)-x)^4+2267375*(x-0)^4*((1/5)-x)^3+1318625*(x-0)^5*((1/5)-x)^2+427935*(x-0)^6*((1/5)-x)+59727*(x-0)^7 by unfold d72;ring]
 positivity
lemma e278{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(2/13:ℝ)):1 < d43 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d43]
 have hy:0<(2/13)-x:=by linarith
 have hP:0<d43 x - 1:=by
  rw[show d43 x - 1=((13^7:ℝ)/(128:ℝ))*(x-0)*((2/13)-x)^7+((13^6*73:ℝ)/(128:ℝ))*(x-0)^2*((2/13)-x)^6+((829097269:ℝ)/(128:ℝ))*(x-0)^3*((2/13)-x)^5+((1045818137:ℝ)/(128:ℝ))*(x-0)^4*((2/13)-x)^4+((746265975:ℝ)/(128:ℝ))*(x-0)^5*((2/13)-x)^3+((286424411:ℝ)/(128:ℝ))*(x-0)^6*((2/13)-x)^2+((46938671:ℝ)/(128:ℝ))*(x-0)^7*((2/13)-x)+((403979:ℝ)/(128:ℝ))*(x-0)^8 by unfold d43;ring]
  positivity
 linarith
lemma e279{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(3/16:ℝ)):0 < d162 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d162]
 have hy:0<(3/16)-x:=by linarith
 rw[show d162 x=((2^24:ℝ)/(243:ℝ))*(x-0)*((3/16)-x)^6+((2^20*29:ℝ)/(81:ℝ))*(x-0)^2*((3/16)-x)^5+((7733248:ℝ)/(9:ℝ))*(x-0)^3*((3/16)-x)^4+((256778240:ℝ)/(243:ℝ))*(x-0)^4*((3/16)-x)^3+((59581952:ℝ)/(81:ℝ))*(x-0)^5*((3/16)-x)^2+((2470000:ℝ)/(9:ℝ))*(x-0)^6*((3/16)-x)+((10422913:ℝ)/(243:ℝ))*(x-0)^7 by unfold d162;ring]
 positivity
lemma e280{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(3/16:ℝ)):1 < d183 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d183]
 have hy:0<(3/16)-x:=by linarith
 have hP:0<d183 x - 1:=by
  rw[show d183 x - 1=((2^32:ℝ)/(3^8:ℝ))*(x-0)*((3/16)-x)^8+((2^29*5*11:ℝ)/(3^8:ℝ))*(x-0)^2*((3/16)-x)^7+((89758105600:ℝ)/(3^8:ℝ))*(x-0)^3*((3/16)-x)^6+((157678567424:ℝ)/(3^8:ℝ))*(x-0)^4*((3/16)-x)^5+((175306571776:ℝ)/(3^8:ℝ))*(x-0)^5*((3/16)-x)^4+((126497079296:ℝ)/(3^8:ℝ))*(x-0)^6*((3/16)-x)^3+((57937319680:ℝ)/(3^8:ℝ))*(x-0)^7*((3/16)-x)^2+((15417115232:ℝ)/(3^8:ℝ))*(x-0)^8*((3/16)-x)+((1826886406:ℝ)/(3^8:ℝ))*(x-0)^9 by unfold d183;ring]
  positivity
 linarith
lemma e281{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(3/16:ℝ)):0 < d139 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d139]
 have hy:0<(3/16)-x:=by linarith
 rw[show d139 x=((2^46:ℝ)/(3^11:ℝ))*(x-0)*((3/16)-x)^11+((2^44*41:ℝ)/(3^11:ℝ))*(x-0)^2*((3/16)-x)^10+((2^37*5*4909:ℝ)/(3^11:ℝ))*(x-0)^3*((3/16)-x)^9+((2^32*5*89*1657:ℝ)/(3^10:ℝ))*(x-0)^4*((3/16)-x)^8+((5966254498119680:ℝ)/(3^10:ℝ))*(x-0)^5*((3/16)-x)^7+((7892457773596672:ℝ)/(3^10:ℝ))*(x-0)^6*((3/16)-x)^6+((7479339158339584:ℝ)/(3^10:ℝ))*(x-0)^7*((3/16)-x)^5+((5077068445908992:ℝ)/(3^10:ℝ))*(x-0)^8*((3/16)-x)^4+((2419418549309440:ℝ)/(3^10:ℝ))*(x-0)^9*((3/16)-x)^3+((2313129974377984:ℝ)/(3^11:ℝ))*(x-0)^10*((3/16)-x)^2+((443915955304400:ℝ)/(3^11:ℝ))*(x-0)^11*((3/16)-x)+((38896490523028:ℝ)/(3^11:ℝ))*(x-0)^12 by unfold d139;ring]
 positivity
lemma e282{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(3/16:ℝ)):0 < d19 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d19]
 have hy:0<(3/16)-x:=by linarith
 rw[show d19 x=((2^28:ℝ)/(729:ℝ))*(x-0)^2*((3/16)-x)^7+((2^24*11:ℝ)/(81:ℝ))*(x-0)^3*((3/16)-x)^6+((1468006400:ℝ)/(243:ℝ))*(x-0)^4*((3/16)-x)^5+((6477578240:ℝ)/(729:ℝ))*(x-0)^5*((3/16)-x)^4+((1900208128:ℝ)/(243:ℝ))*(x-0)^6*((3/16)-x)^3+((999229184:ℝ)/(243:ℝ))*(x-0)^7*((3/16)-x)^2+((870834688:ℝ)/(729:ℝ))*(x-0)^8*((3/16)-x)+((35861332:ℝ)/(243:ℝ))*(x-0)^9 by unfold d19;ring]
 positivity
lemma e283{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(3/16:ℝ)):0 < d219 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d219]
 have hy:0<(3/16)-x:=by linarith
 rw[show d219 x=((2^52:ℝ)/(3^13:ℝ))*((3/16)-x)^13+((2^48*199:ℝ)/(3^13:ℝ))*(x-0)*((3/16)-x)^12+((2^46*11*139:ℝ)/(3^12:ℝ))*(x-0)^2*((3/16)-x)^11+((2^41*518741:ℝ)/(3^13:ℝ))*(x-0)^3*((3/16)-x)^10+((2^40*5^2*13*7717:ℝ)/(3^13:ℝ))*(x-0)^4*((3/16)-x)^9+((2^37*1597*2437:ℝ)/(3^11:ℝ))*(x-0)^5*((3/16)-x)^8+((2^29*281*13792913:ℝ)/(3^12:ℝ))*(x-0)^6*((3/16)-x)^7+((2^24*977*123770473:ℝ)/(3^12:ℝ))*(x-0)^7*((3/16)-x)^6+((495656033850490880:ℝ)/(3^11:ℝ))*(x-0)^8*((3/16)-x)^5+((2427119084036620288:ℝ)/(3^13:ℝ))*(x-0)^9*((3/16)-x)^4+((952709603127291904:ℝ)/(3^13:ℝ))*(x-0)^10*((3/16)-x)^3+((85154089845004544:ℝ)/(3^12:ℝ))*(x-0)^11*((3/16)-x)^2+((41940561483171568:ℝ)/(3^13:ℝ))*(x-0)^12*((3/16)-x)+((3184282607747011:ℝ)/(3^13:ℝ))*(x-0)^13 by unfold d219;ring]
 positivity
lemma e284{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(3/16:ℝ)):0 < d8 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d8]
 have hy:0<(3/16)-x:=by linarith
 rw[show d8 x=((2^42:ℝ)/(3^10:ℝ))*(x-0)*((3/16)-x)^10+((2^40*37:ℝ)/(3^10:ℝ))*(x-0)^2*((3/16)-x)^9+((2^35*61:ℝ)/(729:ℝ))*(x-0)^3*((3/16)-x)^8+((2^30*130681:ℝ)/(3^9:ℝ))*(x-0)^4*((3/16)-x)^7+((2^24*37*368773:ℝ)/(3^9:ℝ))*(x-0)^5*((3/16)-x)^6+((9507499409408:ℝ)/(729:ℝ))*(x-0)^6*((3/16)-x)^5+((200297548546048:ℝ)/(3^9:ℝ))*(x-0)^7*((3/16)-x)^4+((107311009398784:ℝ)/(3^9:ℝ))*(x-0)^8*((3/16)-x)^3+((1397993744128:ℝ)/(729:ℝ))*(x-0)^9*((3/16)-x)^2+((23584824572896:ℝ)/(3^10:ℝ))*(x-0)^10*((3/16)-x)+((2205293083549:ℝ)/(3^10:ℝ))*(x-0)^11 by unfold d8;ring]
 positivity
lemma e285{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(1/5:ℝ)):0 < d135 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d135]
 have hy:0<(1/5)-x:=by linarith
 rw[show d135 x=7812500*(x-0)*((1/5)-x)^9+66406250*(x-0)^2*((1/5)-x)^8+5^8*643*(x-0)^3*((1/5)-x)^7+555140625*(x-0)^4*((1/5)-x)^6+790593750*(x-0)^5*((1/5)-x)^5+752816250*(x-0)^6*((1/5)-x)^4+479623500*(x-0)^7*((1/5)-x)^3+197285700*(x-0)^8*((1/5)-x)^2+47575230*(x-0)^9*((1/5)-x)+5128040*(x-0)^10 by unfold d135;ring]
 positivity
lemma e286{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(1/5:ℝ)):0 < d11 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d11]
 have hy:0<(1/5)-x:=by linarith
 rw[show d11 x=9375*(x-0)*((1/5)-x)^5+41250*(x-0)^2*((1/5)-x)^4+74000*(x-0)^3*((1/5)-x)^3+67100*(x-0)^4*((1/5)-x)^2+30750*(x-0)^5*((1/5)-x)+5655*(x-0)^6 by unfold d11;ring]
 positivity
lemma e287{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(3/16:ℝ)):0 < d36 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d36]
 have hy:0<(3/16)-x:=by linarith
 rw[show d36 x=((2^28:ℝ)/(729:ℝ))*(x-0)*((3/16)-x)^7+((2^24*103:ℝ)/(729:ℝ))*(x-0)^2*((3/16)-x)^6+((1600126976:ℝ)/(243:ℝ))*(x-0)^3*((3/16)-x)^5+((7449214976:ℝ)/(729:ℝ))*(x-0)^4*((3/16)-x)^4+((6968385536:ℝ)/(729:ℝ))*(x-0)^5*((3/16)-x)^3+((1308984320:ℝ)/(243:ℝ))*(x-0)^6*((3/16)-x)^2+((1233901216:ℝ)/(729:ℝ))*(x-0)^7*((3/16)-x)+((166647214:ℝ)/(729:ℝ))*(x-0)^8 by unfold d36;ring]
 positivity
theorem no_k5_lower (Q : Polynomial ℝ) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hQ0 : Q.coeff 0 = 1) (t : ℝ) (htp : 0 < t) (hth : t ≤ (1 / 5 : ℝ))
    (hR : ∀ i, ((X ^ 7 + C t * X ^ 5 + C 1) * Q).coeff i = 0 ∨
      ((X ^ 7 + C t * X ^ 5 + C 1) * Q).coeff i = 1) : False := by
  have ht0 : 0 < t := by linarith
  have ht1 : t < 1 := by linarith
  let q : ℕ → ℝ := fun n => Q.coeff n
  have hqnn : ∀ n, 0 ≤ q n := hQnn
  have hq0 : q 0 = 1 := hQ0
  have hrec : ∀ n, q n + (t * prev q 5 n + prev q 7 n) = 0 ∨
      q n + (t * prev q 5 n + prev q 7 n) = 1 := by
    intro n; have h := hR n; rw [coeff_5 Q t n] at h
    simpa [q, add_assoc, add_left_comm, add_comm] using h
  have hprevnn : ∀ d n : ℕ, 0 ≤ prev q d n := by
    intro d n; unfold prev; split_ifs
    · exact hqnn _
    · norm_num
  have hqle : ∀ n, q n ≤ 1 := by
    intro n; have h := hrec n
    have hp5 : 0 ≤ t * prev q 5 n := mul_nonneg (le_of_lt ht0) (hprevnn 5 n)
    have hp7 : 0 ≤ prev q 7 n := hprevnn 7 n
    rcases h with h | h <;> linarith
  have ha : 0 < t := htp
  have hb : t ≤ (1 / 5 : ℝ) := hth
  have hS : t * prev q 5 1 + prev q 7 1 = 0 := by rw [show prev q 5 1 = (0:ℝ) from rfl, show prev q 7 1 = (0:ℝ) from rfl]; exact i0 t
  rcases free_split (hrec 1) hS with hq10 | hq11
  ·
   have hS : t * prev q 5 2 + prev q 7 2 = 0 := by rw [show prev q 5 2 = (0:ℝ) from rfl, show prev q 7 2 = (0:ℝ) from rfl]; exact i0 t
   rcases free_split (hrec 2) hS with hq20 | hq21
   ·
    have hS : t * prev q 5 3 + prev q 7 3 = 0 := by rw [show prev q 5 3 = (0:ℝ) from rfl, show prev q 7 3 = (0:ℝ) from rfl]; exact i0 t
    rcases free_split (hrec 3) hS with hq30 | hq31
    ·
     have hS : t * prev q 5 4 + prev q 7 4 = 0 := by rw [show prev q 5 4 = (0:ℝ) from rfl, show prev q 7 4 = (0:ℝ) from rfl]; exact i0 t
     rcases free_split (hrec 4) hS with hq40 | hq41
     ·
      have hS : t * prev q 5 5 + prev q 7 5 = d211 t := by rw [show prev q 5 5 = q 0 from rfl, hq0, show prev q 7 5 = (0:ℝ) from rfl]; exact i1 t
      have he : 0 < d211 t := e217 (by linarith only [ha, hb]) (by linarith only [ha, hb])
      have hq5p : q 5 = 1 - d211 t := step_pos (hqnn 5) (hrec 5) hS he
      have hS : t * prev q 5 6 + prev q 7 6 = 0 := by rw [show prev q 5 6 = q 1 from rfl, hq10, show prev q 7 6 = (0:ℝ) from rfl]; exact i0 t
      rcases free_split (hrec 6) hS with hq60 | hq61
      ·
       have hS : t * prev q 5 7 + prev q 7 7 = d129 t := by rw [show prev q 5 7 = q 2 from rfl, hq20, show prev q 7 7 = q 0 from rfl, hq0]; exact i2 t
       have he : 0 < d129 t := e218 (by linarith only [ha, hb]) (by linarith only [ha, hb])
       have hq7p : q 7 = 1 - d129 t := step_pos (hqnn 7) (hrec 7) hS he
       have hS : t * prev q 5 8 + prev q 7 8 = 0 := by rw [show prev q 5 8 = q 3 from rfl, hq30, show prev q 7 8 = q 1 from rfl, hq10]; exact i0 t
       rcases free_split (hrec 8) hS with hq80 | hq81
       ·
        have hS : t * prev q 5 9 + prev q 7 9 = 0 := by rw [show prev q 5 9 = q 4 from rfl, hq40, show prev q 7 9 = q 2 from rfl, hq20]; exact i0 t
        rcases free_split (hrec 9) hS with hq90 | hq91
        ·
         have hS : t * prev q 5 10 + prev q 7 10 = d94 t := by rw [show prev q 5 10 = q 5 from rfl, hq5p, show prev q 7 10 = q 3 from rfl, hq30]; exact i3 t
         have he : 0 < d94 t := e228 (by linarith only [ha, hb]) (by linarith only [ha, hb])
         have hq10p : q 10 = 1 - d94 t := step_pos (hqnn 10) (hrec 10) hS he
         have hS : t * prev q 5 11 + prev q 7 11 = 0 := by rw [show prev q 5 11 = q 6 from rfl, hq60, show prev q 7 11 = q 4 from rfl, hq40]; exact i0 t
         rcases free_split (hrec 11) hS with hq110 | hq111
         ·
          have hS : t * prev q 5 12 + prev q 7 12 = d131 t := by rw [show prev q 5 12 = q 7 from rfl, hq7p, show prev q 7 12 = q 5 from rfl, hq5p]; exact i4 t
          have he : 0 < d131 t := e147 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq12p : q 12 = 1 - d131 t := step_pos (hqnn 12) (hrec 12) hS he
          have hS : t * prev q 5 13 + prev q 7 13 = 0 := by rw [show prev q 5 13 = q 8 from rfl, hq80, show prev q 7 13 = q 6 from rfl, hq60]; exact i0 t
          rcases free_split (hrec 13) hS with hq130 | hq131
          ·
           have hS : t * prev q 5 14 + prev q 7 14 = 0 := by rw [show prev q 5 14 = q 9 from rfl, hq90, show prev q 7 14 = q 7 from rfl, hq7p]; exact i5 t
           rcases free_split (hrec 14) hS with hq140 | hq141
           ·
            have hS : t * prev q 5 15 + prev q 7 15 = d229 t := by rw [show prev q 5 15 = q 10 from rfl, hq10p, show prev q 7 15 = q 8 from rfl, hq80]; exact i6 t
            have he : 0 < d229 t := e61 (by linarith only [ha, hb]) (by linarith only [ha, hb])
            have hq15p : q 15 = 1 - d229 t := step_pos (hqnn 15) (hrec 15) hS he
            have hS : t * prev q 5 16 + prev q 7 16 = 0 := by rw [show prev q 5 16 = q 11 from rfl, hq110, show prev q 7 16 = q 9 from rfl, hq90]; exact i0 t
            rcases free_split (hrec 16) hS with hq160 | hq161
            ·
             have hS : t * prev q 5 17 + prev q 7 17 = d159 t := by rw [show prev q 5 17 = q 12 from rfl, hq12p, show prev q 7 17 = q 10 from rfl, hq10p]; exact i7 t
             have he : 0 < d159 t := e17 (by linarith only [ha, hb]) (by linarith only [ha, hb])
             have hq17p : q 17 = 1 - d159 t := step_pos (hqnn 17) (hrec 17) hS he
             have hS : t * prev q 5 18 + prev q 7 18 = 0 := by rw [show prev q 5 18 = q 13 from rfl, hq130, show prev q 7 18 = q 11 from rfl, hq110]; exact i0 t
             rcases free_split (hrec 18) hS with hq180 | hq181
             ·
              have hS : t * prev q 5 19 + prev q 7 19 = d211 t := by rw [show prev q 5 19 = q 14 from rfl, hq140, show prev q 7 19 = q 12 from rfl, hq12p]; exact i8 t
              have he : 0 < d211 t := e217 (by linarith only [ha, hb]) (by linarith only [ha, hb])
              have hq19p : q 19 = 1 - d211 t := step_pos (hqnn 19) (hrec 19) hS he
              have hS : t * prev q 5 20 + prev q 7 20 = d102 t := by rw [show prev q 5 20 = q 15 from rfl, hq15p, show prev q 7 20 = q 13 from rfl, hq130]; exact i9 t
              have he : 0 < d102 t := e249 (by linarith only [ha, hb]) (by linarith only [ha, hb])
              have hq20p : q 20 = 1 - d102 t := step_pos (hqnn 20) (hrec 20) hS he
              have hS : t * prev q 5 21 + prev q 7 21 = 0 := by rw [show prev q 5 21 = q 16 from rfl, hq160, show prev q 7 21 = q 14 from rfl, hq140]; exact i0 t
              rcases free_split (hrec 21) hS with hq210 | hq211
              ·
               have hS : t * prev q 5 22 + prev q 7 22 = d32 t := by rw [show prev q 5 22 = q 17 from rfl, hq17p, show prev q 7 22 = q 15 from rfl, hq15p]; exact i10 t
               have he : 0 < d32 t := e261 (by linarith only [ha, hb]) (by linarith only [ha, hb])
               have hq22p : q 22 = 1 - d32 t := step_pos (hqnn 22) (hrec 22) hS he
               have hS : t * prev q 5 23 + prev q 7 23 = 0 := by rw [show prev q 5 23 = q 18 from rfl, hq180, show prev q 7 23 = q 16 from rfl, hq160]; exact i0 t
               rcases free_split (hrec 23) hS with hq230 | hq231
               ·
                have hS : t * prev q 5 24 + prev q 7 24 = d28 t := by rw [show prev q 5 24 = q 19 from rfl, hq19p, show prev q 7 24 = q 17 from rfl, hq17p]; exact i11 t
                have he : 0 < d28 t := e252 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq24p : q 24 = 1 - d28 t := step_pos (hqnn 24) (hrec 24) hS he
                have hS : t * prev q 5 25 + prev q 7 25 = d238 t := by rw [show prev q 5 25 = q 20 from rfl, hq20p, show prev q 7 25 = q 18 from rfl, hq180]; exact i12 t
                have he : 0 < d238 t := e248 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq25p : q 25 = 1 - d238 t := step_pos (hqnn 25) (hrec 25) hS he
                have hS : t * prev q 5 26 + prev q 7 26 = d131 t := by rw [show prev q 5 26 = q 21 from rfl, hq210, show prev q 7 26 = q 19 from rfl, hq19p]; exact i13 t
                have he : 0 < d131 t := e147 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq26p : q 26 = 1 - d131 t := step_pos (hqnn 26) (hrec 26) hS he
                have hS : t * prev q 5 27 + prev q 7 27 = d178 t := by rw [show prev q 5 27 = q 22 from rfl, hq22p, show prev q 7 27 = q 20 from rfl, hq20p]; exact i14 t
                have he : 0 < d178 t := e59 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq27p : q 27 = 1 - d178 t := step_pos (hqnn 27) (hrec 27) hS he
                have hS : t * prev q 5 28 + prev q 7 28 = 0 := by rw [show prev q 5 28 = q 23 from rfl, hq230, show prev q 7 28 = q 21 from rfl, hq210]; exact i0 t
                rcases free_split (hrec 28) hS with hq280 | hq281
                ·
                 have hS : t * prev q 5 29 + prev q 7 29 = d189 t := by rw [show prev q 5 29 = q 24 from rfl, hq24p, show prev q 7 29 = q 22 from rfl, hq22p]; exact i15 t
                 have he : 0 < d189 t := e162 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq29p : q 29 = 1 - d189 t := step_pos (hqnn 29) (hrec 29) hS he
                 have hS : t * prev q 5 30 + prev q 7 30 = d112 t := by rw [show prev q 5 30 = q 25 from rfl, hq25p, show prev q 7 30 = q 23 from rfl, hq230]; exact i16 t
                 have he : 0 < d112 t := e180 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq30p : q 30 = 1 - d112 t := step_pos (hqnn 30) (hrec 30) hS he
                 have hS : t * prev q 5 31 + prev q 7 31 = d173 t := by rw [show prev q 5 31 = q 26 from rfl, hq26p, show prev q 7 31 = q 24 from rfl, hq24p]; exact i17 t
                 have he : 0 < d173 t := e85 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq31p : q 31 = 1 - d173 t := step_pos (hqnn 31) (hrec 31) hS he
                 have hS : t * prev q 5 32 + prev q 7 32 = d55 t := by rw [show prev q 5 32 = q 27 from rfl, hq27p, show prev q 7 32 = q 25 from rfl, hq25p]; exact i18 t
                 have he : 0 < d55 t := e149 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq32p : q 32 = 1 - d55 t := step_pos (hqnn 32) (hrec 32) hS he
                 have hS : t * prev q 5 33 + prev q 7 33 = d211 t := by rw [show prev q 5 33 = q 28 from rfl, hq280, show prev q 7 33 = q 26 from rfl, hq26p]; exact i8 t
                 have he : 0 < d211 t := e217 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq33p : q 33 = 1 - d211 t := step_pos (hqnn 33) (hrec 33) hS he
                 have hS : t * prev q 5 34 + prev q 7 34 = d2 t := by rw [show prev q 5 34 = q 29 from rfl, hq29p, show prev q 7 34 = q 27 from rfl, hq27p]; exact i19 t
                 have he : 0 < d2 t := e174 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq34p : q 34 = 1 - d2 t := step_pos (hqnn 34) (hrec 34) hS he
                 have hS : t * prev q 5 35 + prev q 7 35 = d250 t := by rw [show prev q 5 35 = q 30 from rfl, hq30p, show prev q 7 35 = q 28 from rfl, hq280]; exact i20 t
                 have he : 0 < d250 t := e136 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq35p : q 35 = 1 - d250 t := step_pos (hqnn 35) (hrec 35) hS he
                 have hS : t * prev q 5 36 + prev q 7 36 = d0 t := by rw [show prev q 5 36 = q 31 from rfl, hq31p, show prev q 7 36 = q 29 from rfl, hq29p]; exact i21 t
                 have he : 0 < d0 t := e209 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq36p : q 36 = 1 - d0 t := step_pos (hqnn 36) (hrec 36) hS he
                 have hS : t * prev q 5 37 + prev q 7 37 = d195 t := by rw [show prev q 5 37 = q 32 from rfl, hq32p, show prev q 7 37 = q 30 from rfl, hq30p]; exact i22 t
                 have he : 0 < d195 t := e107 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq37p : q 37 = 1 - d195 t := step_pos (hqnn 37) (hrec 37) hS he
                 have hS : t * prev q 5 38 + prev q 7 38 = d50 t := by rw [show prev q 5 38 = q 33 from rfl, hq33p, show prev q 7 38 = q 31 from rfl, hq31p]; exact i23 t
                 have he : 0 < d50 t := e124 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq38p : q 38 = 1 - d50 t := step_pos (hqnn 38) (hrec 38) hS he
                 have hS : t * prev q 5 39 + prev q 7 39 = d148 t := by rw [show prev q 5 39 = q 34 from rfl, hq34p, show prev q 7 39 = q 32 from rfl, hq32p]; exact i24 t
                 have he : 0 < d148 t := e195 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq39p : q 39 = 1 - d148 t := step_pos (hqnn 39) (hrec 39) hS he
                 have hS : t * prev q 5 40 + prev q 7 40 = d123 t := by rw [show prev q 5 40 = q 35 from rfl, hq35p, show prev q 7 40 = q 33 from rfl, hq33p]; exact i25 t
                 have he : 0 < d123 t := e43 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq40p : q 40 = 1 - d123 t := step_pos (hqnn 40) (hrec 40) hS he
                 have hS : t * prev q 5 41 + prev q 7 41 = d161 t := by rw [show prev q 5 41 = q 36 from rfl, hq36p, show prev q 7 41 = q 34 from rfl, hq34p]; exact i26 t
                 have he : 0 < d161 t := e21 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq41p : q 41 = 1 - d161 t := step_pos (hqnn 41) (hrec 41) hS he
                 have hS : t * prev q 5 42 + prev q 7 42 = d66 t := by rw [show prev q 5 42 = q 37 from rfl, hq37p, show prev q 7 42 = q 35 from rfl, hq35p]; exact i27 t
                 have he : 0 < d66 t := e93 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq42p : q 42 = 1 - d66 t := step_pos (hqnn 42) (hrec 42) hS he
                 have hS : t * prev q 5 43 + prev q 7 43 = d147 t := by rw [show prev q 5 43 = q 38 from rfl, hq38p, show prev q 7 43 = q 36 from rfl, hq36p]; exact i28 t
                 have he : 0 < d147 t := e79 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq43p : q 43 = 1 - d147 t := step_pos (hqnn 43) (hrec 43) hS he
                 have hS : t * prev q 5 44 + prev q 7 44 = d23 t := by rw [show prev q 5 44 = q 39 from rfl, hq39p, show prev q 7 44 = q 37 from rfl, hq37p]; exact i29 t
                 have he : 0 < d23 t := e36 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq44p : q 44 = 1 - d23 t := step_pos (hqnn 44) (hrec 44) hS he
                 have hS : t * prev q 5 45 + prev q 7 45 = d257 t := by rw [show prev q 5 45 = q 40 from rfl, hq40p, show prev q 7 45 = q 38 from rfl, hq38p]; exact i30 t
                 have he : 0 < d257 t := e1 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq45p : q 45 = 1 - d257 t := step_pos (hqnn 45) (hrec 45) hS he
                 have hS : t * prev q 5 46 + prev q 7 46 = d39 t := by rw [show prev q 5 46 = q 41 from rfl, hq41p, show prev q 7 46 = q 39 from rfl, hq39p]; exact i31 t
                 have he : 0 < d39 t := e192 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq46p : q 46 = 1 - d39 t := step_pos (hqnn 46) (hrec 46) hS he
                 have hS : t * prev q 5 47 + prev q 7 47 = d204 t := by rw [show prev q 5 47 = q 42 from rfl, hq42p, show prev q 7 47 = q 40 from rfl, hq40p]; exact i32 t
                 have he : 0 < d204 t := e216 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq47p : q 47 = 1 - d204 t := step_pos (hqnn 47) (hrec 47) hS he
                 have hS : t * prev q 5 48 + prev q 7 48 = d38 t := by rw [show prev q 5 48 = q 43 from rfl, hq43p, show prev q 7 48 = q 41 from rfl, hq41p]; exact i33 t
                 have he : 0 < d38 t := e140 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq48p : q 48 = 1 - d38 t := step_pos (hqnn 48) (hrec 48) hS he
                 have hS : t * prev q 5 49 + prev q 7 49 = d167 t := by rw [show prev q 5 49 = q 44 from rfl, hq44p, show prev q 7 49 = q 42 from rfl, hq42p]; exact i34 t
                 have he : 0 < d167 t := e11 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq49p : q 49 = 1 - d167 t := step_pos (hqnn 49) (hrec 49) hS he
                 have hS : t * prev q 5 54 + prev q 7 54 = d41 t := by rw [show prev q 5 54 = q 49 from rfl, hq49p, show prev q 7 54 = q 47 from rfl, hq47p]; exact i35 t
                 have he : 1 < d41 t := e266 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 exact step_kill (hqnn 54) (hrec 54) hS he
                ·
                 have hS : t * prev q 5 29 + prev q 7 29 = d189 t := by rw [show prev q 5 29 = q 24 from rfl, hq24p, show prev q 7 29 = q 22 from rfl, hq22p]; exact i15 t
                 have he : 0 < d189 t := e162 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq29p : q 29 = 1 - d189 t := step_pos (hqnn 29) (hrec 29) hS he
                 have hS : t * prev q 5 30 + prev q 7 30 = d112 t := by rw [show prev q 5 30 = q 25 from rfl, hq25p, show prev q 7 30 = q 23 from rfl, hq230]; exact i16 t
                 have he : 0 < d112 t := e180 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq30p : q 30 = 1 - d112 t := step_pos (hqnn 30) (hrec 30) hS he
                 have hS : t * prev q 5 35 + prev q 7 35 = d251 t := by rw [show prev q 5 35 = q 30 from rfl, hq30p, show prev q 7 35 = q 28 from rfl, hq281]; exact i36 t
                 have he : 1 < d251 t := e229 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 exact step_kill (hqnn 35) (hrec 35) hS he
               ·
                have hS : t * prev q 5 24 + prev q 7 24 = d28 t := by rw [show prev q 5 24 = q 19 from rfl, hq19p, show prev q 7 24 = q 17 from rfl, hq17p]; exact i11 t
                have he : 0 < d28 t := e252 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq24p : q 24 = 1 - d28 t := step_pos (hqnn 24) (hrec 24) hS he
                have hS : t * prev q 5 25 + prev q 7 25 = d238 t := by rw [show prev q 5 25 = q 20 from rfl, hq20p, show prev q 7 25 = q 18 from rfl, hq180]; exact i12 t
                have he : 0 < d238 t := e248 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq25p : q 25 = 1 - d238 t := step_pos (hqnn 25) (hrec 25) hS he
                have hS : t * prev q 5 30 + prev q 7 30 = d113 t := by rw [show prev q 5 30 = q 25 from rfl, hq25p, show prev q 7 30 = q 23 from rfl, hq231]; exact i37 t
                have he : 1 < d113 t := e24 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                exact step_kill (hqnn 30) (hrec 30) hS he
              ·
               have hS : t * prev q 5 22 + prev q 7 22 = d32 t := by rw [show prev q 5 22 = q 17 from rfl, hq17p, show prev q 7 22 = q 15 from rfl, hq15p]; exact i10 t
               have he : 0 < d32 t := e261 (by linarith only [ha, hb]) (by linarith only [ha, hb])
               have hq22p : q 22 = 1 - d32 t := step_pos (hqnn 22) (hrec 22) hS he
               have hS : t * prev q 5 23 + prev q 7 23 = 0 := by rw [show prev q 5 23 = q 18 from rfl, hq180, show prev q 7 23 = q 16 from rfl, hq160]; exact i0 t
               rcases free_split (hrec 23) hS with hq230 | hq231
               ·
                have hS : t * prev q 5 24 + prev q 7 24 = d28 t := by rw [show prev q 5 24 = q 19 from rfl, hq19p, show prev q 7 24 = q 17 from rfl, hq17p]; exact i11 t
                have he : 0 < d28 t := e252 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq24p : q 24 = 1 - d28 t := step_pos (hqnn 24) (hrec 24) hS he
                have hS : t * prev q 5 25 + prev q 7 25 = d238 t := by rw [show prev q 5 25 = q 20 from rfl, hq20p, show prev q 7 25 = q 18 from rfl, hq180]; exact i12 t
                have he : 0 < d238 t := e248 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq25p : q 25 = 1 - d238 t := step_pos (hqnn 25) (hrec 25) hS he
                have hS : t * prev q 5 26 + prev q 7 26 = d129 t := by rw [show prev q 5 26 = q 21 from rfl, hq211, show prev q 7 26 = q 19 from rfl, hq19p]; exact i38 t
                have he : 0 < d129 t := e218 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq26p : q 26 = 1 - d129 t := step_pos (hqnn 26) (hrec 26) hS he
                have hS : t * prev q 5 27 + prev q 7 27 = d178 t := by rw [show prev q 5 27 = q 22 from rfl, hq22p, show prev q 7 27 = q 20 from rfl, hq20p]; exact i14 t
                have he : 0 < d178 t := e59 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq27p : q 27 = 1 - d178 t := step_pos (hqnn 27) (hrec 27) hS he
                have hS : t * prev q 5 28 + prev q 7 28 = d129 t := by rw [show prev q 5 28 = q 23 from rfl, hq230, show prev q 7 28 = q 21 from rfl, hq211]; exact i2 t
                have he : 0 < d129 t := e218 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq28p : q 28 = 1 - d129 t := step_pos (hqnn 28) (hrec 28) hS he
                have hS : t * prev q 5 29 + prev q 7 29 = d189 t := by rw [show prev q 5 29 = q 24 from rfl, hq24p, show prev q 7 29 = q 22 from rfl, hq22p]; exact i15 t
                have he : 0 < d189 t := e162 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq29p : q 29 = 1 - d189 t := step_pos (hqnn 29) (hrec 29) hS he
                have hS : t * prev q 5 30 + prev q 7 30 = d112 t := by rw [show prev q 5 30 = q 25 from rfl, hq25p, show prev q 7 30 = q 23 from rfl, hq230]; exact i16 t
                have he : 0 < d112 t := e180 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq30p : q 30 = 1 - d112 t := step_pos (hqnn 30) (hrec 30) hS he
                have hS : t * prev q 5 31 + prev q 7 31 = d170 t := by rw [show prev q 5 31 = q 26 from rfl, hq26p, show prev q 7 31 = q 24 from rfl, hq24p]; exact i39 t
                have he : 0 < d170 t := e227 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq31p : q 31 = 1 - d170 t := step_pos (hqnn 31) (hrec 31) hS he
                have hS : t * prev q 5 32 + prev q 7 32 = d55 t := by rw [show prev q 5 32 = q 27 from rfl, hq27p, show prev q 7 32 = q 25 from rfl, hq25p]; exact i18 t
                have he : 0 < d55 t := e149 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq32p : q 32 = 1 - d55 t := step_pos (hqnn 32) (hrec 32) hS he
                have hS : t * prev q 5 33 + prev q 7 33 = 0 := by rw [show prev q 5 33 = q 28 from rfl, hq28p, show prev q 7 33 = q 26 from rfl, hq26p]; exact i40 t
                rcases free_split (hrec 33) hS with hq330 | hq331
                ·
                 have hS : t * prev q 5 34 + prev q 7 34 = d2 t := by rw [show prev q 5 34 = q 29 from rfl, hq29p, show prev q 7 34 = q 27 from rfl, hq27p]; exact i19 t
                 have he : 0 < d2 t := e174 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq34p : q 34 = 1 - d2 t := step_pos (hqnn 34) (hrec 34) hS he
                 have hS : t * prev q 5 35 + prev q 7 35 = d250 t := by rw [show prev q 5 35 = q 30 from rfl, hq30p, show prev q 7 35 = q 28 from rfl, hq28p]; exact i41 t
                 have he : 0 < d250 t := e136 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq35p : q 35 = 1 - d250 t := step_pos (hqnn 35) (hrec 35) hS he
                 have hS : t * prev q 5 36 + prev q 7 36 = d73 t := by rw [show prev q 5 36 = q 31 from rfl, hq31p, show prev q 7 36 = q 29 from rfl, hq29p]; exact i42 t
                 have he : 0 < d73 t := e236 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq36p : q 36 = 1 - d73 t := step_pos (hqnn 36) (hrec 36) hS he
                 have hS : t * prev q 5 37 + prev q 7 37 = d195 t := by rw [show prev q 5 37 = q 32 from rfl, hq32p, show prev q 7 37 = q 30 from rfl, hq30p]; exact i22 t
                 have he : 0 < d195 t := e107 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq37p : q 37 = 1 - d195 t := step_pos (hqnn 37) (hrec 37) hS he
                 have hS : t * prev q 5 38 + prev q 7 38 = d28 t := by rw [show prev q 5 38 = q 33 from rfl, hq330, show prev q 7 38 = q 31 from rfl, hq31p]; exact i43 t
                 have he : 0 < d28 t := e252 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq38p : q 38 = 1 - d28 t := step_pos (hqnn 38) (hrec 38) hS he
                 have hS : t * prev q 5 39 + prev q 7 39 = d148 t := by rw [show prev q 5 39 = q 34 from rfl, hq34p, show prev q 7 39 = q 32 from rfl, hq32p]; exact i24 t
                 have he : 0 < d148 t := e195 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq39p : q 39 = 1 - d148 t := step_pos (hqnn 39) (hrec 39) hS he
                 have hS : t * prev q 5 40 + prev q 7 40 = d124 t := by rw [show prev q 5 40 = q 35 from rfl, hq35p, show prev q 7 40 = q 33 from rfl, hq330]; exact i44 t
                 have he : 0 < d124 t := e237 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq40p : q 40 = 1 - d124 t := step_pos (hqnn 40) (hrec 40) hS he
                 have hS : t * prev q 5 41 + prev q 7 41 = d154 t := by rw [show prev q 5 41 = q 36 from rfl, hq36p, show prev q 7 41 = q 34 from rfl, hq34p]; exact i45 t
                 have he : 0 < d154 t := e196 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq41p : q 41 = 1 - d154 t := step_pos (hqnn 41) (hrec 41) hS he
                 have hS : t * prev q 5 42 + prev q 7 42 = d66 t := by rw [show prev q 5 42 = q 37 from rfl, hq37p, show prev q 7 42 = q 35 from rfl, hq35p]; exact i27 t
                 have he : 0 < d66 t := e93 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq42p : q 42 = 1 - d66 t := step_pos (hqnn 42) (hrec 42) hS he
                 have hS : t * prev q 5 43 + prev q 7 43 = d142 t := by rw [show prev q 5 43 = q 38 from rfl, hq38p, show prev q 7 43 = q 36 from rfl, hq36p]; exact i46 t
                 have he : 0 < d142 t := e191 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq43p : q 43 = 1 - d142 t := step_pos (hqnn 43) (hrec 43) hS he
                 have hS : t * prev q 5 44 + prev q 7 44 = d23 t := by rw [show prev q 5 44 = q 39 from rfl, hq39p, show prev q 7 44 = q 37 from rfl, hq37p]; exact i29 t
                 have he : 0 < d23 t := e36 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq44p : q 44 = 1 - d23 t := step_pos (hqnn 44) (hrec 44) hS he
                 have hS : t * prev q 5 45 + prev q 7 45 = d256 t := by rw [show prev q 5 45 = q 40 from rfl, hq40p, show prev q 7 45 = q 38 from rfl, hq38p]; exact i47 t
                 have he : 0 < d256 t := e187 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq45p : q 45 = 1 - d256 t := step_pos (hqnn 45) (hrec 45) hS he
                 have hS : t * prev q 5 46 + prev q 7 46 = d37 t := by rw [show prev q 5 46 = q 41 from rfl, hq41p, show prev q 7 46 = q 39 from rfl, hq39p]; exact i48 t
                 have he : 0 < d37 t := e64 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq46p : q 46 = 1 - d37 t := step_pos (hqnn 46) (hrec 46) hS he
                 have hS : t * prev q 5 47 + prev q 7 47 = d206 t := by rw [show prev q 5 47 = q 42 from rfl, hq42p, show prev q 7 47 = q 40 from rfl, hq40p]; exact i49 t
                 have he : 0 < d206 t := e181 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq47p : q 47 = 1 - d206 t := step_pos (hqnn 47) (hrec 47) hS he
                 have hS : t * prev q 5 48 + prev q 7 48 = d35 t := by rw [show prev q 5 48 = q 43 from rfl, hq43p, show prev q 7 48 = q 41 from rfl, hq41p]; exact i50 t
                 have he : 0 < d35 t := e103 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq48p : q 48 = 1 - d35 t := step_pos (hqnn 48) (hrec 48) hS he
                 have hS : t * prev q 5 49 + prev q 7 49 = d167 t := by rw [show prev q 5 49 = q 44 from rfl, hq44p, show prev q 7 49 = q 42 from rfl, hq42p]; exact i34 t
                 have he : 0 < d167 t := e11 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq49p : q 49 = 1 - d167 t := step_pos (hqnn 49) (hrec 49) hS he
                 have hS : t * prev q 5 50 + prev q 7 50 = d81 t := by rw [show prev q 5 50 = q 45 from rfl, hq45p, show prev q 7 50 = q 43 from rfl, hq43p]; exact i51 t
                 have he : 0 < d81 t := e47 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq50p : q 50 = 1 - d81 t := step_pos (hqnn 50) (hrec 50) hS he
                 have hS : t * prev q 5 51 + prev q 7 51 = d185 t := by rw [show prev q 5 51 = q 46 from rfl, hq46p, show prev q 7 51 = q 44 from rfl, hq44p]; exact i52 t
                 have he : 0 < d185 t := e242 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq51p : q 51 = 1 - d185 t := step_pos (hqnn 51) (hrec 51) hS he
                 have hS : t * prev q 5 52 + prev q 7 52 = d77 t := by rw [show prev q 5 52 = q 47 from rfl, hq47p, show prev q 7 52 = q 45 from rfl, hq45p]; exact i53 t
                 have he : 0 < d77 t := e250 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq52p : q 52 = 1 - d77 t := step_pos (hqnn 52) (hrec 52) hS he
                 have hS : t * prev q 5 53 + prev q 7 53 = d198 t := by rw [show prev q 5 53 = q 48 from rfl, hq48p, show prev q 7 53 = q 46 from rfl, hq46p]; exact i54 t
                 have he : 0 < d198 t := e265 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq53p : q 53 = 1 - d198 t := step_pos (hqnn 53) (hrec 53) hS he
                 have hS : t * prev q 5 54 + prev q 7 54 = d40 t := by rw [show prev q 5 54 = q 49 from rfl, hq49p, show prev q 7 54 = q 47 from rfl, hq47p]; exact i55 t
                 have he : 0 < d40 t := e202 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq54p : q 54 = 1 - d40 t := step_pos (hqnn 54) (hrec 54) hS he
                 have hS : t * prev q 5 55 + prev q 7 55 = d215 t := by rw [show prev q 5 55 = q 50 from rfl, hq50p, show prev q 7 55 = q 48 from rfl, hq48p]; exact i56 t
                 have he : 0 < d215 t := e273 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq55p : q 55 = 1 - d215 t := step_pos (hqnn 55) (hrec 55) hS he
                 have hS : t * prev q 5 56 + prev q 7 56 = d72 t := by rw [show prev q 5 56 = q 51 from rfl, hq51p, show prev q 7 56 = q 49 from rfl, hq49p]; exact i57 t
                 have he : 0 < d72 t := e277 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq56p : q 56 = 1 - d72 t := step_pos (hqnn 56) (hrec 56) hS he
                 have hS : t * prev q 5 57 + prev q 7 57 = d135 t := by rw [show prev q 5 57 = q 52 from rfl, hq52p, show prev q 7 57 = q 50 from rfl, hq50p]; exact i58 t
                 have he : 0 < d135 t := e285 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq57p : q 57 = 1 - d135 t := step_pos (hqnn 57) (hrec 57) hS he
                 have hS : t * prev q 5 58 + prev q 7 58 = d11 t := by rw [show prev q 5 58 = q 53 from rfl, hq53p, show prev q 7 58 = q 51 from rfl, hq51p]; exact i59 t
                 have he : 0 < d11 t := e286 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq58p : q 58 = 1 - d11 t := step_pos (hqnn 58) (hrec 58) hS he
                 rcases le_total t (5/27) with a1|b2
                 ·
                   have hb : t ≤ (5/27) := a1
                   have hS : t * prev q 5 59 + prev q 7 59 = d181 t := by rw [show prev q 5 59 = q 54 from rfl, hq54p, show prev q 7 59 = q 52 from rfl, hq52p]; exact i60 t
                   have he : 0 < d181 t := e274 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                   have hq59p : q 59 = 1 - d181 t := step_pos (hqnn 59) (hrec 59) hS he
                   have hS : t * prev q 5 60 + prev q 7 60 = d86 t := by rw [show prev q 5 60 = q 55 from rfl, hq55p, show prev q 7 60 = q 53 from rfl, hq53p]; exact i61 t
                   have he : 0 < d86 t := e272 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                   have hq60p : q 60 = 1 - d86 t := step_pos (hqnn 60) (hrec 60) hS he
                   have hS : t * prev q 5 61 + prev q 7 61 = d138 t := by rw [show prev q 5 61 = q 56 from rfl, hq56p, show prev q 7 61 = q 54 from rfl, hq54p]; exact i62 t
                   have he : 0 < d138 t := e276 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                   have hq61p : q 61 = 1 - d138 t := step_pos (hqnn 61) (hrec 61) hS he
                   have hS : t * prev q 5 62 + prev q 7 62 = d8 t := by rw [show prev q 5 62 = q 57 from rfl, hq57p, show prev q 7 62 = q 55 from rfl, hq55p]; exact i63 t
                   have he : 0 < d8 t := e284 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                   have hq62p : q 62 = 1 - d8 t := step_pos (hqnn 62) (hrec 62) hS he
                   have hS : t * prev q 5 63 + prev q 7 63 = d162 t := by rw [show prev q 5 63 = q 58 from rfl, hq58p, show prev q 7 63 = q 56 from rfl, hq56p]; exact i64 t
                   have he : 0 < d162 t := e279 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                   have hq63p : q 63 = 1 - d162 t := step_pos (hqnn 63) (hrec 63) hS he
                   have hS : t * prev q 5 64 + prev q 7 64 = d59 t := by rw [show prev q 5 64 = q 59 from rfl, hq59p, show prev q 7 64 = q 57 from rfl, hq57p]; exact i65 t
                   have he : 0 < d59 t := e271 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                   have hq64p : q 64 = 1 - d59 t := step_pos (hqnn 64) (hrec 64) hS he
                   have hS : t * prev q 5 65 + prev q 7 65 = d219 t := by rw [show prev q 5 65 = q 60 from rfl, hq60p, show prev q 7 65 = q 58 from rfl, hq58p]; exact i66 t
                   have he : 0 < d219 t := e283 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                   have hq65p : q 65 = 1 - d219 t := step_pos (hqnn 65) (hrec 65) hS he
                   have hS : t * prev q 5 66 + prev q 7 66 = d19 t := by rw [show prev q 5 66 = q 61 from rfl, hq61p, show prev q 7 66 = q 59 from rfl, hq59p]; exact i67 t
                   have he : 0 < d19 t := e282 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                   have hq66p : q 66 = 1 - d19 t := step_pos (hqnn 66) (hrec 66) hS he
                   have hS : t * prev q 5 67 + prev q 7 67 = d139 t := by rw [show prev q 5 67 = q 62 from rfl, hq62p, show prev q 7 67 = q 60 from rfl, hq60p]; exact i68 t
                   have he : 0 < d139 t := e281 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                   have hq67p : q 67 = 1 - d139 t := step_pos (hqnn 67) (hrec 67) hS he
                   have hS : t * prev q 5 68 + prev q 7 68 = d36 t := by rw [show prev q 5 68 = q 63 from rfl, hq63p, show prev q 7 68 = q 61 from rfl, hq61p]; exact i69 t
                   have he : 0 < d36 t := e287 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                   have hq68p : q 68 = 1 - d36 t := step_pos (hqnn 68) (hrec 68) hS he
                   have hS : t * prev q 5 73 + prev q 7 73 = d183 t := by rw [show prev q 5 73 = q 68 from rfl, hq68p, show prev q 7 73 = q 66 from rfl, hq66p]; exact i70 t
                   have he : 1 < d183 t := e280 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                   exact step_kill (hqnn 73) (hrec 73) hS he
                 ·
                   have ha : (5/27) ≤ t := b2
                   rcases le_total t (3/16) with a3|b4
                   ·
                     have hb : t ≤ (3/16) := a3
                     have hS : t * prev q 5 59 + prev q 7 59 = d181 t := by rw [show prev q 5 59 = q 54 from rfl, hq54p, show prev q 7 59 = q 52 from rfl, hq52p]; exact i60 t
                     have r5 : 0 < d181 t := e274 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                     by_cases g6 : 1 < d181 t
                     · exact step_kill (hqnn 59) (hrec 59) hS g6
                     · have hq59p : q 59 = 1 - d181 t := step_pos (hqnn 59) (hrec 59) hS r5
                       have hS : t * prev q 5 60 + prev q 7 60 = d86 t := by rw [show prev q 5 60 = q 55 from rfl, hq55p, show prev q 7 60 = q 53 from rfl, hq53p]; exact i61 t
                       have he : 0 < d86 t := e272 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                       have hq60p : q 60 = 1 - d86 t := step_pos (hqnn 60) (hrec 60) hS he
                       have hS : t * prev q 5 61 + prev q 7 61 = d138 t := by rw [show prev q 5 61 = q 56 from rfl, hq56p, show prev q 7 61 = q 54 from rfl, hq54p]; exact i62 t
                       have he : 0 < d138 t := e276 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                       have hq61p : q 61 = 1 - d138 t := step_pos (hqnn 61) (hrec 61) hS he
                       have hS : t * prev q 5 62 + prev q 7 62 = d8 t := by rw [show prev q 5 62 = q 57 from rfl, hq57p, show prev q 7 62 = q 55 from rfl, hq55p]; exact i63 t
                       have he : 0 < d8 t := e284 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                       have hq62p : q 62 = 1 - d8 t := step_pos (hqnn 62) (hrec 62) hS he
                       have hS : t * prev q 5 63 + prev q 7 63 = d162 t := by rw [show prev q 5 63 = q 58 from rfl, hq58p, show prev q 7 63 = q 56 from rfl, hq56p]; exact i64 t
                       have he : 0 < d162 t := e279 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                       have hq63p : q 63 = 1 - d162 t := step_pos (hqnn 63) (hrec 63) hS he
                       have hS : t * prev q 5 64 + prev q 7 64 = d59 t := by rw [show prev q 5 64 = q 59 from rfl, hq59p, show prev q 7 64 = q 57 from rfl, hq57p]; exact i65 t
                       have he : 0 < d59 t := e271 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                       have hq64p : q 64 = 1 - d59 t := step_pos (hqnn 64) (hrec 64) hS he
                       have hS : t * prev q 5 65 + prev q 7 65 = d219 t := by rw [show prev q 5 65 = q 60 from rfl, hq60p, show prev q 7 65 = q 58 from rfl, hq58p]; exact i66 t
                       have he : 0 < d219 t := e283 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                       have hq65p : q 65 = 1 - d219 t := step_pos (hqnn 65) (hrec 65) hS he
                       have hS : t * prev q 5 66 + prev q 7 66 = d19 t := by rw [show prev q 5 66 = q 61 from rfl, hq61p, show prev q 7 66 = q 59 from rfl, hq59p]; exact i67 t
                       have he : 0 < d19 t := e282 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                       have hq66p : q 66 = 1 - d19 t := step_pos (hqnn 66) (hrec 66) hS he
                       have hS : t * prev q 5 67 + prev q 7 67 = d139 t := by rw [show prev q 5 67 = q 62 from rfl, hq62p, show prev q 7 67 = q 60 from rfl, hq60p]; exact i68 t
                       have he : 0 < d139 t := e281 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                       have hq67p : q 67 = 1 - d139 t := step_pos (hqnn 67) (hrec 67) hS he
                       have hS : t * prev q 5 68 + prev q 7 68 = d36 t := by rw [show prev q 5 68 = q 63 from rfl, hq63p, show prev q 7 68 = q 61 from rfl, hq61p]; exact i69 t
                       have he : 0 < d36 t := e287 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                       have hq68p : q 68 = 1 - d36 t := step_pos (hqnn 68) (hrec 68) hS he
                       have hS : t * prev q 5 73 + prev q 7 73 = d183 t := by rw [show prev q 5 73 = q 68 from rfl, hq68p, show prev q 7 73 = q 66 from rfl, hq66p]; exact i70 t
                       have he : 1 < d183 t := e280 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                       exact step_kill (hqnn 73) (hrec 73) hS he
                   ·
                     have ha : (3/16) ≤ t := b4
                     have hS : t * prev q 5 59 + prev q 7 59 = d181 t := by rw [show prev q 5 59 = q 54 from rfl, hq54p, show prev q 7 59 = q 52 from rfl, hq52p]; exact i60 t
                     have he : 1 < d181 t := e88 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                     exact step_kill (hqnn 59) (hrec 59) hS he
                ·
                 have hS : t * prev q 5 34 + prev q 7 34 = d2 t := by rw [show prev q 5 34 = q 29 from rfl, hq29p, show prev q 7 34 = q 27 from rfl, hq27p]; exact i19 t
                 have he : 0 < d2 t := e174 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq34p : q 34 = 1 - d2 t := step_pos (hqnn 34) (hrec 34) hS he
                 have hS : t * prev q 5 35 + prev q 7 35 = d250 t := by rw [show prev q 5 35 = q 30 from rfl, hq30p, show prev q 7 35 = q 28 from rfl, hq28p]; exact i41 t
                 have he : 0 < d250 t := e136 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 have hq35p : q 35 = 1 - d250 t := step_pos (hqnn 35) (hrec 35) hS he
                 have hS : t * prev q 5 40 + prev q 7 40 = d125 t := by rw [show prev q 5 40 = q 35 from rfl, hq35p, show prev q 7 40 = q 33 from rfl, hq331]; exact i71 t
                 have he : 1 < d125 t := e213 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 exact step_kill (hqnn 40) (hrec 40) hS he
               ·
                have hS : t * prev q 5 28 + prev q 7 28 = d212 t := by rw [show prev q 5 28 = q 23 from rfl, hq231, show prev q 7 28 = q 21 from rfl, hq211]; exact i72 t
                have he : 1 < d212 t := e247 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                exact step_kill (hqnn 28) (hrec 28) hS he
             ·
              have hS : t * prev q 5 19 + prev q 7 19 = d211 t := by rw [show prev q 5 19 = q 14 from rfl, hq140, show prev q 7 19 = q 12 from rfl, hq12p]; exact i8 t
              have he : 0 < d211 t := e217 (by linarith only [ha, hb]) (by linarith only [ha, hb])
              have hq19p : q 19 = 1 - d211 t := step_pos (hqnn 19) (hrec 19) hS he
              have hS : t * prev q 5 20 + prev q 7 20 = d102 t := by rw [show prev q 5 20 = q 15 from rfl, hq15p, show prev q 7 20 = q 13 from rfl, hq130]; exact i9 t
              have he : 0 < d102 t := e249 (by linarith only [ha, hb]) (by linarith only [ha, hb])
              have hq20p : q 20 = 1 - d102 t := step_pos (hqnn 20) (hrec 20) hS he
              have hS : t * prev q 5 25 + prev q 7 25 = d239 t := by rw [show prev q 5 25 = q 20 from rfl, hq20p, show prev q 7 25 = q 18 from rfl, hq181]; exact i73 t
              have he : 1 < d239 t := e234 (by linarith only [ha, hb]) (by linarith only [ha, hb])
              exact step_kill (hqnn 25) (hrec 25) hS he
            ·
             have hS : t * prev q 5 17 + prev q 7 17 = d159 t := by rw [show prev q 5 17 = q 12 from rfl, hq12p, show prev q 7 17 = q 10 from rfl, hq10p]; exact i7 t
             have he : 0 < d159 t := e17 (by linarith only [ha, hb]) (by linarith only [ha, hb])
             have hq17p : q 17 = 1 - d159 t := step_pos (hqnn 17) (hrec 17) hS he
             have hS : t * prev q 5 18 + prev q 7 18 = 0 := by rw [show prev q 5 18 = q 13 from rfl, hq130, show prev q 7 18 = q 11 from rfl, hq110]; exact i0 t
             rcases free_split (hrec 18) hS with hq180 | hq181
             ·
              have hS : t * prev q 5 19 + prev q 7 19 = d211 t := by rw [show prev q 5 19 = q 14 from rfl, hq140, show prev q 7 19 = q 12 from rfl, hq12p]; exact i8 t
              have he : 0 < d211 t := e217 (by linarith only [ha, hb]) (by linarith only [ha, hb])
              have hq19p : q 19 = 1 - d211 t := step_pos (hqnn 19) (hrec 19) hS he
              have hS : t * prev q 5 20 + prev q 7 20 = d102 t := by rw [show prev q 5 20 = q 15 from rfl, hq15p, show prev q 7 20 = q 13 from rfl, hq130]; exact i9 t
              have he : 0 < d102 t := e249 (by linarith only [ha, hb]) (by linarith only [ha, hb])
              have hq20p : q 20 = 1 - d102 t := step_pos (hqnn 20) (hrec 20) hS he
              have hS : t * prev q 5 21 + prev q 7 21 = d211 t := by rw [show prev q 5 21 = q 16 from rfl, hq161, show prev q 7 21 = q 14 from rfl, hq140]; exact i1 t
              have he : 0 < d211 t := e217 (by linarith only [ha, hb]) (by linarith only [ha, hb])
              have hq21p : q 21 = 1 - d211 t := step_pos (hqnn 21) (hrec 21) hS he
              have hS : t * prev q 5 22 + prev q 7 22 = d32 t := by rw [show prev q 5 22 = q 17 from rfl, hq17p, show prev q 7 22 = q 15 from rfl, hq15p]; exact i10 t
              have he : 0 < d32 t := e261 (by linarith only [ha, hb]) (by linarith only [ha, hb])
              have hq22p : q 22 = 1 - d32 t := step_pos (hqnn 22) (hrec 22) hS he
              have hS : t * prev q 5 23 + prev q 7 23 = d129 t := by rw [show prev q 5 23 = q 18 from rfl, hq180, show prev q 7 23 = q 16 from rfl, hq161]; exact i2 t
              have he : 0 < d129 t := e218 (by linarith only [ha, hb]) (by linarith only [ha, hb])
              have hq23p : q 23 = 1 - d129 t := step_pos (hqnn 23) (hrec 23) hS he
              have hS : t * prev q 5 24 + prev q 7 24 = d28 t := by rw [show prev q 5 24 = q 19 from rfl, hq19p, show prev q 7 24 = q 17 from rfl, hq17p]; exact i11 t
              have he : 0 < d28 t := e252 (by linarith only [ha, hb]) (by linarith only [ha, hb])
              have hq24p : q 24 = 1 - d28 t := step_pos (hqnn 24) (hrec 24) hS he
              have hS : t * prev q 5 25 + prev q 7 25 = d238 t := by rw [show prev q 5 25 = q 20 from rfl, hq20p, show prev q 7 25 = q 18 from rfl, hq180]; exact i12 t
              have he : 0 < d238 t := e248 (by linarith only [ha, hb]) (by linarith only [ha, hb])
              have hq25p : q 25 = 1 - d238 t := step_pos (hqnn 25) (hrec 25) hS he
              have hS : t * prev q 5 26 + prev q 7 26 = d132 t := by rw [show prev q 5 26 = q 21 from rfl, hq21p, show prev q 7 26 = q 19 from rfl, hq19p]; exact i74 t
              have he : 0 < d132 t := e200 (by linarith only [ha, hb]) (by linarith only [ha, hb])
              have hq26p : q 26 = 1 - d132 t := step_pos (hqnn 26) (hrec 26) hS he
              have hS : t * prev q 5 27 + prev q 7 27 = d178 t := by rw [show prev q 5 27 = q 22 from rfl, hq22p, show prev q 7 27 = q 20 from rfl, hq20p]; exact i14 t
              have he : 0 < d178 t := e59 (by linarith only [ha, hb]) (by linarith only [ha, hb])
              have hq27p : q 27 = 1 - d178 t := step_pos (hqnn 27) (hrec 27) hS he
              have hS : t * prev q 5 28 + prev q 7 28 = d131 t := by rw [show prev q 5 28 = q 23 from rfl, hq23p, show prev q 7 28 = q 21 from rfl, hq21p]; exact i4 t
              have he : 0 < d131 t := e147 (by linarith only [ha, hb]) (by linarith only [ha, hb])
              have hq28p : q 28 = 1 - d131 t := step_pos (hqnn 28) (hrec 28) hS he
              have hS : t * prev q 5 29 + prev q 7 29 = d189 t := by rw [show prev q 5 29 = q 24 from rfl, hq24p, show prev q 7 29 = q 22 from rfl, hq22p]; exact i15 t
              have he : 0 < d189 t := e162 (by linarith only [ha, hb]) (by linarith only [ha, hb])
              have hq29p : q 29 = 1 - d189 t := step_pos (hqnn 29) (hrec 29) hS he
              have hS : t * prev q 5 30 + prev q 7 30 = d112 t := by rw [show prev q 5 30 = q 25 from rfl, hq25p, show prev q 7 30 = q 23 from rfl, hq23p]; exact i75 t
              have he : 0 < d112 t := e180 (by linarith only [ha, hb]) (by linarith only [ha, hb])
              have hq30p : q 30 = 1 - d112 t := step_pos (hqnn 30) (hrec 30) hS he
              have hS : t * prev q 5 31 + prev q 7 31 = d225 t := by rw [show prev q 5 31 = q 26 from rfl, hq26p, show prev q 7 31 = q 24 from rfl, hq24p]; exact i76 t
              have he : 0 < d225 t := e5 (by linarith only [ha, hb]) (by linarith only [ha, hb])
              have hq31p : q 31 = 1 - d225 t := step_pos (hqnn 31) (hrec 31) hS he
              have hS : t * prev q 5 32 + prev q 7 32 = d55 t := by rw [show prev q 5 32 = q 27 from rfl, hq27p, show prev q 7 32 = q 25 from rfl, hq25p]; exact i18 t
              have he : 0 < d55 t := e149 (by linarith only [ha, hb]) (by linarith only [ha, hb])
              have hq32p : q 32 = 1 - d55 t := step_pos (hqnn 32) (hrec 32) hS he
              have hS : t * prev q 5 33 + prev q 7 33 = d157 t := by rw [show prev q 5 33 = q 28 from rfl, hq28p, show prev q 7 33 = q 26 from rfl, hq26p]; exact i77 t
              have he : 0 < d157 t := e78 (by linarith only [ha, hb]) (by linarith only [ha, hb])
              have hq33p : q 33 = 1 - d157 t := step_pos (hqnn 33) (hrec 33) hS he
              have hS : t * prev q 5 34 + prev q 7 34 = d2 t := by rw [show prev q 5 34 = q 29 from rfl, hq29p, show prev q 7 34 = q 27 from rfl, hq27p]; exact i19 t
              have he : 0 < d2 t := e174 (by linarith only [ha, hb]) (by linarith only [ha, hb])
              have hq34p : q 34 = 1 - d2 t := step_pos (hqnn 34) (hrec 34) hS he
              have hS : t * prev q 5 35 + prev q 7 35 = d249 t := by rw [show prev q 5 35 = q 30 from rfl, hq30p, show prev q 7 35 = q 28 from rfl, hq28p]; exact i78 t
              have he : 0 < d249 t := e97 (by linarith only [ha, hb]) (by linarith only [ha, hb])
              have hq35p : q 35 = 1 - d249 t := step_pos (hqnn 35) (hrec 35) hS he
              have hS : t * prev q 5 40 + prev q 7 40 = d122 t := by rw [show prev q 5 40 = q 35 from rfl, hq35p, show prev q 7 40 = q 33 from rfl, hq33p]; exact i79 t
              have he : 1 < d122 t := e256 (by linarith only [ha, hb]) (by linarith only [ha, hb])
              exact step_kill (hqnn 40) (hrec 40) hS he
             ·
              have hS : t * prev q 5 23 + prev q 7 23 = d212 t := by rw [show prev q 5 23 = q 18 from rfl, hq181, show prev q 7 23 = q 16 from rfl, hq161]; exact i72 t
              have he : 1 < d212 t := e247 (by linarith only [ha, hb]) (by linarith only [ha, hb])
              exact step_kill (hqnn 23) (hrec 23) hS he
           ·
            have hS : t * prev q 5 15 + prev q 7 15 = d229 t := by rw [show prev q 5 15 = q 10 from rfl, hq10p, show prev q 7 15 = q 8 from rfl, hq80]; exact i6 t
            have he : 0 < d229 t := e61 (by linarith only [ha, hb]) (by linarith only [ha, hb])
            have hq15p : q 15 = 1 - d229 t := step_pos (hqnn 15) (hrec 15) hS he
            have hS : t * prev q 5 16 + prev q 7 16 = 0 := by rw [show prev q 5 16 = q 11 from rfl, hq110, show prev q 7 16 = q 9 from rfl, hq90]; exact i0 t
            rcases free_split (hrec 16) hS with hq160 | hq161
            ·
             have hS : t * prev q 5 17 + prev q 7 17 = d159 t := by rw [show prev q 5 17 = q 12 from rfl, hq12p, show prev q 7 17 = q 10 from rfl, hq10p]; exact i7 t
             have he : 0 < d159 t := e17 (by linarith only [ha, hb]) (by linarith only [ha, hb])
             have hq17p : q 17 = 1 - d159 t := step_pos (hqnn 17) (hrec 17) hS he
             have hS : t * prev q 5 18 + prev q 7 18 = 0 := by rw [show prev q 5 18 = q 13 from rfl, hq130, show prev q 7 18 = q 11 from rfl, hq110]; exact i0 t
             rcases free_split (hrec 18) hS with hq180 | hq181
             ·
              have hS : t * prev q 5 19 + prev q 7 19 = d156 t := by rw [show prev q 5 19 = q 14 from rfl, hq141, show prev q 7 19 = q 12 from rfl, hq12p]; exact i80 t
              have he : 0 < d156 t := e14 (by linarith only [ha, hb]) (by linarith only [ha, hb])
              have hq19p : q 19 = 1 - d156 t := step_pos (hqnn 19) (hrec 19) hS he
              have hS : t * prev q 5 20 + prev q 7 20 = d102 t := by rw [show prev q 5 20 = q 15 from rfl, hq15p, show prev q 7 20 = q 13 from rfl, hq130]; exact i9 t
              have he : 0 < d102 t := e249 (by linarith only [ha, hb]) (by linarith only [ha, hb])
              have hq20p : q 20 = 1 - d102 t := step_pos (hqnn 20) (hrec 20) hS he
              have hS : t * prev q 5 21 + prev q 7 21 = d129 t := by rw [show prev q 5 21 = q 16 from rfl, hq160, show prev q 7 21 = q 14 from rfl, hq141]; exact i2 t
              have he : 0 < d129 t := e218 (by linarith only [ha, hb]) (by linarith only [ha, hb])
              have hq21p : q 21 = 1 - d129 t := step_pos (hqnn 21) (hrec 21) hS he
              have hS : t * prev q 5 22 + prev q 7 22 = d32 t := by rw [show prev q 5 22 = q 17 from rfl, hq17p, show prev q 7 22 = q 15 from rfl, hq15p]; exact i10 t
              have he : 0 < d32 t := e261 (by linarith only [ha, hb]) (by linarith only [ha, hb])
              have hq22p : q 22 = 1 - d32 t := step_pos (hqnn 22) (hrec 22) hS he
              have hS : t * prev q 5 23 + prev q 7 23 = 0 := by rw [show prev q 5 23 = q 18 from rfl, hq180, show prev q 7 23 = q 16 from rfl, hq160]; exact i0 t
              rcases free_split (hrec 23) hS with hq230 | hq231
              ·
               have hS : t * prev q 5 24 + prev q 7 24 = d45 t := by rw [show prev q 5 24 = q 19 from rfl, hq19p, show prev q 7 24 = q 17 from rfl, hq17p]; exact i81 t
               have he : 0 < d45 t := e122 (by linarith only [ha, hb]) (by linarith only [ha, hb])
               have hq24p : q 24 = 1 - d45 t := step_pos (hqnn 24) (hrec 24) hS he
               have hS : t * prev q 5 25 + prev q 7 25 = d238 t := by rw [show prev q 5 25 = q 20 from rfl, hq20p, show prev q 7 25 = q 18 from rfl, hq180]; exact i12 t
               have he : 0 < d238 t := e248 (by linarith only [ha, hb]) (by linarith only [ha, hb])
               have hq25p : q 25 = 1 - d238 t := step_pos (hqnn 25) (hrec 25) hS he
               have hS : t * prev q 5 26 + prev q 7 26 = d130 t := by rw [show prev q 5 26 = q 21 from rfl, hq21p, show prev q 7 26 = q 19 from rfl, hq19p]; exact i82 t
               have he : 0 < d130 t := e268 (by linarith only [ha, hb]) (by linarith only [ha, hb])
               have hq26p : q 26 = 1 - d130 t := step_pos (hqnn 26) (hrec 26) hS he
               have hS : t * prev q 5 27 + prev q 7 27 = d178 t := by rw [show prev q 5 27 = q 22 from rfl, hq22p, show prev q 7 27 = q 20 from rfl, hq20p]; exact i14 t
               have he : 0 < d178 t := e59 (by linarith only [ha, hb]) (by linarith only [ha, hb])
               have hq27p : q 27 = 1 - d178 t := step_pos (hqnn 27) (hrec 27) hS he
               have hS : t * prev q 5 28 + prev q 7 28 = 0 := by rw [show prev q 5 28 = q 23 from rfl, hq230, show prev q 7 28 = q 21 from rfl, hq21p]; exact i5 t
               rcases free_split (hrec 28) hS with hq280 | hq281
               ·
                have hS : t * prev q 5 29 + prev q 7 29 = d201 t := by rw [show prev q 5 29 = q 24 from rfl, hq24p, show prev q 7 29 = q 22 from rfl, hq22p]; exact i83 t
                have he : 0 < d201 t := e235 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq29p : q 29 = 1 - d201 t := step_pos (hqnn 29) (hrec 29) hS he
                have hS : t * prev q 5 30 + prev q 7 30 = d112 t := by rw [show prev q 5 30 = q 25 from rfl, hq25p, show prev q 7 30 = q 23 from rfl, hq230]; exact i16 t
                have he : 0 < d112 t := e180 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq30p : q 30 = 1 - d112 t := step_pos (hqnn 30) (hrec 30) hS he
                have hS : t * prev q 5 31 + prev q 7 31 = d188 t := by rw [show prev q 5 31 = q 26 from rfl, hq26p, show prev q 7 31 = q 24 from rfl, hq24p]; exact i84 t
                have he : 0 < d188 t := e161 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq31p : q 31 = 1 - d188 t := step_pos (hqnn 31) (hrec 31) hS he
                have hS : t * prev q 5 32 + prev q 7 32 = d55 t := by rw [show prev q 5 32 = q 27 from rfl, hq27p, show prev q 7 32 = q 25 from rfl, hq25p]; exact i18 t
                have he : 0 < d55 t := e149 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq32p : q 32 = 1 - d55 t := step_pos (hqnn 32) (hrec 32) hS he
                have hS : t * prev q 5 33 + prev q 7 33 = d156 t := by rw [show prev q 5 33 = q 28 from rfl, hq280, show prev q 7 33 = q 26 from rfl, hq26p]; exact i85 t
                have he : 0 < d156 t := e14 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq33p : q 33 = 1 - d156 t := step_pos (hqnn 33) (hrec 33) hS he
                have hS : t * prev q 5 34 + prev q 7 34 = d10 t := by rw [show prev q 5 34 = q 29 from rfl, hq29p, show prev q 7 34 = q 27 from rfl, hq27p]; exact i86 t
                have he : 0 < d10 t := e44 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq34p : q 34 = 1 - d10 t := step_pos (hqnn 34) (hrec 34) hS he
                have hS : t * prev q 5 35 + prev q 7 35 = d250 t := by rw [show prev q 5 35 = q 30 from rfl, hq30p, show prev q 7 35 = q 28 from rfl, hq280]; exact i20 t
                have he : 0 < d250 t := e136 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq35p : q 35 = 1 - d250 t := step_pos (hqnn 35) (hrec 35) hS he
                have hS : t * prev q 5 36 + prev q 7 36 = d14 t := by rw [show prev q 5 36 = q 31 from rfl, hq31p, show prev q 7 36 = q 29 from rfl, hq29p]; exact i87 t
                have he : 0 < d14 t := e214 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq36p : q 36 = 1 - d14 t := step_pos (hqnn 36) (hrec 36) hS he
                have hS : t * prev q 5 37 + prev q 7 37 = d195 t := by rw [show prev q 5 37 = q 32 from rfl, hq32p, show prev q 7 37 = q 30 from rfl, hq30p]; exact i22 t
                have he : 0 < d195 t := e107 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq37p : q 37 = 1 - d195 t := step_pos (hqnn 37) (hrec 37) hS he
                have hS : t * prev q 5 38 + prev q 7 38 = d71 t := by rw [show prev q 5 38 = q 33 from rfl, hq33p, show prev q 7 38 = q 31 from rfl, hq31p]; exact i88 t
                have he : 0 < d71 t := e33 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq38p : q 38 = 1 - d71 t := step_pos (hqnn 38) (hrec 38) hS he
                have hS : t * prev q 5 39 + prev q 7 39 = d152 t := by rw [show prev q 5 39 = q 34 from rfl, hq34p, show prev q 7 39 = q 32 from rfl, hq32p]; exact i89 t
                have he : 0 < d152 t := e77 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq39p : q 39 = 1 - d152 t := step_pos (hqnn 39) (hrec 39) hS he
                have hS : t * prev q 5 40 + prev q 7 40 = d126 t := by rw [show prev q 5 40 = q 35 from rfl, hq35p, show prev q 7 40 = q 33 from rfl, hq33p]; exact i90 t
                have he : 0 < d126 t := e166 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq40p : q 40 = 1 - d126 t := step_pos (hqnn 40) (hrec 40) hS he
                have hS : t * prev q 5 41 + prev q 7 41 = d166 t := by rw [show prev q 5 41 = q 36 from rfl, hq36p, show prev q 7 41 = q 34 from rfl, hq34p]; exact i91 t
                have he : 0 < d166 t := e155 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq41p : q 41 = 1 - d166 t := step_pos (hqnn 41) (hrec 41) hS he
                have hS : t * prev q 5 42 + prev q 7 42 = d66 t := by rw [show prev q 5 42 = q 37 from rfl, hq37p, show prev q 7 42 = q 35 from rfl, hq35p]; exact i27 t
                have he : 0 < d66 t := e93 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq42p : q 42 = 1 - d66 t := step_pos (hqnn 42) (hrec 42) hS he
                have hS : t * prev q 5 43 + prev q 7 43 = d163 t := by rw [show prev q 5 43 = q 38 from rfl, hq38p, show prev q 7 43 = q 36 from rfl, hq36p]; exact i92 t
                have he : 0 < d163 t := e206 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq43p : q 43 = 1 - d163 t := step_pos (hqnn 43) (hrec 43) hS he
                have hS : t * prev q 5 44 + prev q 7 44 = d25 t := by rw [show prev q 5 44 = q 39 from rfl, hq39p, show prev q 7 44 = q 37 from rfl, hq37p]; exact i93 t
                have he : 0 < d25 t := e267 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq44p : q 44 = 1 - d25 t := step_pos (hqnn 44) (hrec 44) hS he
                have hS : t * prev q 5 45 + prev q 7 45 = d258 t := by rw [show prev q 5 45 = q 40 from rfl, hq40p, show prev q 7 45 = q 38 from rfl, hq38p]; exact i94 t
                have he : 0 < d258 t := e104 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq45p : q 45 = 1 - d258 t := step_pos (hqnn 45) (hrec 45) hS he
                have hS : t * prev q 5 46 + prev q 7 46 = d46 t := by rw [show prev q 5 46 = q 41 from rfl, hq41p, show prev q 7 46 = q 39 from rfl, hq39p]; exact i95 t
                have he : 0 < d46 t := e40 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq46p : q 46 = 1 - d46 t := step_pos (hqnn 46) (hrec 46) hS he
                have hS : t * prev q 5 47 + prev q 7 47 = d205 t := by rw [show prev q 5 47 = q 42 from rfl, hq42p, show prev q 7 47 = q 40 from rfl, hq40p]; exact i96 t
                have he : 0 < d205 t := e20 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq47p : q 47 = 1 - d205 t := step_pos (hqnn 47) (hrec 47) hS he
                have hS : t * prev q 5 48 + prev q 7 48 = d48 t := by rw [show prev q 5 48 = q 43 from rfl, hq43p, show prev q 7 48 = q 41 from rfl, hq41p]; exact i97 t
                have he : 0 < d48 t := e16 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq48p : q 48 = 1 - d48 t := step_pos (hqnn 48) (hrec 48) hS he
                have hS : t * prev q 5 49 + prev q 7 49 = d169 t := by rw [show prev q 5 49 = q 44 from rfl, hq44p, show prev q 7 49 = q 42 from rfl, hq42p]; exact i98 t
                have he : 0 < d169 t := e225 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq49p : q 49 = 1 - d169 t := step_pos (hqnn 49) (hrec 49) hS he
                have hS : t * prev q 5 50 + prev q 7 50 = d83 t := by rw [show prev q 5 50 = q 45 from rfl, hq45p, show prev q 7 50 = q 43 from rfl, hq43p]; exact i99 t
                have he : 0 < d83 t := e254 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq50p : q 50 = 1 - d83 t := step_pos (hqnn 50) (hrec 50) hS he
                have hS : t * prev q 5 51 + prev q 7 51 = d197 t := by rw [show prev q 5 51 = q 46 from rfl, hq46p, show prev q 7 51 = q 44 from rfl, hq44p]; exact i100 t
                have he : 0 < d197 t := e42 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq51p : q 51 = 1 - d197 t := step_pos (hqnn 51) (hrec 51) hS he
                have hS : t * prev q 5 52 + prev q 7 52 = d75 t := by rw [show prev q 5 52 = q 47 from rfl, hq47p, show prev q 7 52 = q 45 from rfl, hq45p]; exact i101 t
                have he : 0 < d75 t := e68 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq52p : q 52 = 1 - d75 t := step_pos (hqnn 52) (hrec 52) hS he
                have hS : t * prev q 5 53 + prev q 7 53 = d209 t := by rw [show prev q 5 53 = q 48 from rfl, hq48p, show prev q 7 53 = q 46 from rfl, hq46p]; exact i102 t
                have he : 0 < d209 t := e173 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq53p : q 53 = 1 - d209 t := step_pos (hqnn 53) (hrec 53) hS he
                have hS : t * prev q 5 54 + prev q 7 54 = d44 t := by rw [show prev q 5 54 = q 49 from rfl, hq49p, show prev q 7 54 = q 47 from rfl, hq47p]; exact i103 t
                have he : 0 < d44 t := e269 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq54p : q 54 = 1 - d44 t := step_pos (hqnn 54) (hrec 54) hS he
                have hS : t * prev q 5 55 + prev q 7 55 = d217 t := by rw [show prev q 5 55 = q 50 from rfl, hq50p, show prev q 7 55 = q 48 from rfl, hq48p]; exact i104 t
                have he : 0 < d217 t := e245 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq55p : q 55 = 1 - d217 t := step_pos (hqnn 55) (hrec 55) hS he
                have hS : t * prev q 5 56 + prev q 7 56 = d79 t := by rw [show prev q 5 56 = q 51 from rfl, hq51p, show prev q 7 56 = q 49 from rfl, hq49p]; exact i105 t
                have he : 0 < d79 t := e246 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq56p : q 56 = 1 - d79 t := step_pos (hqnn 56) (hrec 56) hS he
                have hS : t * prev q 5 57 + prev q 7 57 = d136 t := by rw [show prev q 5 57 = q 52 from rfl, hq52p, show prev q 7 57 = q 50 from rfl, hq50p]; exact i106 t
                have he : 0 < d136 t := e89 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq57p : q 57 = 1 - d136 t := step_pos (hqnn 57) (hrec 57) hS he
                have hS : t * prev q 5 58 + prev q 7 58 = d17 t := by rw [show prev q 5 58 = q 53 from rfl, hq53p, show prev q 7 58 = q 51 from rfl, hq51p]; exact i107 t
                have he : 0 < d17 t := e221 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq58p : q 58 = 1 - d17 t := step_pos (hqnn 58) (hrec 58) hS he
                have hS : t * prev q 5 59 + prev q 7 59 = d182 t := by rw [show prev q 5 59 = q 54 from rfl, hq54p, show prev q 7 59 = q 52 from rfl, hq52p]; exact i108 t
                have he : 0 < d182 t := e54 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq59p : q 59 = 1 - d182 t := step_pos (hqnn 59) (hrec 59) hS he
                have hS : t * prev q 5 60 + prev q 7 60 = d87 t := by rw [show prev q 5 60 = q 55 from rfl, hq55p, show prev q 7 60 = q 53 from rfl, hq53p]; exact i109 t
                have he : 0 < d87 t := e231 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq60p : q 60 = 1 - d87 t := step_pos (hqnn 60) (hrec 60) hS he
                have hS : t * prev q 5 61 + prev q 7 61 = d144 t := by rw [show prev q 5 61 = q 56 from rfl, hq56p, show prev q 7 61 = q 54 from rfl, hq54p]; exact i110 t
                have he : 0 < d144 t := e92 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq61p : q 61 = 1 - d144 t := step_pos (hqnn 61) (hrec 61) hS he
                have hS : t * prev q 5 62 + prev q 7 62 = d7 t := by rw [show prev q 5 62 = q 57 from rfl, hq57p, show prev q 7 62 = q 55 from rfl, hq55p]; exact i111 t
                have he : 0 < d7 t := e146 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq62p : q 62 = 1 - d7 t := step_pos (hqnn 62) (hrec 62) hS he
                have hS : t * prev q 5 63 + prev q 7 63 = d165 t := by rw [show prev q 5 63 = q 58 from rfl, hq58p, show prev q 7 63 = q 56 from rfl, hq56p]; exact i112 t
                have he : 0 < d165 t := e219 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq63p : q 63 = 1 - d165 t := step_pos (hqnn 63) (hrec 63) hS he
                have hS : t * prev q 5 64 + prev q 7 64 = d61 t := by rw [show prev q 5 64 = q 59 from rfl, hq59p, show prev q 7 64 = q 57 from rfl, hq57p]; exact i113 t
                have he : 0 < d61 t := e60 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq64p : q 64 = 1 - d61 t := step_pos (hqnn 64) (hrec 64) hS he
                have hS : t * prev q 5 65 + prev q 7 65 = d220 t := by rw [show prev q 5 65 = q 60 from rfl, hq60p, show prev q 7 65 = q 58 from rfl, hq58p]; exact i114 t
                have he : 0 < d220 t := e13 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq65p : q 65 = 1 - d220 t := step_pos (hqnn 65) (hrec 65) hS he
                have hS : t * prev q 5 66 + prev q 7 66 = d21 t := by rw [show prev q 5 66 = q 61 from rfl, hq61p, show prev q 7 66 = q 59 from rfl, hq59p]; exact i115 t
                have he : 0 < d21 t := e168 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq66p : q 66 = 1 - d21 t := step_pos (hqnn 66) (hrec 66) hS he
                have hS : t * prev q 5 67 + prev q 7 67 = d140 t := by rw [show prev q 5 67 = q 62 from rfl, hq62p, show prev q 7 67 = q 60 from rfl, hq60p]; exact i116 t
                have he : 0 < d140 t := e251 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq67p : q 67 = 1 - d140 t := step_pos (hqnn 67) (hrec 67) hS he
                rcases le_total t (2/13) with a7|b8
                ·
                  have hb : t ≤ (2/13) := a7
                  have hS : t * prev q 5 68 + prev q 7 68 = d43 t := by rw [show prev q 5 68 = q 63 from rfl, hq63p, show prev q 7 68 = q 61 from rfl, hq61p]; exact i117 t
                  have he : 1 < d43 t := e278 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                  exact step_kill (hqnn 68) (hrec 68) hS he
                ·
                  have ha : (2/13) ≤ t := b8
                  rcases le_total t (7/45) with a9|b10
                  ·
                    have hb : t ≤ (7/45) := a9
                    have hS : t * prev q 5 68 + prev q 7 68 = d43 t := by rw [show prev q 5 68 = q 63 from rfl, hq63p, show prev q 7 68 = q 61 from rfl, hq61p]; exact i117 t
                    have r11 : 0 < d43 t := e163 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                    by_cases g12 : 1 < d43 t
                    · exact step_kill (hqnn 68) (hrec 68) hS g12
                    · have hq68p : q 68 = 1 - d43 t := step_pos (hqnn 68) (hrec 68) hS r11
                      have hS : t * prev q 5 69 + prev q 7 69 = d200 t := by rw [show prev q 5 69 = q 64 from rfl, hq64p, show prev q 7 69 = q 62 from rfl, hq62p]; exact i118 t
                      have he : 0 < d200 t := e52 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                      have hq69p : q 69 = 1 - d200 t := step_pos (hqnn 69) (hrec 69) hS he
                      have hS : t * prev q 5 70 + prev q 7 70 = d90 t := by rw [show prev q 5 70 = q 65 from rfl, hq65p, show prev q 7 70 = q 63 from rfl, hq63p]; exact i119 t
                      have he : 0 < d90 t := e164 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                      have hq70p : q 70 = 1 - d90 t := step_pos (hqnn 70) (hrec 70) hS he
                      have hS : t * prev q 5 71 + prev q 7 71 = d164 t := by rw [show prev q 5 71 = q 66 from rfl, hq66p, show prev q 7 71 = q 64 from rfl, hq64p]; exact i120 t
                      have he : 0 < d164 t := e15 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                      have hq71p : q 71 = 1 - d164 t := step_pos (hqnn 71) (hrec 71) hS he
                      have hS : t * prev q 5 72 + prev q 7 72 = d12 t := by rw [show prev q 5 72 = q 67 from rfl, hq67p, show prev q 7 72 = q 65 from rfl, hq65p]; exact i121 t
                      have he : 0 < d12 t := e159 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                      have hq72p : q 72 = 1 - d12 t := step_pos (hqnn 72) (hrec 72) hS he
                      have hS : t * prev q 5 73 + prev q 7 73 = d184 t := by rw [show prev q 5 73 = q 68 from rfl, hq68p, show prev q 7 73 = q 66 from rfl, hq66p]; exact i122 t
                      have he : 0 < d184 t := e3 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                      have hq73p : q 73 = 1 - d184 t := step_pos (hqnn 73) (hrec 73) hS he
                      have hS : t * prev q 5 74 + prev q 7 74 = d70 t := by rw [show prev q 5 74 = q 69 from rfl, hq69p, show prev q 7 74 = q 67 from rfl, hq67p]; exact i123 t
                      have he : 0 < d70 t := e9 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                      have hq74p : q 74 = 1 - d70 t := step_pos (hqnn 74) (hrec 74) hS he
                      have hS : t * prev q 5 75 + prev q 7 75 = d222 t := by rw [show prev q 5 75 = q 70 from rfl, hq70p, show prev q 7 75 = q 68 from rfl, hq68p]; exact i124 t
                      have he : 0 < d222 t := e215 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                      have hq75p : q 75 = 1 - d222 t := step_pos (hqnn 75) (hrec 75) hS he
                      have hS : t * prev q 5 76 + prev q 7 76 = d27 t := by rw [show prev q 5 76 = q 71 from rfl, hq71p, show prev q 7 76 = q 69 from rfl, hq69p]; exact i125 t
                      have he : 0 < d27 t := e65 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                      have hq76p : q 76 = 1 - d27 t := step_pos (hqnn 76) (hrec 76) hS he
                      have hS : t * prev q 5 77 + prev q 7 77 = d146 t := by rw [show prev q 5 77 = q 72 from rfl, hq72p, show prev q 7 77 = q 70 from rfl, hq70p]; exact i126 t
                      have he : 0 < d146 t := e197 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                      have hq77p : q 77 = 1 - d146 t := step_pos (hqnn 77) (hrec 77) hS he
                      have hS : t * prev q 5 82 + prev q 7 82 = d18 t := by rw [show prev q 5 82 = q 77 from rfl, hq77p, show prev q 7 82 = q 75 from rfl, hq75p]; exact i127 t
                      have he : 1 < d18 t := e275 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                      exact step_kill (hqnn 82) (hrec 82) hS he
                  ·
                    have ha : (7/45) ≤ t := b10
                    have hS : t * prev q 5 68 + prev q 7 68 = d43 t := by rw [show prev q 5 68 = q 63 from rfl, hq63p, show prev q 7 68 = q 61 from rfl, hq61p]; exact i117 t
                    have he : 0 < d43 t := e163 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                    have hq68p : q 68 = 1 - d43 t := step_pos (hqnn 68) (hrec 68) hS he
                    have hS : t * prev q 5 69 + prev q 7 69 = d200 t := by rw [show prev q 5 69 = q 64 from rfl, hq64p, show prev q 7 69 = q 62 from rfl, hq62p]; exact i118 t
                    have he : 0 < d200 t := e52 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                    have hq69p : q 69 = 1 - d200 t := step_pos (hqnn 69) (hrec 69) hS he
                    have hS : t * prev q 5 70 + prev q 7 70 = d90 t := by rw [show prev q 5 70 = q 65 from rfl, hq65p, show prev q 7 70 = q 63 from rfl, hq63p]; exact i119 t
                    have he : 0 < d90 t := e164 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                    have hq70p : q 70 = 1 - d90 t := step_pos (hqnn 70) (hrec 70) hS he
                    have hS : t * prev q 5 71 + prev q 7 71 = d164 t := by rw [show prev q 5 71 = q 66 from rfl, hq66p, show prev q 7 71 = q 64 from rfl, hq64p]; exact i120 t
                    have he : 0 < d164 t := e15 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                    have hq71p : q 71 = 1 - d164 t := step_pos (hqnn 71) (hrec 71) hS he
                    have hS : t * prev q 5 72 + prev q 7 72 = d12 t := by rw [show prev q 5 72 = q 67 from rfl, hq67p, show prev q 7 72 = q 65 from rfl, hq65p]; exact i121 t
                    have he : 0 < d12 t := e159 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                    have hq72p : q 72 = 1 - d12 t := step_pos (hqnn 72) (hrec 72) hS he
                    have hS : t * prev q 5 73 + prev q 7 73 = d184 t := by rw [show prev q 5 73 = q 68 from rfl, hq68p, show prev q 7 73 = q 66 from rfl, hq66p]; exact i122 t
                    have he : 0 < d184 t := e3 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                    have hq73p : q 73 = 1 - d184 t := step_pos (hqnn 73) (hrec 73) hS he
                    have hS : t * prev q 5 74 + prev q 7 74 = d70 t := by rw [show prev q 5 74 = q 69 from rfl, hq69p, show prev q 7 74 = q 67 from rfl, hq67p]; exact i123 t
                    have he : 0 < d70 t := e9 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                    have hq74p : q 74 = 1 - d70 t := step_pos (hqnn 74) (hrec 74) hS he
                    have hS : t * prev q 5 75 + prev q 7 75 = d222 t := by rw [show prev q 5 75 = q 70 from rfl, hq70p, show prev q 7 75 = q 68 from rfl, hq68p]; exact i124 t
                    have he : 0 < d222 t := e215 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                    have hq75p : q 75 = 1 - d222 t := step_pos (hqnn 75) (hrec 75) hS he
                    have hS : t * prev q 5 76 + prev q 7 76 = d27 t := by rw [show prev q 5 76 = q 71 from rfl, hq71p, show prev q 7 76 = q 69 from rfl, hq69p]; exact i125 t
                    have he : 0 < d27 t := e65 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                    have hq76p : q 76 = 1 - d27 t := step_pos (hqnn 76) (hrec 76) hS he
                    have hS : t * prev q 5 77 + prev q 7 77 = d146 t := by rw [show prev q 5 77 = q 72 from rfl, hq72p, show prev q 7 77 = q 70 from rfl, hq70p]; exact i126 t
                    have he : 0 < d146 t := e197 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                    have hq77p : q 77 = 1 - d146 t := step_pos (hqnn 77) (hrec 77) hS he
                    have hS : t * prev q 5 82 + prev q 7 82 = d18 t := by rw [show prev q 5 82 = q 77 from rfl, hq77p, show prev q 7 82 = q 75 from rfl, hq75p]; exact i127 t
                    have he : 1 < d18 t := e275 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                    exact step_kill (hqnn 82) (hrec 82) hS he
               ·
                have hS : t * prev q 5 29 + prev q 7 29 = d201 t := by rw [show prev q 5 29 = q 24 from rfl, hq24p, show prev q 7 29 = q 22 from rfl, hq22p]; exact i83 t
                have he : 0 < d201 t := e235 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq29p : q 29 = 1 - d201 t := step_pos (hqnn 29) (hrec 29) hS he
                have hS : t * prev q 5 30 + prev q 7 30 = d112 t := by rw [show prev q 5 30 = q 25 from rfl, hq25p, show prev q 7 30 = q 23 from rfl, hq230]; exact i16 t
                have he : 0 < d112 t := e180 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                have hq30p : q 30 = 1 - d112 t := step_pos (hqnn 30) (hrec 30) hS he
                have hS : t * prev q 5 35 + prev q 7 35 = d251 t := by rw [show prev q 5 35 = q 30 from rfl, hq30p, show prev q 7 35 = q 28 from rfl, hq281]; exact i36 t
                have he : 1 < d251 t := e229 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                exact step_kill (hqnn 35) (hrec 35) hS he
              ·
               have hS : t * prev q 5 24 + prev q 7 24 = d45 t := by rw [show prev q 5 24 = q 19 from rfl, hq19p, show prev q 7 24 = q 17 from rfl, hq17p]; exact i81 t
               have he : 0 < d45 t := e122 (by linarith only [ha, hb]) (by linarith only [ha, hb])
               have hq24p : q 24 = 1 - d45 t := step_pos (hqnn 24) (hrec 24) hS he
               have hS : t * prev q 5 25 + prev q 7 25 = d238 t := by rw [show prev q 5 25 = q 20 from rfl, hq20p, show prev q 7 25 = q 18 from rfl, hq180]; exact i12 t
               have he : 0 < d238 t := e248 (by linarith only [ha, hb]) (by linarith only [ha, hb])
               have hq25p : q 25 = 1 - d238 t := step_pos (hqnn 25) (hrec 25) hS he
               have hS : t * prev q 5 30 + prev q 7 30 = d113 t := by rw [show prev q 5 30 = q 25 from rfl, hq25p, show prev q 7 30 = q 23 from rfl, hq231]; exact i37 t
               have he : 1 < d113 t := e24 (by linarith only [ha, hb]) (by linarith only [ha, hb])
               exact step_kill (hqnn 30) (hrec 30) hS he
             ·
              have hS : t * prev q 5 19 + prev q 7 19 = d156 t := by rw [show prev q 5 19 = q 14 from rfl, hq141, show prev q 7 19 = q 12 from rfl, hq12p]; exact i80 t
              have he : 0 < d156 t := e14 (by linarith only [ha, hb]) (by linarith only [ha, hb])
              have hq19p : q 19 = 1 - d156 t := step_pos (hqnn 19) (hrec 19) hS he
              have hS : t * prev q 5 20 + prev q 7 20 = d102 t := by rw [show prev q 5 20 = q 15 from rfl, hq15p, show prev q 7 20 = q 13 from rfl, hq130]; exact i9 t
              have he : 0 < d102 t := e249 (by linarith only [ha, hb]) (by linarith only [ha, hb])
              have hq20p : q 20 = 1 - d102 t := step_pos (hqnn 20) (hrec 20) hS he
              have hS : t * prev q 5 25 + prev q 7 25 = d239 t := by rw [show prev q 5 25 = q 20 from rfl, hq20p, show prev q 7 25 = q 18 from rfl, hq181]; exact i73 t
              have he : 1 < d239 t := e234 (by linarith only [ha, hb]) (by linarith only [ha, hb])
              exact step_kill (hqnn 25) (hrec 25) hS he
            ·
             have hS : t * prev q 5 21 + prev q 7 21 = d212 t := by rw [show prev q 5 21 = q 16 from rfl, hq161, show prev q 7 21 = q 14 from rfl, hq141]; exact i72 t
             have he : 1 < d212 t := e247 (by linarith only [ha, hb]) (by linarith only [ha, hb])
             exact step_kill (hqnn 21) (hrec 21) hS he
          ·
           have hS : t * prev q 5 14 + prev q 7 14 = 0 := by rw [show prev q 5 14 = q 9 from rfl, hq90, show prev q 7 14 = q 7 from rfl, hq7p]; exact i5 t
           rcases free_split (hrec 14) hS with hq140 | hq141
           ·
            have hS : t * prev q 5 15 + prev q 7 15 = d229 t := by rw [show prev q 5 15 = q 10 from rfl, hq10p, show prev q 7 15 = q 8 from rfl, hq80]; exact i6 t
            have he : 0 < d229 t := e61 (by linarith only [ha, hb]) (by linarith only [ha, hb])
            have hq15p : q 15 = 1 - d229 t := step_pos (hqnn 15) (hrec 15) hS he
            have hS : t * prev q 5 20 + prev q 7 20 = d103 t := by rw [show prev q 5 20 = q 15 from rfl, hq15p, show prev q 7 20 = q 13 from rfl, hq131]; exact i128 t
            have he : 1 < d103 t := e45 (by linarith only [ha, hb]) (by linarith only [ha, hb])
            exact step_kill (hqnn 20) (hrec 20) hS he
           ·
            have hS : t * prev q 5 15 + prev q 7 15 = d229 t := by rw [show prev q 5 15 = q 10 from rfl, hq10p, show prev q 7 15 = q 8 from rfl, hq80]; exact i6 t
            have he : 0 < d229 t := e61 (by linarith only [ha, hb]) (by linarith only [ha, hb])
            have hq15p : q 15 = 1 - d229 t := step_pos (hqnn 15) (hrec 15) hS he
            have hS : t * prev q 5 20 + prev q 7 20 = d103 t := by rw [show prev q 5 20 = q 15 from rfl, hq15p, show prev q 7 20 = q 13 from rfl, hq131]; exact i128 t
            have he : 1 < d103 t := e45 (by linarith only [ha, hb]) (by linarith only [ha, hb])
            exact step_kill (hqnn 20) (hrec 20) hS he
         ·
          have hS : t * prev q 5 12 + prev q 7 12 = d131 t := by rw [show prev q 5 12 = q 7 from rfl, hq7p, show prev q 7 12 = q 5 from rfl, hq5p]; exact i4 t
          have he : 0 < d131 t := e147 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq12p : q 12 = 1 - d131 t := step_pos (hqnn 12) (hrec 12) hS he
          have hS : t * prev q 5 13 + prev q 7 13 = 0 := by rw [show prev q 5 13 = q 8 from rfl, hq80, show prev q 7 13 = q 6 from rfl, hq60]; exact i0 t
          rcases free_split (hrec 13) hS with hq130 | hq131
          ·
           have hS : t * prev q 5 14 + prev q 7 14 = 0 := by rw [show prev q 5 14 = q 9 from rfl, hq90, show prev q 7 14 = q 7 from rfl, hq7p]; exact i5 t
           rcases free_split (hrec 14) hS with hq140 | hq141
           ·
            have hS : t * prev q 5 15 + prev q 7 15 = d229 t := by rw [show prev q 5 15 = q 10 from rfl, hq10p, show prev q 7 15 = q 8 from rfl, hq80]; exact i6 t
            have he : 0 < d229 t := e61 (by linarith only [ha, hb]) (by linarith only [ha, hb])
            have hq15p : q 15 = 1 - d229 t := step_pos (hqnn 15) (hrec 15) hS he
            have hS : t * prev q 5 16 + prev q 7 16 = d211 t := by rw [show prev q 5 16 = q 11 from rfl, hq111, show prev q 7 16 = q 9 from rfl, hq90]; exact i1 t
            have he : 0 < d211 t := e217 (by linarith only [ha, hb]) (by linarith only [ha, hb])
            have hq16p : q 16 = 1 - d211 t := step_pos (hqnn 16) (hrec 16) hS he
            have hS : t * prev q 5 17 + prev q 7 17 = d159 t := by rw [show prev q 5 17 = q 12 from rfl, hq12p, show prev q 7 17 = q 10 from rfl, hq10p]; exact i7 t
            have he : 0 < d159 t := e17 (by linarith only [ha, hb]) (by linarith only [ha, hb])
            have hq17p : q 17 = 1 - d159 t := step_pos (hqnn 17) (hrec 17) hS he
            have hS : t * prev q 5 18 + prev q 7 18 = d129 t := by rw [show prev q 5 18 = q 13 from rfl, hq130, show prev q 7 18 = q 11 from rfl, hq111]; exact i2 t
            have he : 0 < d129 t := e218 (by linarith only [ha, hb]) (by linarith only [ha, hb])
            have hq18p : q 18 = 1 - d129 t := step_pos (hqnn 18) (hrec 18) hS he
            have hS : t * prev q 5 19 + prev q 7 19 = d211 t := by rw [show prev q 5 19 = q 14 from rfl, hq140, show prev q 7 19 = q 12 from rfl, hq12p]; exact i8 t
            have he : 0 < d211 t := e217 (by linarith only [ha, hb]) (by linarith only [ha, hb])
            have hq19p : q 19 = 1 - d211 t := step_pos (hqnn 19) (hrec 19) hS he
            have hS : t * prev q 5 20 + prev q 7 20 = d102 t := by rw [show prev q 5 20 = q 15 from rfl, hq15p, show prev q 7 20 = q 13 from rfl, hq130]; exact i9 t
            have he : 0 < d102 t := e249 (by linarith only [ha, hb]) (by linarith only [ha, hb])
            have hq20p : q 20 = 1 - d102 t := step_pos (hqnn 20) (hrec 20) hS he
            have hS : t * prev q 5 21 + prev q 7 21 = d94 t := by rw [show prev q 5 21 = q 16 from rfl, hq16p, show prev q 7 21 = q 14 from rfl, hq140]; exact i3 t
            have he : 0 < d94 t := e228 (by linarith only [ha, hb]) (by linarith only [ha, hb])
            have hq21p : q 21 = 1 - d94 t := step_pos (hqnn 21) (hrec 21) hS he
            have hS : t * prev q 5 22 + prev q 7 22 = d32 t := by rw [show prev q 5 22 = q 17 from rfl, hq17p, show prev q 7 22 = q 15 from rfl, hq15p]; exact i10 t
            have he : 0 < d32 t := e261 (by linarith only [ha, hb]) (by linarith only [ha, hb])
            have hq22p : q 22 = 1 - d32 t := step_pos (hqnn 22) (hrec 22) hS he
            have hS : t * prev q 5 23 + prev q 7 23 = d131 t := by rw [show prev q 5 23 = q 18 from rfl, hq18p, show prev q 7 23 = q 16 from rfl, hq16p]; exact i4 t
            have he : 0 < d131 t := e147 (by linarith only [ha, hb]) (by linarith only [ha, hb])
            have hq23p : q 23 = 1 - d131 t := step_pos (hqnn 23) (hrec 23) hS he
            have hS : t * prev q 5 24 + prev q 7 24 = d28 t := by rw [show prev q 5 24 = q 19 from rfl, hq19p, show prev q 7 24 = q 17 from rfl, hq17p]; exact i11 t
            have he : 0 < d28 t := e252 (by linarith only [ha, hb]) (by linarith only [ha, hb])
            have hq24p : q 24 = 1 - d28 t := step_pos (hqnn 24) (hrec 24) hS he
            have hS : t * prev q 5 25 + prev q 7 25 = d238 t := by rw [show prev q 5 25 = q 20 from rfl, hq20p, show prev q 7 25 = q 18 from rfl, hq18p]; exact i129 t
            have he : 0 < d238 t := e248 (by linarith only [ha, hb]) (by linarith only [ha, hb])
            have hq25p : q 25 = 1 - d238 t := step_pos (hqnn 25) (hrec 25) hS he
            have hS : t * prev q 5 26 + prev q 7 26 = d227 t := by rw [show prev q 5 26 = q 21 from rfl, hq21p, show prev q 7 26 = q 19 from rfl, hq19p]; exact i130 t
            have he : 0 < d227 t := e183 (by linarith only [ha, hb]) (by linarith only [ha, hb])
            have hq26p : q 26 = 1 - d227 t := step_pos (hqnn 26) (hrec 26) hS he
            have hS : t * prev q 5 27 + prev q 7 27 = d178 t := by rw [show prev q 5 27 = q 22 from rfl, hq22p, show prev q 7 27 = q 20 from rfl, hq20p]; exact i14 t
            have he : 0 < d178 t := e59 (by linarith only [ha, hb]) (by linarith only [ha, hb])
            have hq27p : q 27 = 1 - d178 t := step_pos (hqnn 27) (hrec 27) hS he
            have hS : t * prev q 5 28 + prev q 7 28 = d159 t := by rw [show prev q 5 28 = q 23 from rfl, hq23p, show prev q 7 28 = q 21 from rfl, hq21p]; exact i7 t
            have he : 0 < d159 t := e17 (by linarith only [ha, hb]) (by linarith only [ha, hb])
            have hq28p : q 28 = 1 - d159 t := step_pos (hqnn 28) (hrec 28) hS he
            have hS : t * prev q 5 29 + prev q 7 29 = d189 t := by rw [show prev q 5 29 = q 24 from rfl, hq24p, show prev q 7 29 = q 22 from rfl, hq22p]; exact i15 t
            have he : 0 < d189 t := e162 (by linarith only [ha, hb]) (by linarith only [ha, hb])
            have hq29p : q 29 = 1 - d189 t := step_pos (hqnn 29) (hrec 29) hS he
            have hS : t * prev q 5 30 + prev q 7 30 = d111 t := by rw [show prev q 5 30 = q 25 from rfl, hq25p, show prev q 7 30 = q 23 from rfl, hq23p]; exact i131 t
            have he : 0 < d111 t := e171 (by linarith only [ha, hb]) (by linarith only [ha, hb])
            have hq30p : q 30 = 1 - d111 t := step_pos (hqnn 30) (hrec 30) hS he
            have hS : t * prev q 5 31 + prev q 7 31 = d98 t := by rw [show prev q 5 31 = q 26 from rfl, hq26p, show prev q 7 31 = q 24 from rfl, hq24p]; exact i132 t
            have he : 0 < d98 t := e121 (by linarith only [ha, hb]) (by linarith only [ha, hb])
            have hq31p : q 31 = 1 - d98 t := step_pos (hqnn 31) (hrec 31) hS he
            have hS : t * prev q 5 32 + prev q 7 32 = d55 t := by rw [show prev q 5 32 = q 27 from rfl, hq27p, show prev q 7 32 = q 25 from rfl, hq25p]; exact i18 t
            have he : 0 < d55 t := e149 (by linarith only [ha, hb]) (by linarith only [ha, hb])
            have hq32p : q 32 = 1 - d55 t := step_pos (hqnn 32) (hrec 32) hS he
            have hS : t * prev q 5 33 + prev q 7 33 = d30 t := by rw [show prev q 5 33 = q 28 from rfl, hq28p, show prev q 7 33 = q 26 from rfl, hq26p]; exact i133 t
            have he : 0 < d30 t := e241 (by linarith only [ha, hb]) (by linarith only [ha, hb])
            have hq33p : q 33 = 1 - d30 t := step_pos (hqnn 33) (hrec 33) hS he
            have hS : t * prev q 5 34 + prev q 7 34 = d2 t := by rw [show prev q 5 34 = q 29 from rfl, hq29p, show prev q 7 34 = q 27 from rfl, hq27p]; exact i19 t
            have he : 0 < d2 t := e174 (by linarith only [ha, hb]) (by linarith only [ha, hb])
            have hq34p : q 34 = 1 - d2 t := step_pos (hqnn 34) (hrec 34) hS he
            have hS : t * prev q 5 35 + prev q 7 35 = d247 t := by rw [show prev q 5 35 = q 30 from rfl, hq30p, show prev q 7 35 = q 28 from rfl, hq28p]; exact i134 t
            have he : 0 < d247 t := e190 (by linarith only [ha, hb]) (by linarith only [ha, hb])
            have hq35p : q 35 = 1 - d247 t := step_pos (hqnn 35) (hrec 35) hS he
            have hS : t * prev q 5 40 + prev q 7 40 = d120 t := by rw [show prev q 5 40 = q 35 from rfl, hq35p, show prev q 7 40 = q 33 from rfl, hq33p]; exact i135 t
            have he : 1 < d120 t := e258 (by linarith only [ha, hb]) (by linarith only [ha, hb])
            exact step_kill (hqnn 40) (hrec 40) hS he
           ·
            have hS : t * prev q 5 15 + prev q 7 15 = d229 t := by rw [show prev q 5 15 = q 10 from rfl, hq10p, show prev q 7 15 = q 8 from rfl, hq80]; exact i6 t
            have he : 0 < d229 t := e61 (by linarith only [ha, hb]) (by linarith only [ha, hb])
            have hq15p : q 15 = 1 - d229 t := step_pos (hqnn 15) (hrec 15) hS he
            have hS : t * prev q 5 16 + prev q 7 16 = d211 t := by rw [show prev q 5 16 = q 11 from rfl, hq111, show prev q 7 16 = q 9 from rfl, hq90]; exact i1 t
            have he : 0 < d211 t := e217 (by linarith only [ha, hb]) (by linarith only [ha, hb])
            have hq16p : q 16 = 1 - d211 t := step_pos (hqnn 16) (hrec 16) hS he
            have hS : t * prev q 5 21 + prev q 7 21 = d95 t := by rw [show prev q 5 21 = q 16 from rfl, hq16p, show prev q 7 21 = q 14 from rfl, hq141]; exact i136 t
            have he : 1 < d95 t := e259 (by linarith only [ha, hb]) (by linarith only [ha, hb])
            exact step_kill (hqnn 21) (hrec 21) hS he
          ·
           have hS : t * prev q 5 18 + prev q 7 18 = d212 t := by rw [show prev q 5 18 = q 13 from rfl, hq131, show prev q 7 18 = q 11 from rfl, hq111]; exact i72 t
           have he : 1 < d212 t := e247 (by linarith only [ha, hb]) (by linarith only [ha, hb])
           exact step_kill (hqnn 18) (hrec 18) hS he
        ·
         have hS : t * prev q 5 10 + prev q 7 10 = d94 t := by rw [show prev q 5 10 = q 5 from rfl, hq5p, show prev q 7 10 = q 3 from rfl, hq30]; exact i3 t
         have he : 0 < d94 t := e228 (by linarith only [ha, hb]) (by linarith only [ha, hb])
         have hq10p : q 10 = 1 - d94 t := step_pos (hqnn 10) (hrec 10) hS he
         have hS : t * prev q 5 11 + prev q 7 11 = 0 := by rw [show prev q 5 11 = q 6 from rfl, hq60, show prev q 7 11 = q 4 from rfl, hq40]; exact i0 t
         rcases free_split (hrec 11) hS with hq110 | hq111
         ·
          have hS : t * prev q 5 12 + prev q 7 12 = d131 t := by rw [show prev q 5 12 = q 7 from rfl, hq7p, show prev q 7 12 = q 5 from rfl, hq5p]; exact i4 t
          have he : 0 < d131 t := e147 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq12p : q 12 = 1 - d131 t := step_pos (hqnn 12) (hrec 12) hS he
          have hS : t * prev q 5 13 + prev q 7 13 = 0 := by rw [show prev q 5 13 = q 8 from rfl, hq80, show prev q 7 13 = q 6 from rfl, hq60]; exact i0 t
          rcases free_split (hrec 13) hS with hq130 | hq131
          ·
           have hS : t * prev q 5 14 + prev q 7 14 = d211 t := by rw [show prev q 5 14 = q 9 from rfl, hq91, show prev q 7 14 = q 7 from rfl, hq7p]; exact i137 t
           have he : 0 < d211 t := e217 (by linarith only [ha, hb]) (by linarith only [ha, hb])
           have hq14p : q 14 = 1 - d211 t := step_pos (hqnn 14) (hrec 14) hS he
           have hS : t * prev q 5 15 + prev q 7 15 = d229 t := by rw [show prev q 5 15 = q 10 from rfl, hq10p, show prev q 7 15 = q 8 from rfl, hq80]; exact i6 t
           have he : 0 < d229 t := e61 (by linarith only [ha, hb]) (by linarith only [ha, hb])
           have hq15p : q 15 = 1 - d229 t := step_pos (hqnn 15) (hrec 15) hS he
           have hS : t * prev q 5 16 + prev q 7 16 = d129 t := by rw [show prev q 5 16 = q 11 from rfl, hq110, show prev q 7 16 = q 9 from rfl, hq91]; exact i2 t
           have he : 0 < d129 t := e218 (by linarith only [ha, hb]) (by linarith only [ha, hb])
           have hq16p : q 16 = 1 - d129 t := step_pos (hqnn 16) (hrec 16) hS he
           have hS : t * prev q 5 17 + prev q 7 17 = d159 t := by rw [show prev q 5 17 = q 12 from rfl, hq12p, show prev q 7 17 = q 10 from rfl, hq10p]; exact i7 t
           have he : 0 < d159 t := e17 (by linarith only [ha, hb]) (by linarith only [ha, hb])
           have hq17p : q 17 = 1 - d159 t := step_pos (hqnn 17) (hrec 17) hS he
           have hS : t * prev q 5 18 + prev q 7 18 = 0 := by rw [show prev q 5 18 = q 13 from rfl, hq130, show prev q 7 18 = q 11 from rfl, hq110]; exact i0 t
           rcases free_split (hrec 18) hS with hq180 | hq181
           ·
            have hS : t * prev q 5 19 + prev q 7 19 = d93 t := by rw [show prev q 5 19 = q 14 from rfl, hq14p, show prev q 7 19 = q 12 from rfl, hq12p]; exact i138 t
            have he : 0 < d93 t := e94 (by linarith only [ha, hb]) (by linarith only [ha, hb])
            have hq19p : q 19 = 1 - d93 t := step_pos (hqnn 19) (hrec 19) hS he
            have hS : t * prev q 5 20 + prev q 7 20 = d102 t := by rw [show prev q 5 20 = q 15 from rfl, hq15p, show prev q 7 20 = q 13 from rfl, hq130]; exact i9 t
            have he : 0 < d102 t := e249 (by linarith only [ha, hb]) (by linarith only [ha, hb])
            have hq20p : q 20 = 1 - d102 t := step_pos (hqnn 20) (hrec 20) hS he
            have hS : t * prev q 5 21 + prev q 7 21 = d131 t := by rw [show prev q 5 21 = q 16 from rfl, hq16p, show prev q 7 21 = q 14 from rfl, hq14p]; exact i4 t
            have he : 0 < d131 t := e147 (by linarith only [ha, hb]) (by linarith only [ha, hb])
            have hq21p : q 21 = 1 - d131 t := step_pos (hqnn 21) (hrec 21) hS he
            have hS : t * prev q 5 22 + prev q 7 22 = d32 t := by rw [show prev q 5 22 = q 17 from rfl, hq17p, show prev q 7 22 = q 15 from rfl, hq15p]; exact i10 t
            have he : 0 < d32 t := e261 (by linarith only [ha, hb]) (by linarith only [ha, hb])
            have hq22p : q 22 = 1 - d32 t := step_pos (hqnn 22) (hrec 22) hS he
            have hS : t * prev q 5 23 + prev q 7 23 = 0 := by rw [show prev q 5 23 = q 18 from rfl, hq180, show prev q 7 23 = q 16 from rfl, hq16p]; exact i5 t
            rcases free_split (hrec 23) hS with hq230 | hq231
            ·
             have hS : t * prev q 5 24 + prev q 7 24 = d226 t := by rw [show prev q 5 24 = q 19 from rfl, hq19p, show prev q 7 24 = q 17 from rfl, hq17p]; exact i139 t
             have he : 0 < d226 t := e108 (by linarith only [ha, hb]) (by linarith only [ha, hb])
             have hq24p : q 24 = 1 - d226 t := step_pos (hqnn 24) (hrec 24) hS he
             have hS : t * prev q 5 25 + prev q 7 25 = d238 t := by rw [show prev q 5 25 = q 20 from rfl, hq20p, show prev q 7 25 = q 18 from rfl, hq180]; exact i12 t
             have he : 0 < d238 t := e248 (by linarith only [ha, hb]) (by linarith only [ha, hb])
             have hq25p : q 25 = 1 - d238 t := step_pos (hqnn 25) (hrec 25) hS he
             have hS : t * prev q 5 26 + prev q 7 26 = d158 t := by rw [show prev q 5 26 = q 21 from rfl, hq21p, show prev q 7 26 = q 19 from rfl, hq19p]; exact i140 t
             have he : 0 < d158 t := e194 (by linarith only [ha, hb]) (by linarith only [ha, hb])
             have hq26p : q 26 = 1 - d158 t := step_pos (hqnn 26) (hrec 26) hS he
             have hS : t * prev q 5 27 + prev q 7 27 = d178 t := by rw [show prev q 5 27 = q 22 from rfl, hq22p, show prev q 7 27 = q 20 from rfl, hq20p]; exact i14 t
             have he : 0 < d178 t := e59 (by linarith only [ha, hb]) (by linarith only [ha, hb])
             have hq27p : q 27 = 1 - d178 t := step_pos (hqnn 27) (hrec 27) hS he
             have hS : t * prev q 5 28 + prev q 7 28 = d211 t := by rw [show prev q 5 28 = q 23 from rfl, hq230, show prev q 7 28 = q 21 from rfl, hq21p]; exact i8 t
             have he : 0 < d211 t := e217 (by linarith only [ha, hb]) (by linarith only [ha, hb])
             have hq28p : q 28 = 1 - d211 t := step_pos (hqnn 28) (hrec 28) hS he
             have hS : t * prev q 5 29 + prev q 7 29 = d97 t := by rw [show prev q 5 29 = q 24 from rfl, hq24p, show prev q 7 29 = q 22 from rfl, hq22p]; exact i141 t
             have he : 0 < d97 t := e120 (by linarith only [ha, hb]) (by linarith only [ha, hb])
             have hq29p : q 29 = 1 - d97 t := step_pos (hqnn 29) (hrec 29) hS he
             have hS : t * prev q 5 30 + prev q 7 30 = d112 t := by rw [show prev q 5 30 = q 25 from rfl, hq25p, show prev q 7 30 = q 23 from rfl, hq230]; exact i16 t
             have he : 0 < d112 t := e180 (by linarith only [ha, hb]) (by linarith only [ha, hb])
             have hq30p : q 30 = 1 - d112 t := step_pos (hqnn 30) (hrec 30) hS he
             have hS : t * prev q 5 31 + prev q 7 31 = d33 t := by rw [show prev q 5 31 = q 26 from rfl, hq26p, show prev q 7 31 = q 24 from rfl, hq24p]; exact i142 t
             have he : 0 < d33 t := e185 (by linarith only [ha, hb]) (by linarith only [ha, hb])
             have hq31p : q 31 = 1 - d33 t := step_pos (hqnn 31) (hrec 31) hS he
             have hS : t * prev q 5 32 + prev q 7 32 = d55 t := by rw [show prev q 5 32 = q 27 from rfl, hq27p, show prev q 7 32 = q 25 from rfl, hq25p]; exact i18 t
             have he : 0 < d55 t := e149 (by linarith only [ha, hb]) (by linarith only [ha, hb])
             have hq32p : q 32 = 1 - d55 t := step_pos (hqnn 32) (hrec 32) hS he
             have hS : t * prev q 5 33 + prev q 7 33 = d29 t := by rw [show prev q 5 33 = q 28 from rfl, hq28p, show prev q 7 33 = q 26 from rfl, hq26p]; exact i143 t
             have he : 0 < d29 t := e207 (by linarith only [ha, hb]) (by linarith only [ha, hb])
             have hq33p : q 33 = 1 - d29 t := step_pos (hqnn 33) (hrec 33) hS he
             have hS : t * prev q 5 34 + prev q 7 34 = d232 t := by rw [show prev q 5 34 = q 29 from rfl, hq29p, show prev q 7 34 = q 27 from rfl, hq27p]; exact i144 t
             have he : 0 < d232 t := e156 (by linarith only [ha, hb]) (by linarith only [ha, hb])
             have hq34p : q 34 = 1 - d232 t := step_pos (hqnn 34) (hrec 34) hS he
             have hS : t * prev q 5 35 + prev q 7 35 = d248 t := by rw [show prev q 5 35 = q 30 from rfl, hq30p, show prev q 7 35 = q 28 from rfl, hq28p]; exact i145 t
             have he : 0 < d248 t := e131 (by linarith only [ha, hb]) (by linarith only [ha, hb])
             have hq35p : q 35 = 1 - d248 t := step_pos (hqnn 35) (hrec 35) hS he
             have hS : t * prev q 5 36 + prev q 7 36 = d175 t := by rw [show prev q 5 36 = q 31 from rfl, hq31p, show prev q 7 36 = q 29 from rfl, hq29p]; exact i146 t
             have he : 0 < d175 t := e112 (by linarith only [ha, hb]) (by linarith only [ha, hb])
             have hq36p : q 36 = 1 - d175 t := step_pos (hqnn 36) (hrec 36) hS he
             have hS : t * prev q 5 37 + prev q 7 37 = d195 t := by rw [show prev q 5 37 = q 32 from rfl, hq32p, show prev q 7 37 = q 30 from rfl, hq30p]; exact i22 t
             have he : 0 < d195 t := e107 (by linarith only [ha, hb]) (by linarith only [ha, hb])
             have hq37p : q 37 = 1 - d195 t := step_pos (hqnn 37) (hrec 37) hS he
             have hS : t * prev q 5 38 + prev q 7 38 = d191 t := by rw [show prev q 5 38 = q 33 from rfl, hq33p, show prev q 7 38 = q 31 from rfl, hq31p]; exact i147 t
             have he : 0 < d191 t := e32 (by linarith only [ha, hb]) (by linarith only [ha, hb])
             have hq38p : q 38 = 1 - d191 t := step_pos (hqnn 38) (hrec 38) hS he
             have hS : t * prev q 5 39 + prev q 7 39 = d105 t := by rw [show prev q 5 39 = q 34 from rfl, hq34p, show prev q 7 39 = q 32 from rfl, hq32p]; exact i148 t
             have he : 0 < d105 t := e201 (by linarith only [ha, hb]) (by linarith only [ha, hb])
             have hq39p : q 39 = 1 - d105 t := step_pos (hqnn 39) (hrec 39) hS he
             have hS : t * prev q 5 40 + prev q 7 40 = d121 t := by rw [show prev q 5 40 = q 35 from rfl, hq35p, show prev q 7 40 = q 33 from rfl, hq33p]; exact i149 t
             have he : 0 < d121 t := e210 (by linarith only [ha, hb]) (by linarith only [ha, hb])
             have hq40p : q 40 = 1 - d121 t := step_pos (hqnn 40) (hrec 40) hS he
             have hS : t * prev q 5 41 + prev q 7 41 = d51 t := by rw [show prev q 5 41 = q 36 from rfl, hq36p, show prev q 7 41 = q 34 from rfl, hq34p]; exact i150 t
             have he : 0 < d51 t := e114 (by linarith only [ha, hb]) (by linarith only [ha, hb])
             have hq41p : q 41 = 1 - d51 t := step_pos (hqnn 41) (hrec 41) hS he
             have hS : t * prev q 5 42 + prev q 7 42 = d64 t := by rw [show prev q 5 42 = q 37 from rfl, hq37p, show prev q 7 42 = q 35 from rfl, hq35p]; exact i151 t
             have he : 0 < d64 t := e67 (by linarith only [ha, hb]) (by linarith only [ha, hb])
             have hq42p : q 42 = 1 - d64 t := step_pos (hqnn 42) (hrec 42) hS he
             have hS : t * prev q 5 43 + prev q 7 43 = d1 t := by rw [show prev q 5 43 = q 38 from rfl, hq38p, show prev q 7 43 = q 36 from rfl, hq36p]; exact i152 t
             have he : 0 < d1 t := e142 (by linarith only [ha, hb]) (by linarith only [ha, hb])
             have hq43p : q 43 = 1 - d1 t := step_pos (hqnn 43) (hrec 43) hS he
             have hS : t * prev q 5 44 + prev q 7 44 = d241 t := by rw [show prev q 5 44 = q 39 from rfl, hq39p, show prev q 7 44 = q 37 from rfl, hq37p]; exact i153 t
             have he : 0 < d241 t := e145 (by linarith only [ha, hb]) (by linarith only [ha, hb])
             have hq44p : q 44 = 1 - d241 t := step_pos (hqnn 44) (hrec 44) hS he
             have hS : t * prev q 5 49 + prev q 7 49 = d116 t := by rw [show prev q 5 49 = q 44 from rfl, hq44p, show prev q 7 49 = q 42 from rfl, hq42p]; exact i154 t
             have he : 1 < d116 t := e233 (by linarith only [ha, hb]) (by linarith only [ha, hb])
             exact step_kill (hqnn 49) (hrec 49) hS he
            ·
             have hS : t * prev q 5 24 + prev q 7 24 = d226 t := by rw [show prev q 5 24 = q 19 from rfl, hq19p, show prev q 7 24 = q 17 from rfl, hq17p]; exact i139 t
             have he : 0 < d226 t := e108 (by linarith only [ha, hb]) (by linarith only [ha, hb])
             have hq24p : q 24 = 1 - d226 t := step_pos (hqnn 24) (hrec 24) hS he
             have hS : t * prev q 5 25 + prev q 7 25 = d238 t := by rw [show prev q 5 25 = q 20 from rfl, hq20p, show prev q 7 25 = q 18 from rfl, hq180]; exact i12 t
             have he : 0 < d238 t := e248 (by linarith only [ha, hb]) (by linarith only [ha, hb])
             have hq25p : q 25 = 1 - d238 t := step_pos (hqnn 25) (hrec 25) hS he
             have hS : t * prev q 5 30 + prev q 7 30 = d113 t := by rw [show prev q 5 30 = q 25 from rfl, hq25p, show prev q 7 30 = q 23 from rfl, hq231]; exact i37 t
             have he : 1 < d113 t := e24 (by linarith only [ha, hb]) (by linarith only [ha, hb])
             exact step_kill (hqnn 30) (hrec 30) hS he
           ·
            have hS : t * prev q 5 19 + prev q 7 19 = d93 t := by rw [show prev q 5 19 = q 14 from rfl, hq14p, show prev q 7 19 = q 12 from rfl, hq12p]; exact i138 t
            have he : 0 < d93 t := e94 (by linarith only [ha, hb]) (by linarith only [ha, hb])
            have hq19p : q 19 = 1 - d93 t := step_pos (hqnn 19) (hrec 19) hS he
            have hS : t * prev q 5 20 + prev q 7 20 = d102 t := by rw [show prev q 5 20 = q 15 from rfl, hq15p, show prev q 7 20 = q 13 from rfl, hq130]; exact i9 t
            have he : 0 < d102 t := e249 (by linarith only [ha, hb]) (by linarith only [ha, hb])
            have hq20p : q 20 = 1 - d102 t := step_pos (hqnn 20) (hrec 20) hS he
            have hS : t * prev q 5 25 + prev q 7 25 = d239 t := by rw [show prev q 5 25 = q 20 from rfl, hq20p, show prev q 7 25 = q 18 from rfl, hq181]; exact i73 t
            have he : 1 < d239 t := e234 (by linarith only [ha, hb]) (by linarith only [ha, hb])
            exact step_kill (hqnn 25) (hrec 25) hS he
          ·
           have hS : t * prev q 5 14 + prev q 7 14 = d211 t := by rw [show prev q 5 14 = q 9 from rfl, hq91, show prev q 7 14 = q 7 from rfl, hq7p]; exact i137 t
           have he : 0 < d211 t := e217 (by linarith only [ha, hb]) (by linarith only [ha, hb])
           have hq14p : q 14 = 1 - d211 t := step_pos (hqnn 14) (hrec 14) hS he
           have hS : t * prev q 5 15 + prev q 7 15 = d229 t := by rw [show prev q 5 15 = q 10 from rfl, hq10p, show prev q 7 15 = q 8 from rfl, hq80]; exact i6 t
           have he : 0 < d229 t := e61 (by linarith only [ha, hb]) (by linarith only [ha, hb])
           have hq15p : q 15 = 1 - d229 t := step_pos (hqnn 15) (hrec 15) hS he
           have hS : t * prev q 5 20 + prev q 7 20 = d103 t := by rw [show prev q 5 20 = q 15 from rfl, hq15p, show prev q 7 20 = q 13 from rfl, hq131]; exact i128 t
           have he : 1 < d103 t := e45 (by linarith only [ha, hb]) (by linarith only [ha, hb])
           exact step_kill (hqnn 20) (hrec 20) hS he
         ·
          have hS : t * prev q 5 16 + prev q 7 16 = d212 t := by rw [show prev q 5 16 = q 11 from rfl, hq111, show prev q 7 16 = q 9 from rfl, hq91]; exact i72 t
          have he : 1 < d212 t := e247 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          exact step_kill (hqnn 16) (hrec 16) hS he
       ·
        have hS : t * prev q 5 9 + prev q 7 9 = 0 := by rw [show prev q 5 9 = q 4 from rfl, hq40, show prev q 7 9 = q 2 from rfl, hq20]; exact i0 t
        rcases free_split (hrec 9) hS with hq90 | hq91
        ·
         have hS : t * prev q 5 10 + prev q 7 10 = d94 t := by rw [show prev q 5 10 = q 5 from rfl, hq5p, show prev q 7 10 = q 3 from rfl, hq30]; exact i3 t
         have he : 0 < d94 t := e228 (by linarith only [ha, hb]) (by linarith only [ha, hb])
         have hq10p : q 10 = 1 - d94 t := step_pos (hqnn 10) (hrec 10) hS he
         have hS : t * prev q 5 15 + prev q 7 15 = d230 t := by rw [show prev q 5 15 = q 10 from rfl, hq10p, show prev q 7 15 = q 8 from rfl, hq81]; exact i155 t
         have he : 1 < d230 t := e6 (by linarith only [ha, hb]) (by linarith only [ha, hb])
         exact step_kill (hqnn 15) (hrec 15) hS he
        ·
         have hS : t * prev q 5 10 + prev q 7 10 = d94 t := by rw [show prev q 5 10 = q 5 from rfl, hq5p, show prev q 7 10 = q 3 from rfl, hq30]; exact i3 t
         have he : 0 < d94 t := e228 (by linarith only [ha, hb]) (by linarith only [ha, hb])
         have hq10p : q 10 = 1 - d94 t := step_pos (hqnn 10) (hrec 10) hS he
         have hS : t * prev q 5 15 + prev q 7 15 = d230 t := by rw [show prev q 5 15 = q 10 from rfl, hq10p, show prev q 7 15 = q 8 from rfl, hq81]; exact i155 t
         have he : 1 < d230 t := e6 (by linarith only [ha, hb]) (by linarith only [ha, hb])
         exact step_kill (hqnn 15) (hrec 15) hS he
      ·
       have hS : t * prev q 5 7 + prev q 7 7 = d129 t := by rw [show prev q 5 7 = q 2 from rfl, hq20, show prev q 7 7 = q 0 from rfl, hq0]; exact i2 t
       have he : 0 < d129 t := e218 (by linarith only [ha, hb]) (by linarith only [ha, hb])
       have hq7p : q 7 = 1 - d129 t := step_pos (hqnn 7) (hrec 7) hS he
       have hS : t * prev q 5 8 + prev q 7 8 = 0 := by rw [show prev q 5 8 = q 3 from rfl, hq30, show prev q 7 8 = q 1 from rfl, hq10]; exact i0 t
       rcases free_split (hrec 8) hS with hq80 | hq81
       ·
        have hS : t * prev q 5 9 + prev q 7 9 = 0 := by rw [show prev q 5 9 = q 4 from rfl, hq40, show prev q 7 9 = q 2 from rfl, hq20]; exact i0 t
        rcases free_split (hrec 9) hS with hq90 | hq91
        ·
         have hS : t * prev q 5 10 + prev q 7 10 = d94 t := by rw [show prev q 5 10 = q 5 from rfl, hq5p, show prev q 7 10 = q 3 from rfl, hq30]; exact i3 t
         have he : 0 < d94 t := e228 (by linarith only [ha, hb]) (by linarith only [ha, hb])
         have hq10p : q 10 = 1 - d94 t := step_pos (hqnn 10) (hrec 10) hS he
         have hS : t * prev q 5 11 + prev q 7 11 = d211 t := by rw [show prev q 5 11 = q 6 from rfl, hq61, show prev q 7 11 = q 4 from rfl, hq40]; exact i1 t
         have he : 0 < d211 t := e217 (by linarith only [ha, hb]) (by linarith only [ha, hb])
         have hq11p : q 11 = 1 - d211 t := step_pos (hqnn 11) (hrec 11) hS he
         have hS : t * prev q 5 12 + prev q 7 12 = d131 t := by rw [show prev q 5 12 = q 7 from rfl, hq7p, show prev q 7 12 = q 5 from rfl, hq5p]; exact i4 t
         have he : 0 < d131 t := e147 (by linarith only [ha, hb]) (by linarith only [ha, hb])
         have hq12p : q 12 = 1 - d131 t := step_pos (hqnn 12) (hrec 12) hS he
         have hS : t * prev q 5 13 + prev q 7 13 = d129 t := by rw [show prev q 5 13 = q 8 from rfl, hq80, show prev q 7 13 = q 6 from rfl, hq61]; exact i2 t
         have he : 0 < d129 t := e218 (by linarith only [ha, hb]) (by linarith only [ha, hb])
         have hq13p : q 13 = 1 - d129 t := step_pos (hqnn 13) (hrec 13) hS he
         have hS : t * prev q 5 14 + prev q 7 14 = 0 := by rw [show prev q 5 14 = q 9 from rfl, hq90, show prev q 7 14 = q 7 from rfl, hq7p]; exact i5 t
         rcases free_split (hrec 14) hS with hq140 | hq141
         ·
          have hS : t * prev q 5 15 + prev q 7 15 = d229 t := by rw [show prev q 5 15 = q 10 from rfl, hq10p, show prev q 7 15 = q 8 from rfl, hq80]; exact i6 t
          have he : 0 < d229 t := e61 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq15p : q 15 = 1 - d229 t := step_pos (hqnn 15) (hrec 15) hS he
          have hS : t * prev q 5 16 + prev q 7 16 = d94 t := by rw [show prev q 5 16 = q 11 from rfl, hq11p, show prev q 7 16 = q 9 from rfl, hq90]; exact i3 t
          have he : 0 < d94 t := e228 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq16p : q 16 = 1 - d94 t := step_pos (hqnn 16) (hrec 16) hS he
          have hS : t * prev q 5 17 + prev q 7 17 = d159 t := by rw [show prev q 5 17 = q 12 from rfl, hq12p, show prev q 7 17 = q 10 from rfl, hq10p]; exact i7 t
          have he : 0 < d159 t := e17 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq17p : q 17 = 1 - d159 t := step_pos (hqnn 17) (hrec 17) hS he
          have hS : t * prev q 5 18 + prev q 7 18 = d131 t := by rw [show prev q 5 18 = q 13 from rfl, hq13p, show prev q 7 18 = q 11 from rfl, hq11p]; exact i4 t
          have he : 0 < d131 t := e147 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq18p : q 18 = 1 - d131 t := step_pos (hqnn 18) (hrec 18) hS he
          have hS : t * prev q 5 19 + prev q 7 19 = d211 t := by rw [show prev q 5 19 = q 14 from rfl, hq140, show prev q 7 19 = q 12 from rfl, hq12p]; exact i8 t
          have he : 0 < d211 t := e217 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq19p : q 19 = 1 - d211 t := step_pos (hqnn 19) (hrec 19) hS he
          have hS : t * prev q 5 20 + prev q 7 20 = d102 t := by rw [show prev q 5 20 = q 15 from rfl, hq15p, show prev q 7 20 = q 13 from rfl, hq13p]; exact i156 t
          have he : 0 < d102 t := e249 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq20p : q 20 = 1 - d102 t := step_pos (hqnn 20) (hrec 20) hS he
          have hS : t * prev q 5 21 + prev q 7 21 = d229 t := by rw [show prev q 5 21 = q 16 from rfl, hq16p, show prev q 7 21 = q 14 from rfl, hq140]; exact i6 t
          have he : 0 < d229 t := e61 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq21p : q 21 = 1 - d229 t := step_pos (hqnn 21) (hrec 21) hS he
          have hS : t * prev q 5 22 + prev q 7 22 = d32 t := by rw [show prev q 5 22 = q 17 from rfl, hq17p, show prev q 7 22 = q 15 from rfl, hq15p]; exact i10 t
          have he : 0 < d32 t := e261 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq22p : q 22 = 1 - d32 t := step_pos (hqnn 22) (hrec 22) hS he
          have hS : t * prev q 5 23 + prev q 7 23 = d159 t := by rw [show prev q 5 23 = q 18 from rfl, hq18p, show prev q 7 23 = q 16 from rfl, hq16p]; exact i7 t
          have he : 0 < d159 t := e17 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq23p : q 23 = 1 - d159 t := step_pos (hqnn 23) (hrec 23) hS he
          have hS : t * prev q 5 24 + prev q 7 24 = d28 t := by rw [show prev q 5 24 = q 19 from rfl, hq19p, show prev q 7 24 = q 17 from rfl, hq17p]; exact i11 t
          have he : 0 < d28 t := e252 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq24p : q 24 = 1 - d28 t := step_pos (hqnn 24) (hrec 24) hS he
          have hS : t * prev q 5 25 + prev q 7 25 = d237 t := by rw [show prev q 5 25 = q 20 from rfl, hq20p, show prev q 7 25 = q 18 from rfl, hq18p]; exact i157 t
          have he : 0 < d237 t := e257 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq25p : q 25 = 1 - d237 t := step_pos (hqnn 25) (hrec 25) hS he
          have hS : t * prev q 5 26 + prev q 7 26 = d100 t := by rw [show prev q 5 26 = q 21 from rfl, hq21p, show prev q 7 26 = q 19 from rfl, hq19p]; exact i158 t
          have he : 0 < d100 t := e109 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq26p : q 26 = 1 - d100 t := step_pos (hqnn 26) (hrec 26) hS he
          have hS : t * prev q 5 27 + prev q 7 27 = d178 t := by rw [show prev q 5 27 = q 22 from rfl, hq22p, show prev q 7 27 = q 20 from rfl, hq20p]; exact i14 t
          have he : 0 < d178 t := e59 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq27p : q 27 = 1 - d178 t := step_pos (hqnn 27) (hrec 27) hS he
          have hS : t * prev q 5 28 + prev q 7 28 = d32 t := by rw [show prev q 5 28 = q 23 from rfl, hq23p, show prev q 7 28 = q 21 from rfl, hq21p]; exact i10 t
          have he : 0 < d32 t := e261 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq28p : q 28 = 1 - d32 t := step_pos (hqnn 28) (hrec 28) hS he
          have hS : t * prev q 5 29 + prev q 7 29 = d189 t := by rw [show prev q 5 29 = q 24 from rfl, hq24p, show prev q 7 29 = q 22 from rfl, hq22p]; exact i15 t
          have he : 0 < d189 t := e162 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq29p : q 29 = 1 - d189 t := step_pos (hqnn 29) (hrec 29) hS he
          have hS : t * prev q 5 30 + prev q 7 30 = d109 t := by rw [show prev q 5 30 = q 25 from rfl, hq25p, show prev q 7 30 = q 23 from rfl, hq23p]; exact i159 t
          have he : 0 < d109 t := e7 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq30p : q 30 = 1 - d109 t := step_pos (hqnn 30) (hrec 30) hS he
          have hS : t * prev q 5 31 + prev q 7 31 = d234 t := by rw [show prev q 5 31 = q 26 from rfl, hq26p, show prev q 7 31 = q 24 from rfl, hq24p]; exact i160 t
          have he : 0 < d234 t := e179 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq31p : q 31 = 1 - d234 t := step_pos (hqnn 31) (hrec 31) hS he
          have hS : t * prev q 5 32 + prev q 7 32 = d54 t := by rw [show prev q 5 32 = q 27 from rfl, hq27p, show prev q 7 32 = q 25 from rfl, hq25p]; exact i161 t
          have he : 0 < d54 t := e188 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq32p : q 32 = 1 - d54 t := step_pos (hqnn 32) (hrec 32) hS he
          have hS : t * prev q 5 33 + prev q 7 33 = d176 t := by rw [show prev q 5 33 = q 28 from rfl, hq28p, show prev q 7 33 = q 26 from rfl, hq26p]; exact i162 t
          have he : 0 < d176 t := e35 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq33p : q 33 = 1 - d176 t := step_pos (hqnn 33) (hrec 33) hS he
          have hS : t * prev q 5 34 + prev q 7 34 = d2 t := by rw [show prev q 5 34 = q 29 from rfl, hq29p, show prev q 7 34 = q 27 from rfl, hq27p]; exact i19 t
          have he : 0 < d2 t := e174 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq34p : q 34 = 1 - d2 t := step_pos (hqnn 34) (hrec 34) hS he
          have hS : t * prev q 5 35 + prev q 7 35 = d245 t := by rw [show prev q 5 35 = q 30 from rfl, hq30p, show prev q 7 35 = q 28 from rfl, hq28p]; exact i163 t
          have he : 0 < d245 t := e170 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq35p : q 35 = 1 - d245 t := step_pos (hqnn 35) (hrec 35) hS he
          have hS : t * prev q 5 40 + prev q 7 40 = d119 t := by rw [show prev q 5 40 = q 35 from rfl, hq35p, show prev q 7 40 = q 33 from rfl, hq33p]; exact i164 t
          have he : 1 < d119 t := e203 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          exact step_kill (hqnn 40) (hrec 40) hS he
         ·
          have hS : t * prev q 5 15 + prev q 7 15 = d229 t := by rw [show prev q 5 15 = q 10 from rfl, hq10p, show prev q 7 15 = q 8 from rfl, hq80]; exact i6 t
          have he : 0 < d229 t := e61 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq15p : q 15 = 1 - d229 t := step_pos (hqnn 15) (hrec 15) hS he
          have hS : t * prev q 5 16 + prev q 7 16 = d94 t := by rw [show prev q 5 16 = q 11 from rfl, hq11p, show prev q 7 16 = q 9 from rfl, hq90]; exact i3 t
          have he : 0 < d94 t := e228 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq16p : q 16 = 1 - d94 t := step_pos (hqnn 16) (hrec 16) hS he
          have hS : t * prev q 5 21 + prev q 7 21 = d230 t := by rw [show prev q 5 21 = q 16 from rfl, hq16p, show prev q 7 21 = q 14 from rfl, hq141]; exact i155 t
          have he : 1 < d230 t := e6 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          exact step_kill (hqnn 21) (hrec 21) hS he
        ·
         have hS : t * prev q 5 10 + prev q 7 10 = d94 t := by rw [show prev q 5 10 = q 5 from rfl, hq5p, show prev q 7 10 = q 3 from rfl, hq30]; exact i3 t
         have he : 0 < d94 t := e228 (by linarith only [ha, hb]) (by linarith only [ha, hb])
         have hq10p : q 10 = 1 - d94 t := step_pos (hqnn 10) (hrec 10) hS he
         have hS : t * prev q 5 11 + prev q 7 11 = d211 t := by rw [show prev q 5 11 = q 6 from rfl, hq61, show prev q 7 11 = q 4 from rfl, hq40]; exact i1 t
         have he : 0 < d211 t := e217 (by linarith only [ha, hb]) (by linarith only [ha, hb])
         have hq11p : q 11 = 1 - d211 t := step_pos (hqnn 11) (hrec 11) hS he
         have hS : t * prev q 5 16 + prev q 7 16 = d95 t := by rw [show prev q 5 16 = q 11 from rfl, hq11p, show prev q 7 16 = q 9 from rfl, hq91]; exact i136 t
         have he : 1 < d95 t := e259 (by linarith only [ha, hb]) (by linarith only [ha, hb])
         exact step_kill (hqnn 16) (hrec 16) hS he
       ·
        have hS : t * prev q 5 13 + prev q 7 13 = d212 t := by rw [show prev q 5 13 = q 8 from rfl, hq81, show prev q 7 13 = q 6 from rfl, hq61]; exact i72 t
        have he : 1 < d212 t := e247 (by linarith only [ha, hb]) (by linarith only [ha, hb])
        exact step_kill (hqnn 13) (hrec 13) hS he
     ·
      have hS : t * prev q 5 5 + prev q 7 5 = d211 t := by rw [show prev q 5 5 = q 0 from rfl, hq0, show prev q 7 5 = (0:ℝ) from rfl]; exact i1 t
      have he : 0 < d211 t := e217 (by linarith only [ha, hb]) (by linarith only [ha, hb])
      have hq5p : q 5 = 1 - d211 t := step_pos (hqnn 5) (hrec 5) hS he
      have hS : t * prev q 5 6 + prev q 7 6 = 0 := by rw [show prev q 5 6 = q 1 from rfl, hq10, show prev q 7 6 = (0:ℝ) from rfl]; exact i0 t
      rcases free_split (hrec 6) hS with hq60 | hq61
      ·
       have hS : t * prev q 5 7 + prev q 7 7 = d129 t := by rw [show prev q 5 7 = q 2 from rfl, hq20, show prev q 7 7 = q 0 from rfl, hq0]; exact i2 t
       have he : 0 < d129 t := e218 (by linarith only [ha, hb]) (by linarith only [ha, hb])
       have hq7p : q 7 = 1 - d129 t := step_pos (hqnn 7) (hrec 7) hS he
       have hS : t * prev q 5 8 + prev q 7 8 = 0 := by rw [show prev q 5 8 = q 3 from rfl, hq30, show prev q 7 8 = q 1 from rfl, hq10]; exact i0 t
       rcases free_split (hrec 8) hS with hq80 | hq81
       ·
        have hS : t * prev q 5 9 + prev q 7 9 = d211 t := by rw [show prev q 5 9 = q 4 from rfl, hq41, show prev q 7 9 = q 2 from rfl, hq20]; exact i1 t
        have he : 0 < d211 t := e217 (by linarith only [ha, hb]) (by linarith only [ha, hb])
        have hq9p : q 9 = 1 - d211 t := step_pos (hqnn 9) (hrec 9) hS he
        have hS : t * prev q 5 10 + prev q 7 10 = d94 t := by rw [show prev q 5 10 = q 5 from rfl, hq5p, show prev q 7 10 = q 3 from rfl, hq30]; exact i3 t
        have he : 0 < d94 t := e228 (by linarith only [ha, hb]) (by linarith only [ha, hb])
        have hq10p : q 10 = 1 - d94 t := step_pos (hqnn 10) (hrec 10) hS he
        have hS : t * prev q 5 11 + prev q 7 11 = d129 t := by rw [show prev q 5 11 = q 6 from rfl, hq60, show prev q 7 11 = q 4 from rfl, hq41]; exact i2 t
        have he : 0 < d129 t := e218 (by linarith only [ha, hb]) (by linarith only [ha, hb])
        have hq11p : q 11 = 1 - d129 t := step_pos (hqnn 11) (hrec 11) hS he
        have hS : t * prev q 5 12 + prev q 7 12 = d131 t := by rw [show prev q 5 12 = q 7 from rfl, hq7p, show prev q 7 12 = q 5 from rfl, hq5p]; exact i4 t
        have he : 0 < d131 t := e147 (by linarith only [ha, hb]) (by linarith only [ha, hb])
        have hq12p : q 12 = 1 - d131 t := step_pos (hqnn 12) (hrec 12) hS he
        have hS : t * prev q 5 13 + prev q 7 13 = 0 := by rw [show prev q 5 13 = q 8 from rfl, hq80, show prev q 7 13 = q 6 from rfl, hq60]; exact i0 t
        rcases free_split (hrec 13) hS with hq130 | hq131
        ·
         have hS : t * prev q 5 14 + prev q 7 14 = d94 t := by rw [show prev q 5 14 = q 9 from rfl, hq9p, show prev q 7 14 = q 7 from rfl, hq7p]; exact i165 t
         have he : 0 < d94 t := e228 (by linarith only [ha, hb]) (by linarith only [ha, hb])
         have hq14p : q 14 = 1 - d94 t := step_pos (hqnn 14) (hrec 14) hS he
         have hS : t * prev q 5 15 + prev q 7 15 = d229 t := by rw [show prev q 5 15 = q 10 from rfl, hq10p, show prev q 7 15 = q 8 from rfl, hq80]; exact i6 t
         have he : 0 < d229 t := e61 (by linarith only [ha, hb]) (by linarith only [ha, hb])
         have hq15p : q 15 = 1 - d229 t := step_pos (hqnn 15) (hrec 15) hS he
         have hS : t * prev q 5 16 + prev q 7 16 = d131 t := by rw [show prev q 5 16 = q 11 from rfl, hq11p, show prev q 7 16 = q 9 from rfl, hq9p]; exact i4 t
         have he : 0 < d131 t := e147 (by linarith only [ha, hb]) (by linarith only [ha, hb])
         have hq16p : q 16 = 1 - d131 t := step_pos (hqnn 16) (hrec 16) hS he
         have hS : t * prev q 5 17 + prev q 7 17 = d159 t := by rw [show prev q 5 17 = q 12 from rfl, hq12p, show prev q 7 17 = q 10 from rfl, hq10p]; exact i7 t
         have he : 0 < d159 t := e17 (by linarith only [ha, hb]) (by linarith only [ha, hb])
         have hq17p : q 17 = 1 - d159 t := step_pos (hqnn 17) (hrec 17) hS he
         have hS : t * prev q 5 18 + prev q 7 18 = 0 := by rw [show prev q 5 18 = q 13 from rfl, hq130, show prev q 7 18 = q 11 from rfl, hq11p]; exact i5 t
         rcases free_split (hrec 18) hS with hq180 | hq181
         ·
          have hS : t * prev q 5 19 + prev q 7 19 = d228 t := by rw [show prev q 5 19 = q 14 from rfl, hq14p, show prev q 7 19 = q 12 from rfl, hq12p]; exact i166 t
          have he : 0 < d228 t := e110 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq19p : q 19 = 1 - d228 t := step_pos (hqnn 19) (hrec 19) hS he
          have hS : t * prev q 5 20 + prev q 7 20 = d102 t := by rw [show prev q 5 20 = q 15 from rfl, hq15p, show prev q 7 20 = q 13 from rfl, hq130]; exact i9 t
          have he : 0 < d102 t := e249 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq20p : q 20 = 1 - d102 t := step_pos (hqnn 20) (hrec 20) hS he
          have hS : t * prev q 5 21 + prev q 7 21 = d159 t := by rw [show prev q 5 21 = q 16 from rfl, hq16p, show prev q 7 21 = q 14 from rfl, hq14p]; exact i7 t
          have he : 0 < d159 t := e17 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq21p : q 21 = 1 - d159 t := step_pos (hqnn 21) (hrec 21) hS he
          have hS : t * prev q 5 22 + prev q 7 22 = d32 t := by rw [show prev q 5 22 = q 17 from rfl, hq17p, show prev q 7 22 = q 15 from rfl, hq15p]; exact i10 t
          have he : 0 < d32 t := e261 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq22p : q 22 = 1 - d32 t := step_pos (hqnn 22) (hrec 22) hS he
          have hS : t * prev q 5 23 + prev q 7 23 = d211 t := by rw [show prev q 5 23 = q 18 from rfl, hq180, show prev q 7 23 = q 16 from rfl, hq16p]; exact i8 t
          have he : 0 < d211 t := e217 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq23p : q 23 = 1 - d211 t := step_pos (hqnn 23) (hrec 23) hS he
          have hS : t * prev q 5 24 + prev q 7 24 = d99 t := by rw [show prev q 5 24 = q 19 from rfl, hq19p, show prev q 7 24 = q 17 from rfl, hq17p]; exact i167 t
          have he : 0 < d99 t := e90 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq24p : q 24 = 1 - d99 t := step_pos (hqnn 24) (hrec 24) hS he
          have hS : t * prev q 5 25 + prev q 7 25 = d238 t := by rw [show prev q 5 25 = q 20 from rfl, hq20p, show prev q 7 25 = q 18 from rfl, hq180]; exact i12 t
          have he : 0 < d238 t := e248 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq25p : q 25 = 1 - d238 t := step_pos (hqnn 25) (hrec 25) hS he
          have hS : t * prev q 5 26 + prev q 7 26 = d31 t := by rw [show prev q 5 26 = q 21 from rfl, hq21p, show prev q 7 26 = q 19 from rfl, hq19p]; exact i168 t
          have he : 0 < d31 t := e115 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq26p : q 26 = 1 - d31 t := step_pos (hqnn 26) (hrec 26) hS he
          have hS : t * prev q 5 27 + prev q 7 27 = d178 t := by rw [show prev q 5 27 = q 22 from rfl, hq22p, show prev q 7 27 = q 20 from rfl, hq20p]; exact i14 t
          have he : 0 < d178 t := e59 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq27p : q 27 = 1 - d178 t := step_pos (hqnn 27) (hrec 27) hS he
          have hS : t * prev q 5 28 + prev q 7 28 = d28 t := by rw [show prev q 5 28 = q 23 from rfl, hq23p, show prev q 7 28 = q 21 from rfl, hq21p]; exact i11 t
          have he : 0 < d28 t := e252 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq28p : q 28 = 1 - d28 t := step_pos (hqnn 28) (hrec 28) hS he
          have hS : t * prev q 5 29 + prev q 7 29 = d233 t := by rw [show prev q 5 29 = q 24 from rfl, hq24p, show prev q 7 29 = q 22 from rfl, hq22p]; exact i169 t
          have he : 0 < d233 t := e139 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq29p : q 29 = 1 - d233 t := step_pos (hqnn 29) (hrec 29) hS he
          have hS : t * prev q 5 30 + prev q 7 30 = d110 t := by rw [show prev q 5 30 = q 25 from rfl, hq25p, show prev q 7 30 = q 23 from rfl, hq23p]; exact i170 t
          have he : 0 < d110 t := e69 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq30p : q 30 = 1 - d110 t := step_pos (hqnn 30) (hrec 30) hS he
          have hS : t * prev q 5 31 + prev q 7 31 = d179 t := by rw [show prev q 5 31 = q 26 from rfl, hq26p, show prev q 7 31 = q 24 from rfl, hq24p]; exact i171 t
          have he : 0 < d179 t := e105 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq31p : q 31 = 1 - d179 t := step_pos (hqnn 31) (hrec 31) hS he
          have hS : t * prev q 5 32 + prev q 7 32 = d55 t := by rw [show prev q 5 32 = q 27 from rfl, hq27p, show prev q 7 32 = q 25 from rfl, hq25p]; exact i18 t
          have he : 0 < d55 t := e149 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq32p : q 32 = 1 - d55 t := step_pos (hqnn 32) (hrec 32) hS he
          have hS : t * prev q 5 33 + prev q 7 33 = d190 t := by rw [show prev q 5 33 = q 28 from rfl, hq28p, show prev q 7 33 = q 26 from rfl, hq26p]; exact i172 t
          have he : 0 < d190 t := e118 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq33p : q 33 = 1 - d190 t := step_pos (hqnn 33) (hrec 33) hS he
          have hS : t * prev q 5 34 + prev q 7 34 = d106 t := by rw [show prev q 5 34 = q 29 from rfl, hq29p, show prev q 7 34 = q 27 from rfl, hq27p]; exact i173 t
          have he : 0 < d106 t := e26 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq34p : q 34 = 1 - d106 t := step_pos (hqnn 34) (hrec 34) hS he
          have hS : t * prev q 5 35 + prev q 7 35 = d246 t := by rw [show prev q 5 35 = q 30 from rfl, hq30p, show prev q 7 35 = q 28 from rfl, hq28p]; exact i174 t
          have he : 0 < d246 t := e177 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq35p : q 35 = 1 - d246 t := step_pos (hqnn 35) (hrec 35) hS he
          have hS : t * prev q 5 36 + prev q 7 36 = d52 t := by rw [show prev q 5 36 = q 31 from rfl, hq31p, show prev q 7 36 = q 29 from rfl, hq29p]; exact i175 t
          have he : 0 < d52 t := e133 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq36p : q 36 = 1 - d52 t := step_pos (hqnn 36) (hrec 36) hS he
          have hS : t * prev q 5 37 + prev q 7 37 = d194 t := by rw [show prev q 5 37 = q 32 from rfl, hq32p, show prev q 7 37 = q 30 from rfl, hq30p]; exact i176 t
          have he : 0 < d194 t := e230 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq37p : q 37 = 1 - d194 t := step_pos (hqnn 37) (hrec 37) hS he
          have hS : t * prev q 5 38 + prev q 7 38 = d4 t := by rw [show prev q 5 38 = q 33 from rfl, hq33p, show prev q 7 38 = q 31 from rfl, hq31p]; exact i177 t
          have he : 0 < d4 t := e137 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq38p : q 38 = 1 - d4 t := step_pos (hqnn 38) (hrec 38) hS he
          have hS : t * prev q 5 39 + prev q 7 39 = d242 t := by rw [show prev q 5 39 = q 34 from rfl, hq34p, show prev q 7 39 = q 32 from rfl, hq32p]; exact i178 t
          have he : 0 < d242 t := e66 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq39p : q 39 = 1 - d242 t := step_pos (hqnn 39) (hrec 39) hS he
          have hS : t * prev q 5 44 + prev q 7 44 = d117 t := by rw [show prev q 5 44 = q 39 from rfl, hq39p, show prev q 7 44 = q 37 from rfl, hq37p]; exact i179 t
          have he : 1 < d117 t := e56 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          exact step_kill (hqnn 44) (hrec 44) hS he
         ·
          have hS : t * prev q 5 19 + prev q 7 19 = d228 t := by rw [show prev q 5 19 = q 14 from rfl, hq14p, show prev q 7 19 = q 12 from rfl, hq12p]; exact i166 t
          have he : 0 < d228 t := e110 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq19p : q 19 = 1 - d228 t := step_pos (hqnn 19) (hrec 19) hS he
          have hS : t * prev q 5 20 + prev q 7 20 = d102 t := by rw [show prev q 5 20 = q 15 from rfl, hq15p, show prev q 7 20 = q 13 from rfl, hq130]; exact i9 t
          have he : 0 < d102 t := e249 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          have hq20p : q 20 = 1 - d102 t := step_pos (hqnn 20) (hrec 20) hS he
          have hS : t * prev q 5 25 + prev q 7 25 = d239 t := by rw [show prev q 5 25 = q 20 from rfl, hq20p, show prev q 7 25 = q 18 from rfl, hq181]; exact i73 t
          have he : 1 < d239 t := e234 (by linarith only [ha, hb]) (by linarith only [ha, hb])
          exact step_kill (hqnn 25) (hrec 25) hS he
        ·
         have hS : t * prev q 5 14 + prev q 7 14 = d94 t := by rw [show prev q 5 14 = q 9 from rfl, hq9p, show prev q 7 14 = q 7 from rfl, hq7p]; exact i165 t
         have he : 0 < d94 t := e228 (by linarith only [ha, hb]) (by linarith only [ha, hb])
         have hq14p : q 14 = 1 - d94 t := step_pos (hqnn 14) (hrec 14) hS he
         have hS : t * prev q 5 15 + prev q 7 15 = d229 t := by rw [show prev q 5 15 = q 10 from rfl, hq10p, show prev q 7 15 = q 8 from rfl, hq80]; exact i6 t
         have he : 0 < d229 t := e61 (by linarith only [ha, hb]) (by linarith only [ha, hb])
         have hq15p : q 15 = 1 - d229 t := step_pos (hqnn 15) (hrec 15) hS he
         have hS : t * prev q 5 20 + prev q 7 20 = d103 t := by rw [show prev q 5 20 = q 15 from rfl, hq15p, show prev q 7 20 = q 13 from rfl, hq131]; exact i128 t
         have he : 1 < d103 t := e45 (by linarith only [ha, hb]) (by linarith only [ha, hb])
         exact step_kill (hqnn 20) (hrec 20) hS he
       ·
        have hS : t * prev q 5 9 + prev q 7 9 = d211 t := by rw [show prev q 5 9 = q 4 from rfl, hq41, show prev q 7 9 = q 2 from rfl, hq20]; exact i1 t
        have he : 0 < d211 t := e217 (by linarith only [ha, hb]) (by linarith only [ha, hb])
        have hq9p : q 9 = 1 - d211 t := step_pos (hqnn 9) (hrec 9) hS he
        have hS : t * prev q 5 10 + prev q 7 10 = d94 t := by rw [show prev q 5 10 = q 5 from rfl, hq5p, show prev q 7 10 = q 3 from rfl, hq30]; exact i3 t
        have he : 0 < d94 t := e228 (by linarith only [ha, hb]) (by linarith only [ha, hb])
        have hq10p : q 10 = 1 - d94 t := step_pos (hqnn 10) (hrec 10) hS he
        have hS : t * prev q 5 15 + prev q 7 15 = d230 t := by rw [show prev q 5 15 = q 10 from rfl, hq10p, show prev q 7 15 = q 8 from rfl, hq81]; exact i155 t
        have he : 1 < d230 t := e6 (by linarith only [ha, hb]) (by linarith only [ha, hb])
        exact step_kill (hqnn 15) (hrec 15) hS he
      ·
       have hS : t * prev q 5 11 + prev q 7 11 = d212 t := by rw [show prev q 5 11 = q 6 from rfl, hq61, show prev q 7 11 = q 4 from rfl, hq41]; exact i72 t
       have he : 1 < d212 t := e247 (by linarith only [ha, hb]) (by linarith only [ha, hb])
       exact step_kill (hqnn 11) (hrec 11) hS he
    ·
     have hS : t * prev q 5 4 + prev q 7 4 = 0 := by rw [show prev q 5 4 = (0:ℝ) from rfl, show prev q 7 4 = (0:ℝ) from rfl]; exact i0 t
     rcases free_split (hrec 4) hS with hq40 | hq41
     ·
      have hS : t * prev q 5 5 + prev q 7 5 = d211 t := by rw [show prev q 5 5 = q 0 from rfl, hq0, show prev q 7 5 = (0:ℝ) from rfl]; exact i1 t
      have he : 0 < d211 t := e217 (by linarith only [ha, hb]) (by linarith only [ha, hb])
      have hq5p : q 5 = 1 - d211 t := step_pos (hqnn 5) (hrec 5) hS he
      have hS : t * prev q 5 10 + prev q 7 10 = d95 t := by rw [show prev q 5 10 = q 5 from rfl, hq5p, show prev q 7 10 = q 3 from rfl, hq31]; exact i136 t
      have he : 1 < d95 t := e259 (by linarith only [ha, hb]) (by linarith only [ha, hb])
      exact step_kill (hqnn 10) (hrec 10) hS he
     ·
      have hS : t * prev q 5 5 + prev q 7 5 = d211 t := by rw [show prev q 5 5 = q 0 from rfl, hq0, show prev q 7 5 = (0:ℝ) from rfl]; exact i1 t
      have he : 0 < d211 t := e217 (by linarith only [ha, hb]) (by linarith only [ha, hb])
      have hq5p : q 5 = 1 - d211 t := step_pos (hqnn 5) (hrec 5) hS he
      have hS : t * prev q 5 10 + prev q 7 10 = d95 t := by rw [show prev q 5 10 = q 5 from rfl, hq5p, show prev q 7 10 = q 3 from rfl, hq31]; exact i136 t
      have he : 1 < d95 t := e259 (by linarith only [ha, hb]) (by linarith only [ha, hb])
      exact step_kill (hqnn 10) (hrec 10) hS he
   ·
    have hS : t * prev q 5 7 + prev q 7 7 = d212 t := by rw [show prev q 5 7 = q 2 from rfl, hq21, show prev q 7 7 = q 0 from rfl, hq0]; exact i72 t
    have he : 1 < d212 t := e247 (by linarith only [ha, hb]) (by linarith only [ha, hb])
    exact step_kill (hqnn 7) (hrec 7) hS he
  ·
   have hS : t * prev q 5 2 + prev q 7 2 = 0 := by rw [show prev q 5 2 = (0:ℝ) from rfl, show prev q 7 2 = (0:ℝ) from rfl]; exact i0 t
   rcases free_split (hrec 2) hS with hq20 | hq21
   ·
    have hS : t * prev q 5 3 + prev q 7 3 = 0 := by rw [show prev q 5 3 = (0:ℝ) from rfl, show prev q 7 3 = (0:ℝ) from rfl]; exact i0 t
    rcases free_split (hrec 3) hS with hq30 | hq31
    ·
     have hS : t * prev q 5 4 + prev q 7 4 = 0 := by rw [show prev q 5 4 = (0:ℝ) from rfl, show prev q 7 4 = (0:ℝ) from rfl]; exact i0 t
     rcases free_split (hrec 4) hS with hq40 | hq41
     ·
      have hS : t * prev q 5 5 + prev q 7 5 = d211 t := by rw [show prev q 5 5 = q 0 from rfl, hq0, show prev q 7 5 = (0:ℝ) from rfl]; exact i1 t
      have he : 0 < d211 t := e217 (by linarith only [ha, hb]) (by linarith only [ha, hb])
      have hq5p : q 5 = 1 - d211 t := step_pos (hqnn 5) (hrec 5) hS he
      have hS : t * prev q 5 6 + prev q 7 6 = d211 t := by rw [show prev q 5 6 = q 1 from rfl, hq11, show prev q 7 6 = (0:ℝ) from rfl]; exact i1 t
      have he : 0 < d211 t := e217 (by linarith only [ha, hb]) (by linarith only [ha, hb])
      have hq6p : q 6 = 1 - d211 t := step_pos (hqnn 6) (hrec 6) hS he
      have hS : t * prev q 5 7 + prev q 7 7 = d129 t := by rw [show prev q 5 7 = q 2 from rfl, hq20, show prev q 7 7 = q 0 from rfl, hq0]; exact i2 t
      have he : 0 < d129 t := e218 (by linarith only [ha, hb]) (by linarith only [ha, hb])
      have hq7p : q 7 = 1 - d129 t := step_pos (hqnn 7) (hrec 7) hS he
      have hS : t * prev q 5 8 + prev q 7 8 = d129 t := by rw [show prev q 5 8 = q 3 from rfl, hq30, show prev q 7 8 = q 1 from rfl, hq11]; exact i2 t
      have he : 0 < d129 t := e218 (by linarith only [ha, hb]) (by linarith only [ha, hb])
      have hq8p : q 8 = 1 - d129 t := step_pos (hqnn 8) (hrec 8) hS he
      have hS : t * prev q 5 9 + prev q 7 9 = 0 := by rw [show prev q 5 9 = q 4 from rfl, hq40, show prev q 7 9 = q 2 from rfl, hq20]; exact i0 t
      rcases free_split (hrec 9) hS with hq90 | hq91
      ·
       have hS : t * prev q 5 10 + prev q 7 10 = d94 t := by rw [show prev q 5 10 = q 5 from rfl, hq5p, show prev q 7 10 = q 3 from rfl, hq30]; exact i3 t
       have he : 0 < d94 t := e228 (by linarith only [ha, hb]) (by linarith only [ha, hb])
       have hq10p : q 10 = 1 - d94 t := step_pos (hqnn 10) (hrec 10) hS he
       have hS : t * prev q 5 11 + prev q 7 11 = d94 t := by rw [show prev q 5 11 = q 6 from rfl, hq6p, show prev q 7 11 = q 4 from rfl, hq40]; exact i3 t
       have he : 0 < d94 t := e228 (by linarith only [ha, hb]) (by linarith only [ha, hb])
       have hq11p : q 11 = 1 - d94 t := step_pos (hqnn 11) (hrec 11) hS he
       have hS : t * prev q 5 12 + prev q 7 12 = d131 t := by rw [show prev q 5 12 = q 7 from rfl, hq7p, show prev q 7 12 = q 5 from rfl, hq5p]; exact i4 t
       have he : 0 < d131 t := e147 (by linarith only [ha, hb]) (by linarith only [ha, hb])
       have hq12p : q 12 = 1 - d131 t := step_pos (hqnn 12) (hrec 12) hS he
       have hS : t * prev q 5 13 + prev q 7 13 = d131 t := by rw [show prev q 5 13 = q 8 from rfl, hq8p, show prev q 7 13 = q 6 from rfl, hq6p]; exact i4 t
       have he : 0 < d131 t := e147 (by linarith only [ha, hb]) (by linarith only [ha, hb])
       have hq13p : q 13 = 1 - d131 t := step_pos (hqnn 13) (hrec 13) hS he
       have hS : t * prev q 5 14 + prev q 7 14 = 0 := by rw [show prev q 5 14 = q 9 from rfl, hq90, show prev q 7 14 = q 7 from rfl, hq7p]; exact i5 t
       rcases free_split (hrec 14) hS with hq140 | hq141
       ·
        have hS : t * prev q 5 15 + prev q 7 15 = d229 t := by rw [show prev q 5 15 = q 10 from rfl, hq10p, show prev q 7 15 = q 8 from rfl, hq8p]; exact i180 t
        have he : 0 < d229 t := e61 (by linarith only [ha, hb]) (by linarith only [ha, hb])
        have hq15p : q 15 = 1 - d229 t := step_pos (hqnn 15) (hrec 15) hS he
        have hS : t * prev q 5 16 + prev q 7 16 = d229 t := by rw [show prev q 5 16 = q 11 from rfl, hq11p, show prev q 7 16 = q 9 from rfl, hq90]; exact i6 t
        have he : 0 < d229 t := e61 (by linarith only [ha, hb]) (by linarith only [ha, hb])
        have hq16p : q 16 = 1 - d229 t := step_pos (hqnn 16) (hrec 16) hS he
        have hS : t * prev q 5 17 + prev q 7 17 = d159 t := by rw [show prev q 5 17 = q 12 from rfl, hq12p, show prev q 7 17 = q 10 from rfl, hq10p]; exact i7 t
        have he : 0 < d159 t := e17 (by linarith only [ha, hb]) (by linarith only [ha, hb])
        have hq17p : q 17 = 1 - d159 t := step_pos (hqnn 17) (hrec 17) hS he
        have hS : t * prev q 5 18 + prev q 7 18 = d159 t := by rw [show prev q 5 18 = q 13 from rfl, hq13p, show prev q 7 18 = q 11 from rfl, hq11p]; exact i7 t
        have he : 0 < d159 t := e17 (by linarith only [ha, hb]) (by linarith only [ha, hb])
        have hq18p : q 18 = 1 - d159 t := step_pos (hqnn 18) (hrec 18) hS he
        have hS : t * prev q 5 19 + prev q 7 19 = d211 t := by rw [show prev q 5 19 = q 14 from rfl, hq140, show prev q 7 19 = q 12 from rfl, hq12p]; exact i8 t
        have he : 0 < d211 t := e217 (by linarith only [ha, hb]) (by linarith only [ha, hb])
        have hq19p : q 19 = 1 - d211 t := step_pos (hqnn 19) (hrec 19) hS he
        have hS : t * prev q 5 20 + prev q 7 20 = d101 t := by rw [show prev q 5 20 = q 15 from rfl, hq15p, show prev q 7 20 = q 13 from rfl, hq13p]; exact i181 t
        have he : 0 < d101 t := e58 (by linarith only [ha, hb]) (by linarith only [ha, hb])
        have hq20p : q 20 = 1 - d101 t := step_pos (hqnn 20) (hrec 20) hS he
        have hS : t * prev q 5 21 + prev q 7 21 = d102 t := by rw [show prev q 5 21 = q 16 from rfl, hq16p, show prev q 7 21 = q 14 from rfl, hq140]; exact i9 t
        have he : 0 < d102 t := e249 (by linarith only [ha, hb]) (by linarith only [ha, hb])
        have hq21p : q 21 = 1 - d102 t := step_pos (hqnn 21) (hrec 21) hS he
        have hS : t * prev q 5 22 + prev q 7 22 = d32 t := by rw [show prev q 5 22 = q 17 from rfl, hq17p, show prev q 7 22 = q 15 from rfl, hq15p]; exact i10 t
        have he : 0 < d32 t := e261 (by linarith only [ha, hb]) (by linarith only [ha, hb])
        have hq22p : q 22 = 1 - d32 t := step_pos (hqnn 22) (hrec 22) hS he
        have hS : t * prev q 5 23 + prev q 7 23 = d32 t := by rw [show prev q 5 23 = q 18 from rfl, hq18p, show prev q 7 23 = q 16 from rfl, hq16p]; exact i10 t
        have he : 0 < d32 t := e261 (by linarith only [ha, hb]) (by linarith only [ha, hb])
        have hq23p : q 23 = 1 - d32 t := step_pos (hqnn 23) (hrec 23) hS he
        have hS : t * prev q 5 24 + prev q 7 24 = d28 t := by rw [show prev q 5 24 = q 19 from rfl, hq19p, show prev q 7 24 = q 17 from rfl, hq17p]; exact i11 t
        have he : 0 < d28 t := e252 (by linarith only [ha, hb]) (by linarith only [ha, hb])
        have hq24p : q 24 = 1 - d28 t := step_pos (hqnn 24) (hrec 24) hS he
        have hS : t * prev q 5 25 + prev q 7 25 = d235 t := by rw [show prev q 5 25 = q 20 from rfl, hq20p, show prev q 7 25 = q 18 from rfl, hq18p]; exact i182 t
        have he : 0 < d235 t := e222 (by linarith only [ha, hb]) (by linarith only [ha, hb])
        have hq25p : q 25 = 1 - d235 t := step_pos (hqnn 25) (hrec 25) hS he
        have hS : t * prev q 5 26 + prev q 7 26 = d236 t := by rw [show prev q 5 26 = q 21 from rfl, hq21p, show prev q 7 26 = q 19 from rfl, hq19p]; exact i183 t
        have he : 0 < d236 t := e212 (by linarith only [ha, hb]) (by linarith only [ha, hb])
        have hq26p : q 26 = 1 - d236 t := step_pos (hqnn 26) (hrec 26) hS he
        have hS : t * prev q 5 27 + prev q 7 27 = d177 t := by rw [show prev q 5 27 = q 22 from rfl, hq22p, show prev q 7 27 = q 20 from rfl, hq20p]; exact i184 t
        have he : 0 < d177 t := e29 (by linarith only [ha, hb]) (by linarith only [ha, hb])
        have hq27p : q 27 = 1 - d177 t := step_pos (hqnn 27) (hrec 27) hS he
        have hS : t * prev q 5 28 + prev q 7 28 = d178 t := by rw [show prev q 5 28 = q 23 from rfl, hq23p, show prev q 7 28 = q 21 from rfl, hq21p]; exact i14 t
        have he : 0 < d178 t := e59 (by linarith only [ha, hb]) (by linarith only [ha, hb])
        have hq28p : q 28 = 1 - d178 t := step_pos (hqnn 28) (hrec 28) hS he
        have hS : t * prev q 5 29 + prev q 7 29 = d189 t := by rw [show prev q 5 29 = q 24 from rfl, hq24p, show prev q 7 29 = q 22 from rfl, hq22p]; exact i15 t
        have he : 0 < d189 t := e162 (by linarith only [ha, hb]) (by linarith only [ha, hb])
        have hq29p : q 29 = 1 - d189 t := step_pos (hqnn 29) (hrec 29) hS he
        have hS : t * prev q 5 30 + prev q 7 30 = d107 t := by rw [show prev q 5 30 = q 25 from rfl, hq25p, show prev q 7 30 = q 23 from rfl, hq23p]; exact i185 t
        have he : 0 < d107 t := e160 (by linarith only [ha, hb]) (by linarith only [ha, hb])
        have hq30p : q 30 = 1 - d107 t := step_pos (hqnn 30) (hrec 30) hS he
        have hS : t * prev q 5 31 + prev q 7 31 = d108 t := by rw [show prev q 5 31 = q 26 from rfl, hq26p, show prev q 7 31 = q 24 from rfl, hq24p]; exact i186 t
        have he : 0 < d108 t := e238 (by linarith only [ha, hb]) (by linarith only [ha, hb])
        have hq31p : q 31 = 1 - d108 t := step_pos (hqnn 31) (hrec 31) hS he
        have hS : t * prev q 5 32 + prev q 7 32 = d56 t := by rw [show prev q 5 32 = q 27 from rfl, hq27p, show prev q 7 32 = q 25 from rfl, hq25p]; exact i187 t
        have he : 0 < d56 t := e80 (by linarith only [ha, hb]) (by linarith only [ha, hb])
        have hq32p : q 32 = 1 - d56 t := step_pos (hqnn 32) (hrec 32) hS he
        have hS : t * prev q 5 33 + prev q 7 33 = d53 t := by rw [show prev q 5 33 = q 28 from rfl, hq28p, show prev q 7 33 = q 26 from rfl, hq26p]; exact i188 t
        have he : 0 < d53 t := e27 (by linarith only [ha, hb]) (by linarith only [ha, hb])
        have hq33p : q 33 = 1 - d53 t := step_pos (hqnn 33) (hrec 33) hS he
        have hS : t * prev q 5 34 + prev q 7 34 = d3 t := by rw [show prev q 5 34 = q 29 from rfl, hq29p, show prev q 7 34 = q 27 from rfl, hq27p]; exact i189 t
        have he : 0 < d3 t := e141 (by linarith only [ha, hb]) (by linarith only [ha, hb])
        have hq34p : q 34 = 1 - d3 t := step_pos (hqnn 34) (hrec 34) hS he
        have hS : t * prev q 5 35 + prev q 7 35 = d244 t := by rw [show prev q 5 35 = q 30 from rfl, hq30p, show prev q 7 35 = q 28 from rfl, hq28p]; exact i190 t
        have he : 0 < d244 t := e71 (by linarith only [ha, hb]) (by linarith only [ha, hb])
        have hq35p : q 35 = 1 - d244 t := step_pos (hqnn 35) (hrec 35) hS he
        have hS : t * prev q 5 40 + prev q 7 40 = d118 t := by rw [show prev q 5 40 = q 35 from rfl, hq35p, show prev q 7 40 = q 33 from rfl, hq33p]; exact i191 t
        have he : 1 < d118 t := e74 (by linarith only [ha, hb]) (by linarith only [ha, hb])
        exact step_kill (hqnn 40) (hrec 40) hS he
       ·
        have hS : t * prev q 5 15 + prev q 7 15 = d229 t := by rw [show prev q 5 15 = q 10 from rfl, hq10p, show prev q 7 15 = q 8 from rfl, hq8p]; exact i180 t
        have he : 0 < d229 t := e61 (by linarith only [ha, hb]) (by linarith only [ha, hb])
        have hq15p : q 15 = 1 - d229 t := step_pos (hqnn 15) (hrec 15) hS he
        have hS : t * prev q 5 16 + prev q 7 16 = d229 t := by rw [show prev q 5 16 = q 11 from rfl, hq11p, show prev q 7 16 = q 9 from rfl, hq90]; exact i6 t
        have he : 0 < d229 t := e61 (by linarith only [ha, hb]) (by linarith only [ha, hb])
        have hq16p : q 16 = 1 - d229 t := step_pos (hqnn 16) (hrec 16) hS he
        have hS : t * prev q 5 21 + prev q 7 21 = d103 t := by rw [show prev q 5 21 = q 16 from rfl, hq16p, show prev q 7 21 = q 14 from rfl, hq141]; exact i128 t
        have he : 1 < d103 t := e45 (by linarith only [ha, hb]) (by linarith only [ha, hb])
        exact step_kill (hqnn 21) (hrec 21) hS he
      ·
       have hS : t * prev q 5 10 + prev q 7 10 = d94 t := by rw [show prev q 5 10 = q 5 from rfl, hq5p, show prev q 7 10 = q 3 from rfl, hq30]; exact i3 t
       have he : 0 < d94 t := e228 (by linarith only [ha, hb]) (by linarith only [ha, hb])
       have hq10p : q 10 = 1 - d94 t := step_pos (hqnn 10) (hrec 10) hS he
       have hS : t * prev q 5 11 + prev q 7 11 = d94 t := by rw [show prev q 5 11 = q 6 from rfl, hq6p, show prev q 7 11 = q 4 from rfl, hq40]; exact i3 t
       have he : 0 < d94 t := e228 (by linarith only [ha, hb]) (by linarith only [ha, hb])
       have hq11p : q 11 = 1 - d94 t := step_pos (hqnn 11) (hrec 11) hS he
       have hS : t * prev q 5 16 + prev q 7 16 = d230 t := by rw [show prev q 5 16 = q 11 from rfl, hq11p, show prev q 7 16 = q 9 from rfl, hq91]; exact i155 t
       have he : 1 < d230 t := e6 (by linarith only [ha, hb]) (by linarith only [ha, hb])
       exact step_kill (hqnn 16) (hrec 16) hS he
     ·
      have hS : t * prev q 5 5 + prev q 7 5 = d211 t := by rw [show prev q 5 5 = q 0 from rfl, hq0, show prev q 7 5 = (0:ℝ) from rfl]; exact i1 t
      have he : 0 < d211 t := e217 (by linarith only [ha, hb]) (by linarith only [ha, hb])
      have hq5p : q 5 = 1 - d211 t := step_pos (hqnn 5) (hrec 5) hS he
      have hS : t * prev q 5 6 + prev q 7 6 = d211 t := by rw [show prev q 5 6 = q 1 from rfl, hq11, show prev q 7 6 = (0:ℝ) from rfl]; exact i1 t
      have he : 0 < d211 t := e217 (by linarith only [ha, hb]) (by linarith only [ha, hb])
      have hq6p : q 6 = 1 - d211 t := step_pos (hqnn 6) (hrec 6) hS he
      have hS : t * prev q 5 11 + prev q 7 11 = d95 t := by rw [show prev q 5 11 = q 6 from rfl, hq6p, show prev q 7 11 = q 4 from rfl, hq41]; exact i136 t
      have he : 1 < d95 t := e259 (by linarith only [ha, hb]) (by linarith only [ha, hb])
      exact step_kill (hqnn 11) (hrec 11) hS he
    ·
     have hS : t * prev q 5 8 + prev q 7 8 = d212 t := by rw [show prev q 5 8 = q 3 from rfl, hq31, show prev q 7 8 = q 1 from rfl, hq11]; exact i72 t
     have he : 1 < d212 t := e247 (by linarith only [ha, hb]) (by linarith only [ha, hb])
     exact step_kill (hqnn 8) (hrec 8) hS he
   ·
    have hS : t * prev q 5 7 + prev q 7 7 = d212 t := by rw [show prev q 5 7 = q 2 from rfl, hq21, show prev q 7 7 = q 0 from rfl, hq0]; exact i72 t
    have he : 1 < d212 t := e247 (by linarith only [ha, hb]) (by linarith only [ha, hb])
    exact step_kill (hqnn 7) (hrec 7) hS he

end PaperScanDeg7I
