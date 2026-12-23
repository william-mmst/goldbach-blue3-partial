import Mathlib
import Lean

open Lean Elab Tactic Meta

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


private def runJ (s : String) : Lean.Elab.Tactic.TacticM Unit := do
  match Lean.Parser.runParserCategory (← getEnv) `tactic s with
  | .ok stx => Lean.Elab.Tactic.evalTactic stx
  | .error err => throwError err

elab "sp" n:num d:ident e:ident k:ident hn:ident a:ident b:ident : tactic => do
  let nn := n.getNat
  let dn := d.getId.toString; let en := e.getId.toString; let kn := k.getId.toString
  let hnn := hn.getId.toString; let an := a.getId.toString; let bn := b.getId.toString
  runJ s!"(have hS : t * prev q 5 {nn} + prev q 7 {nn} = {dn} t := (by rw [show prev q 5 {nn} = q {nn - 5} from rfl, {an}, show prev q 7 {nn} = q {nn - 7} from rfl, {bn}]; exact {kn} t); have he : 0 < {dn} t := {en} (by linarith only [ha, hb]) (by linarith only [ha, hb]); have {hnn} : q {nn} = 1 - {dn} t := step_pos (hqnn {nn}) (hrec {nn}) hS he)"

elab "km" m:num d:ident e:ident k:ident a:ident b:ident : tactic => do
  let mm := m.getNat
  let dn := d.getId.toString; let en := e.getId.toString; let kn := k.getId.toString
  let an := a.getId.toString; let bn := b.getId.toString
  runJ s!"(have hS : t * prev q 5 {mm} + prev q 7 {mm} = {dn} t := (by rw [show prev q 5 {mm} = q {mm - 5} from rfl, {an}, show prev q 7 {mm} = q {mm - 7} from rfl, {bn}]; exact {kn} t); have he : 1 < {dn} t := {en} (by linarith only [ha, hb]) (by linarith only [ha, hb]); exact step_kill (hqnn {mm}) (hrec {mm}) hS he)"

elab "fr" n:num k:ident a:ident b:ident h0:ident h1:ident : tactic => do
  let nn := n.getNat
  let kn := k.getId.toString; let an := a.getId.toString; let bn := b.getId.toString
  let h0n := h0.getId.toString; let h1n := h1.getId.toString
  runJ s!"(have hS : t * prev q 5 {nn} + prev q 7 {nn} = 0 := (by rw [show prev q 5 {nn} = q {nn - 5} from rfl, {an}, show prev q 7 {nn} = q {nn - 7} from rfl, {bn}]; exact {kn} t); rcases free_split (hrec {nn}) hS with {h0n} | {h1n})"

def d0(x:ℝ):ℝ:=-10*x^3 + 6*x^2 - 2*x + 1
def d1(x:ℝ):ℝ:=-10*x^4 + 22*x^3 - 9*x^2 + 3*x
def d2(x:ℝ):ℝ:=-10*x^4 + 7*x^3 - 4*x^2 + 2*x
def d3(x:ℝ):ℝ:=-10*x^4 + 7*x^3 - 4*x^2 + 3*x
def d4(x:ℝ):ℝ:=-10*x^4 + 7*x^3 - 9*x^2 + 3*x
def d5(x:ℝ):ℝ:=-106*x^14 + 92*x^13 - 79*x^12 + 67*x^11 - 56*x^10 + 46*x^9 - 37*x^8 - 2149*x^7 + 1106*x^6 - 496*x^5 + 200*x^4 - 70*x^3 + 20*x^2 - 4*x + 1
def d6(x:ℝ):ℝ:=-11*x^11 + 10*x^10 - 9*x^9 + 8*x^8 - 7*x^7 + 6*x^6 - 40*x^5 - 60*x^4 + 50*x^3 - 16*x^2 + 4*x
def d7(x:ℝ):ℝ:=-11*x^11 + 10*x^10 - 9*x^9 + 8*x^8 - 7*x^7 + 6*x^6 - 5*x^5 - 115*x^4 + 50*x^3 - 16*x^2 + 4*x
def d9(x:ℝ):ℝ:=-11*x^11 - 705*x^10 + 541*x^9 - 367*x^8 + 239*x^7 - 148*x^6 + 86*x^5 - 130*x^4 - 5*x^3 + 30*x^2 - 5*x + 1
def d10(x:ℝ):ℝ:=-11*x^4 + 7*x^3 - 4*x^2 + 2*x
def d12(x:ℝ):ℝ:=-13*x^13 + 12*x^12 - 11*x^11 + 10*x^10 - 9*x^9 + 8*x^8 - 7*x^7 - 582*x^6 + 296*x^5 - 130*x^4 + 50*x^3 - 16*x^2 + 4*x
def d13(x:ℝ):ℝ:=-13*x^13 + 12*x^12 - 11*x^11 + 10*x^10 - 9*x^9 + 8*x^8 - 91*x^7 - 400*x^6 + 296*x^5 - 130*x^4 + 50*x^3 - 16*x^2 + 4*x
def d14(x:ℝ):ℝ:=-13*x^3 + 6*x^2 - 2*x + 1
def d15(x:ℝ):ℝ:=-137*x^16 + 121*x^15 - 106*x^14 + 92*x^13 - 79*x^12 + 67*x^11 - 56*x^10 - 7676*x^9 + 4352*x^8 - 2269*x^7 + 1106*x^6 - 496*x^5 + 200*x^4 - 70*x^3 - 4*x^2 + 7*x
def d16(x:ℝ):ℝ:=-1443*x^12 + 1068*x^11 - 771*x^10 + 541*x^9 - 367*x^8 + 239*x^7 - 148*x^6 - 959*x^5 + 420*x^4 - 125*x^3 + 30*x^2 - 5*x + 1
def d17(x:ℝ):ℝ:=-147*x^6 + 86*x^5 - 46*x^4 + 22*x^3 - 9*x^2 + 3*x
def d18(x:ℝ):ℝ:=-15*x^15 + 14*x^14 - 13*x^13 + 12*x^12 - 11*x^11 + 10*x^10 - 9*x^9 - 2038*x^8 + 1163*x^7 - 610*x^6 + 296*x^5 - 130*x^4 + 50*x^3 - 16*x^2 + 2*x + 1
def d20(x:ℝ):ℝ:=-17*x^17 + 16*x^16 - 15*x^15 + 14*x^14 - 13*x^13 + 12*x^12 - 11*x^11 - 5710*x^10 + 3544*x^9 - 2083*x^8 + 1163*x^7 - 610*x^6 + 296*x^5 - 130*x^4 - 83*x^3 + 42*x^2 - 6*x + 1
def d21(x:ℝ):ℝ:=-174*x^9 + 128*x^8 - 91*x^7 + 62*x^6 - 40*x^5 + 24*x^4 - 13*x^3 - 10*x^2 + 5*x
def d22(x:ℝ):ℝ:=-19*x^19 + 18*x^18 - 17*x^17 + 16*x^16 - 15*x^15 + 14*x^14 - 13*x^13 - 13729*x^12 + 9076*x^11 - 5776*x^10 + 3544*x^9 - 2083*x^8 + 1163*x^7 - 610*x^6 - 1784*x^5 + 784*x^4 - 203*x^3 + 42*x^2 - 6*x + 1
def d23(x:ℝ):ℝ:=-21*x^6 + 16*x^5 - 11*x^4 + 7*x^3 - 4*x^2 + 2*x
def d24(x:ℝ):ℝ:=-21*x^6 + 16*x^5 - 11*x^4 + 7*x^3 - 9*x^2 + 3*x
def d25(x:ℝ):ℝ:=-22*x^6 + 16*x^5 - 11*x^4 + 7*x^3 - 4*x^2 + 2*x
def d26(x:ℝ):ℝ:=-2485*x^14 + 1912*x^13 - 1444*x^12 + 1068*x^11 - 771*x^10 + 541*x^9 - 367*x^8 - 6482*x^7 + 3108*x^6 - 1211*x^5 + 420*x^4 - 125*x^3 + 30*x^2 - 5*x + 1
def d27(x:ℝ):ℝ:=-297*x^11 + 230*x^10 - 174*x^9 + 128*x^8 - 91*x^7 + 62*x^6 - 40*x^5 - 225*x^4 + 95*x^3 - 25*x^2 + 5*x
def d28(x:ℝ):ℝ:=-3*x^2 + 2*x
def d29(x:ℝ):ℝ:=-3*x^2 + 3*x
def d30(x:ℝ):ℝ:=-3*x^3 + 2*x^2
def d31(x:ℝ):ℝ:=-3*x^3 + 2*x^2 - 2*x + 1
def d32(x:ℝ):ℝ:=-3*x^3 + 2*x^2 - x + 1
def d33(x:ℝ):ℝ:=-3*x^3 + 6*x^2 - 2*x + 1
def d34(x:ℝ):ℝ:=-3*x^3 - 3*x^2 + 3*x
def d35(x:ℝ):ℝ:=-31*x^4 + 21*x^3 - 9*x^2 + 3*x
def d37(x:ℝ):ℝ:=-34*x^5 + 24*x^4 - 13*x^3 + 6*x^2 - 2*x + 1
def d38(x:ℝ):ℝ:=-35*x^4 + 22*x^3 - 9*x^2 + 3*x
def d39(x:ℝ):ℝ:=-35*x^5 + 24*x^4 - 13*x^3 + 6*x^2 - 2*x + 1
def d40(x:ℝ):ℝ:=-36*x^8 + 29*x^7 - 22*x^6 + 16*x^5 - 11*x^4 + 7*x^3 - 4*x^2 + 2*x
def d41(x:ℝ):ℝ:=-36*x^8 + 29*x^7 - 22*x^6 + 16*x^5 - 11*x^4 + 7*x^3 - 4*x^2 + x + 1
def d42(x:ℝ):ℝ:=-36*x^8 + 29*x^7 - 22*x^6 + 16*x^5 - 11*x^4 + 7*x^3 - 9*x^2 + 2*x + 1
def d43(x:ℝ):ℝ:=-366*x^8 + 239*x^7 - 148*x^6 + 86*x^5 - 46*x^4 + 22*x^3 - 9*x^2 + x + 1
def d44(x:ℝ):ℝ:=-37*x^8 + 29*x^7 - 22*x^6 + 16*x^5 - 11*x^4 + 7*x^3 - 4*x^2 + 1
def d45(x:ℝ):ℝ:=-4*x^2 + 2*x
def d46(x:ℝ):ℝ:=-40*x^5 + 24*x^4 - 13*x^3 + 6*x^2 - 2*x + 1
def d47(x:ℝ):ℝ:=-4012*x^16 + 3181*x^15 - 2486*x^14 + 1912*x^13 - 1444*x^12 + 1068*x^11 - 771*x^10 - 30204*x^9 + 15792*x^8 - 7274*x^7 + 3108*x^6 - 1211*x^5 + 420*x^4 - 125*x^3 + 2*x^2 + 8*x
def d48(x:ℝ):ℝ:=-45*x^4 + 22*x^3 - 9*x^2 + 3*x
def d49(x:ℝ):ℝ:=-468*x^13 + 376*x^12 - 297*x^11 + 230*x^10 - 174*x^9 + 128*x^8 - 91*x^7 - 1687*x^6 + 791*x^5 - 295*x^4 + 95*x^3 - 25*x^2 + 5*x
def d50(x:ℝ):ℝ:=-5*x^2 + 3*x
def d51(x:ℝ):ℝ:=-5*x^5 + 24*x^4 - 13*x^3 + 6*x^2 - 2*x + 1
def d52(x:ℝ):ℝ:=-5*x^5 + 4*x^4 - 13*x^3 + 6*x^2 - 2*x + 1
def d53(x:ℝ):ℝ:=-5*x^5 + 4*x^4 - 3*x^3 + 2*x^2
def d54(x:ℝ):ℝ:=-5*x^5 + 4*x^4 - 3*x^3 + 2*x^2 - 2*x + 1
def d55(x:ℝ):ℝ:=-5*x^5 + 4*x^4 - 3*x^3 + 2*x^2 - x + 1
def d56(x:ℝ):ℝ:=-5*x^5 + 4*x^4 - 3*x^3 + 6*x^2 - 2*x + 1
def d57(x:ℝ):ℝ:=-5*x^5 + 4*x^4 - 3*x^3 - 3*x^2 + 3*x
def d58(x:ℝ):ℝ:=-5*x^5 - 31*x^4 + 22*x^3 - 9*x^2 + 3*x
def d60(x:ℝ):ℝ:=-55*x^10 + 46*x^9 - 37*x^8 + 29*x^7 - 22*x^6 + 16*x^5 - 46*x^4 - 14*x^3 + 20*x^2 - 4*x + 1
def d61(x:ℝ):ℝ:=-56*x^10 + 46*x^9 - 37*x^8 + 29*x^7 - 22*x^6 + 16*x^5 - 11*x^4 - 50*x^3 + 20*x^2 - 4*x + 1
def d62(x:ℝ):ℝ:=-695*x^15 + 574*x^14 - 468*x^13 + 376*x^12 - 297*x^11 + 230*x^10 - 174*x^9 - 8023*x^8 + 4166*x^7 - 1897*x^6 + 791*x^5 - 295*x^4 + 95*x^3 - 25*x^2 + 3*x + 1
def d63(x:ℝ):ℝ:=-7*x^7 + 6*x^6 - 5*x^5 + 4*x^4 - 13*x^3 + 6*x^2 - 2*x + 1
def d64(x:ℝ):ℝ:=-7*x^7 + 6*x^6 - 5*x^5 + 4*x^4 - 3*x^3 + 2*x^2
def d65(x:ℝ):ℝ:=-7*x^7 + 6*x^6 - 5*x^5 + 4*x^4 - 3*x^3 + 2*x^2 - 2*x + 1
def d66(x:ℝ):ℝ:=-7*x^7 + 6*x^6 - 5*x^5 + 4*x^4 - 3*x^3 + 2*x^2 - x + 1
def d67(x:ℝ):ℝ:=-7*x^7 - 120*x^6 + 86*x^5 - 46*x^4 + 22*x^3 - 9*x^2 + 3*x
def d68(x:ℝ):ℝ:=-770*x^10 + 541*x^9 - 367*x^8 + 239*x^7 - 148*x^6 + 86*x^5 - 46*x^4 - 69*x^3 + 30*x^2 - 5*x + 1
def d69(x:ℝ):ℝ:=-78*x^12 + 67*x^11 - 56*x^10 + 46*x^9 - 37*x^8 + 29*x^7 - 148*x^6 - 244*x^5 + 200*x^4 - 70*x^3 + 20*x^2 - 4*x + 1
def d70(x:ℝ):ℝ:=-79*x^12 + 67*x^11 - 56*x^10 + 46*x^9 - 37*x^8 + 29*x^7 - 22*x^6 - 440*x^5 + 200*x^4 - 70*x^3 + 20*x^2 - 4*x + 1
def d71(x:ℝ):ℝ:=-8*x^2 + 3*x
def d73(x:ℝ):ℝ:=-9*x^3 + 6*x^2 - 2*x + 1
def d74(x:ℝ):ℝ:=-9*x^9 + 8*x^8 - 7*x^7 + 6*x^6 - 5*x^5 + 4*x^4 - 13*x^3 - x^2 + 4*x
def d75(x:ℝ):ℝ:=-9*x^9 + 8*x^8 - 7*x^7 + 6*x^6 - 5*x^5 + 4*x^4 - 3*x^3 - 10*x^2 + 4*x
def d76(x:ℝ):ℝ:=-9*x^9 + 8*x^8 - 7*x^7 + 6*x^6 - 5*x^5 + 4*x^4 - 3*x^3 - 5*x^2 + 4*x
def d77(x:ℝ):ℝ:=-9*x^9 + 8*x^8 - 7*x^7 + 6*x^6 - 5*x^5 + 4*x^4 - 3*x^3 - x^2 + x
def d78(x:ℝ):ℝ:=-9*x^9 - 322*x^8 + 239*x^7 - 148*x^6 + 86*x^5 - 46*x^4 + 22*x^3 - 16*x^2 + 3*x + 1
def d79(x:ℝ):ℝ:=-91*x^7 + 62*x^6 - 40*x^5 + 24*x^4 - 13*x^3 + 6*x^2 - 2*x + 1
def d80(x:ℝ):ℝ:=-x^10 + x^9 - x^8 + x^7 - x^6 + x^5 - 11*x^4 - 14*x^3 + 12*x^2 - 3*x + 1
def d81(x:ℝ):ℝ:=-x^10 + x^9 - x^8 + x^7 - x^6 + x^5 - x^4 - 14*x^3 + 9*x^2 - 3*x + 1
def d82(x:ℝ):ℝ:=-x^10 + x^9 - x^8 + x^7 - x^6 + x^5 - x^4 - 20*x^3 + 12*x^2 - 3*x + 1
def d83(x:ℝ):ℝ:=-x^10 + x^9 - x^8 + x^7 - x^6 + x^5 - x^4 - 30*x^3 + 12*x^2 - 3*x + 1
def d84(x:ℝ):ℝ:=-x^10 - 164*x^9 + 128*x^8 - 91*x^7 + 62*x^6 - 40*x^5 + 24*x^4 - 34*x^3 + 3*x^2 + 5*x
def d85(x:ℝ):ℝ:=-x^12 + x^11 - x^10 + x^9 - x^8 + x^7 - 22*x^6 - 110*x^5 + 80*x^4 - 34*x^3 + 12*x^2 - 3*x + 1
def d87(x:ℝ):ℝ:=-x^12 + x^11 - x^10 + x^9 - x^8 + x^7 - x^6 - 160*x^5 + 80*x^4 - 34*x^3 + 12*x^2 - 3*x + 1
def d88(x:ℝ):ℝ:=-x^12 - 285*x^11 + 230*x^10 - 174*x^9 + 128*x^8 - 91*x^7 + 62*x^6 - 166*x^5 - 85*x^4 + 95*x^3 - 25*x^2 + 5*x
def d89(x:ℝ):ℝ:=-x^14 + x^13 - x^12 + x^11 - x^10 + x^9 - 37*x^8 - 433*x^7 + 314*x^6 - 166*x^5 + 80*x^4 - 34*x^3 + 12*x^2 - 4*x + 1
def d90(x:ℝ):ℝ:=-x^14 + x^13 - x^12 + x^11 - x^10 + x^9 - x^8 - 545*x^7 + 314*x^6 - 166*x^5 + 80*x^4 - 34*x^3 + 12*x^2 - 3*x + 1
def d91(x:ℝ):ℝ:=-x^16 + x^15 - x^14 + x^13 - x^12 + x^11 - x^10 - 1451*x^9 + 920*x^8 - 553*x^7 + 314*x^6 - 166*x^5 + 80*x^4 - 34*x^3 - 8*x^2 + 6*x
def d92(x:ℝ):ℝ:=-x^18 + x^17 - x^16 + x^15 - x^14 + x^13 - x^12 - 3288*x^11 + 2232*x^10 - 1461*x^9 + 920*x^8 - 553*x^7 + 314*x^6 - 166*x^5 - 371*x^4 + 161*x^3 - 36*x^2 + 6*x
def d93(x:ℝ):ℝ:=-x^2 + 2*x
def d94(x:ℝ):ℝ:=-x^2 + x
def d95(x:ℝ):ℝ:=-x^2 + x + 1
def d96(x:ℝ):ℝ:=-x^20 + x^19 - x^18 + x^17 - x^16 + x^15 - x^14 - 6642*x^13 + 4744*x^12 - 3300*x^11 + 2232*x^10 - 1461*x^9 + 920*x^8 - 553*x^7 - 3976*x^6 + 1792*x^5 - 581*x^4 + 161*x^3 - 36*x^2 + 6*x
def d97(x:ℝ):ℝ:=-x^4 + 7*x^3 - 4*x^2 + 2*x
def d98(x:ℝ):ℝ:=-x^4 + x^3 + 3*x^2 - 2*x + 1
def d99(x:ℝ):ℝ:=-x^4 + x^3 - 4*x^2 + 2*x
def d100(x:ℝ):ℝ:=-x^4 + x^3 - x^2 + 1
def d101(x:ℝ):ℝ:=-x^4 + x^3 - x^2 + 2*x
def d102(x:ℝ):ℝ:=-x^4 + x^3 - x^2 + x
def d103(x:ℝ):ℝ:=-x^4 + x^3 - x^2 + x + 1
def d104(x:ℝ):ℝ:=-x^4 - 9*x^3 + 6*x^2 - 2*x + 1
def d105(x:ℝ):ℝ:=-x^6 + 16*x^5 - 11*x^4 + 7*x^3 - 4*x^2 + 2*x
def d106(x:ℝ):ℝ:=-x^6 + x^5 - 11*x^4 + 7*x^3 - 4*x^2 + 2*x
def d107(x:ℝ):ℝ:=-x^6 + x^5 - x^4 + 7*x^3 - 4*x^2 + 2*x
def d108(x:ℝ):ℝ:=-x^6 + x^5 - x^4 + x^3 + 3*x^2 - 2*x + 1
def d109(x:ℝ):ℝ:=-x^6 + x^5 - x^4 + x^3 - 4*x^2 + 2*x
def d110(x:ℝ):ℝ:=-x^6 + x^5 - x^4 + x^3 - x^2 + 1
def d111(x:ℝ):ℝ:=-x^6 + x^5 - x^4 + x^3 - x^2 + 2*x
def d112(x:ℝ):ℝ:=-x^6 + x^5 - x^4 + x^3 - x^2 + x
def d113(x:ℝ):ℝ:=-x^6 + x^5 - x^4 + x^3 - x^2 + x + 1
def d114(x:ℝ):ℝ:=-x^6 + x^5 - x^4 - 9*x^3 + 6*x^2 - 2*x + 1
def d115(x:ℝ):ℝ:=-x^6 - 34*x^5 + 24*x^4 - 13*x^3 + 6*x^2 - 2*x + 1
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
def d127(x:ℝ):ℝ:=-x^8 + x^7 - x^6 - 34*x^5 + 24*x^4 - 13*x^3 + 6*x^2 - 3*x + 1
def d128(x:ℝ):ℝ:=-x^8 - 83*x^7 + 62*x^6 - 40*x^5 + 24*x^4 - 13*x^3 + 6*x^2 - 3*x + 1
def d129(x:ℝ):ℝ:=1
def d130(x:ℝ):ℝ:=-2*x + 1
def d131(x:ℝ):ℝ:=-x + 1
def d132(x:ℝ):ℝ:=-x^2 + 1
def d133(x:ℝ):ℝ:=10*x^10 + 486*x^9 - 367*x^8 + 239*x^7 - 148*x^6 + 86*x^5 - 46*x^4 + 50*x^3 - 6*x^2 - 5*x + 1
def d134(x:ℝ):ℝ:=10*x^10 - 9*x^9 + 8*x^8 - 7*x^7 + 6*x^6 - 5*x^5 + 24*x^4 + 15*x^3 - 16*x^2 + 4*x
def d136(x:ℝ):ℝ:=10*x^10 - 9*x^9 + 8*x^8 - 7*x^7 + 6*x^6 - 5*x^5 + 4*x^4 + 40*x^3 - 16*x^2 + 4*x
def d137(x:ℝ):ℝ:=1067*x^11 - 771*x^10 + 541*x^9 - 367*x^8 + 239*x^7 - 148*x^6 + 86*x^5 + 294*x^4 - 125*x^3 + 30*x^2 - 5*x + 1
def d140(x:ℝ):ℝ:=12*x^12 - 11*x^11 + 10*x^10 - 9*x^9 + 8*x^8 - 7*x^7 + 6*x^6 + 275*x^5 - 130*x^4 + 50*x^3 - 16*x^2 + 4*x
def d141(x:ℝ):ℝ:=12*x^12 - 11*x^11 + 10*x^10 - 9*x^9 + 8*x^8 - 7*x^7 + 62*x^6 + 170*x^5 - 130*x^4 + 50*x^3 - 16*x^2 + 4*x
def d142(x:ℝ):ℝ:=12*x^3 - 8*x^2 + 3*x
def d143(x:ℝ):ℝ:=121*x^15 - 106*x^14 + 92*x^13 - 79*x^12 + 67*x^11 - 56*x^10 + 46*x^9 + 4187*x^8 - 2269*x^7 + 1106*x^6 - 496*x^5 + 200*x^4 - 70*x^3 + 20*x^2 - 2*x
def d144(x:ℝ):ℝ:=128*x^8 - 91*x^7 + 62*x^6 - 40*x^5 + 24*x^4 - 13*x^3 + 6*x^2
def d145(x:ℝ):ℝ:=14*x^14 - 13*x^13 + 12*x^12 - 11*x^11 + 10*x^10 - 9*x^9 + 128*x^8 + 833*x^7 - 610*x^6 + 296*x^5 - 130*x^4 + 50*x^3 - 16*x^2 + 5*x
def d146(x:ℝ):ℝ:=14*x^14 - 13*x^13 + 12*x^12 - 11*x^11 + 10*x^10 - 9*x^9 + 8*x^8 + 1127*x^7 - 610*x^6 + 296*x^5 - 130*x^4 + 50*x^3 - 16*x^2 + 4*x
def d147(x:ℝ):ℝ:=15*x^3 - 9*x^2 + 3*x
def d148(x:ℝ):ℝ:=15*x^5 - 11*x^4 + 7*x^3 - 4*x^2 + 2*x
def d149(x:ℝ):ℝ:=15*x^5 - 11*x^4 + 7*x^3 - 4*x^2 + 3*x
def d150(x:ℝ):ℝ:=154*x^17 - 137*x^16 + 121*x^15 - 106*x^14 + 92*x^13 - 79*x^12 + 67*x^11 + 13386*x^10 - 7896*x^9 + 4352*x^8 - 2269*x^7 + 1106*x^6 - 496*x^5 + 200*x^4 + 87*x^3 - 49*x^2 + 7*x
def d151(x:ℝ):ℝ:=16*x^16 - 15*x^15 + 14*x^14 - 13*x^13 + 12*x^12 - 11*x^11 + 10*x^10 + 3489*x^9 - 2083*x^8 + 1163*x^7 - 610*x^6 + 296*x^5 - 130*x^4 + 50*x^3 + 6*x^2 - 6*x + 1
def d152(x:ℝ):ℝ:=16*x^5 - 11*x^4 + 7*x^3 - 4*x^2 + 2*x
def d153(x:ℝ):ℝ:=18*x^18 - 17*x^17 + 16*x^16 - 15*x^15 + 14*x^14 - 13*x^13 + 12*x^12 + 8998*x^11 - 5776*x^10 + 3544*x^9 - 2083*x^8 + 1163*x^7 - 610*x^6 + 296*x^5 + 454*x^4 - 203*x^3 + 42*x^2 - 6*x + 1
def d154(x:ℝ):ℝ:=19*x^4 - 13*x^3 + 6*x^2 - 2*x + 1
def d155(x:ℝ):ℝ:=1911*x^13 - 1444*x^12 + 1068*x^11 - 771*x^10 + 541*x^9 - 367*x^8 + 239*x^7 + 2646*x^6 - 1211*x^5 + 420*x^4 - 125*x^3 + 30*x^2 - 5*x + 1
def d156(x:ℝ):ℝ:=2*x
def d157(x:ℝ):ℝ:=2*x^2
def d158(x:ℝ):ℝ:=2*x^2 - 2*x + 1
def d159(x:ℝ):ℝ:=2*x^2 - x + 1
def d160(x:ℝ):ℝ:=20*x^20 - 19*x^19 + 18*x^18 - 17*x^17 + 16*x^16 - 15*x^15 + 14*x^14 + 20371*x^13 - 13820*x^12 + 9076*x^11 - 5776*x^10 + 3544*x^9 - 2083*x^8 + 1163*x^7 + 5760*x^6 - 2576*x^5 + 784*x^4 - 203*x^3 + 42*x^2 - 6*x + 1
def d161(x:ℝ):ℝ:=20*x^4 - 13*x^3 + 6*x^2 - 2*x + 1
def d163(x:ℝ):ℝ:=21*x^3 - 9*x^2 + 3*x
def d164(x:ℝ):ℝ:=230*x^10 - 174*x^9 + 128*x^8 - 91*x^7 + 62*x^6 - 40*x^5 + 24*x^4 + 60*x^3 - 25*x^2 + 5*x
def d165(x:ℝ):ℝ:=238*x^7 - 148*x^6 + 86*x^5 - 46*x^4 + 22*x^3 - 9*x^2 + 3*x
def d166(x:ℝ):ℝ:=24*x^4 - 13*x^3 + 6*x^2 - 2*x + 1
def d167(x:ℝ):ℝ:=28*x^7 - 22*x^6 + 16*x^5 - 11*x^4 + 7*x^3 - 4*x^2 + 2*x
def d168(x:ℝ):ℝ:=28*x^7 - 22*x^6 + 16*x^5 - 11*x^4 + 7*x^3 - 4*x^2 + 3*x
def d169(x:ℝ):ℝ:=29*x^7 - 22*x^6 + 16*x^5 - 11*x^4 + 7*x^3 - 4*x^2 + 2*x
def d170(x:ℝ):ℝ:=3*x^2 - 2*x + 1
def d171(x:ℝ):ℝ:=3180*x^15 - 2486*x^14 + 1912*x^13 - 1444*x^12 + 1068*x^11 - 771*x^10 + 541*x^9 + 14505*x^8 - 7274*x^7 + 3108*x^6 - 1211*x^5 + 420*x^4 - 125*x^3 + 30*x^2 - 3*x
def d172(x:ℝ):ℝ:=376*x^12 - 297*x^11 + 230*x^10 - 174*x^9 + 128*x^8 - 91*x^7 + 62*x^6 + 665*x^5 - 295*x^4 + 95*x^3 - 25*x^2 + 5*x
def d173(x:ℝ):ℝ:=4*x^2 - 2*x + 1
def d174(x:ℝ):ℝ:=4*x^4 + 12*x^3 - 9*x^2 + 3*x
def d175(x:ℝ):ℝ:=4*x^4 - 13*x^3 + 6*x^2 - 2*x + 1
def d176(x:ℝ):ℝ:=4*x^4 - 3*x^3 + 2*x^2
def d177(x:ℝ):ℝ:=4*x^4 - 3*x^3 + 2*x^2 - 2*x + 1
def d178(x:ℝ):ℝ:=4*x^4 - 3*x^3 + 2*x^2 - x + 1
def d179(x:ℝ):ℝ:=4*x^4 - 3*x^3 + 6*x^2 - 2*x + 1
def d180(x:ℝ):ℝ:=45*x^9 - 37*x^8 + 29*x^7 - 22*x^6 + 16*x^5 - 11*x^4 + 22*x^3 - x^2 - 4*x + 1
def d181(x:ℝ):ℝ:=45*x^9 - 37*x^8 + 29*x^7 - 22*x^6 + 16*x^5 - 11*x^4 + 7*x^3 - x^2 + 1
def d182(x:ℝ):ℝ:=46*x^9 - 37*x^8 + 29*x^7 - 22*x^6 + 16*x^5 - 11*x^4 + 7*x^3 + 10*x^2 - 4*x + 1
def d184(x:ℝ):ℝ:=540*x^9 - 367*x^8 + 239*x^7 - 148*x^6 + 86*x^5 - 46*x^4 + 22*x^3 + 9*x^2 - 5*x + 1
def d185(x:ℝ):ℝ:=55*x^6 - 40*x^5 + 24*x^4 - 13*x^3 + 6*x^2 - 2*x + 1
def d186(x:ℝ):ℝ:=56*x^6 - 40*x^5 + 24*x^4 - 13*x^3 + 6*x^2 - 2*x + 1
def d187(x:ℝ):ℝ:=574*x^14 - 468*x^13 + 376*x^12 - 297*x^11 + 230*x^10 - 174*x^9 + 128*x^8 + 3836*x^7 - 1897*x^6 + 791*x^5 - 295*x^4 + 95*x^3 - 25*x^2 + 5*x
def d188(x:ℝ):ℝ:=6*x^2 - 2*x + 1
def d189(x:ℝ):ℝ:=6*x^3 - 4*x^2 + 2*x
def d190(x:ℝ):ℝ:=6*x^3 - 4*x^2 + 3*x
def d191(x:ℝ):ℝ:=6*x^3 - 9*x^2 + 3*x
def d192(x:ℝ):ℝ:=6*x^6 + 65*x^5 - 46*x^4 + 22*x^3 - 9*x^2 + 3*x
def d193(x:ℝ):ℝ:=6*x^6 - 5*x^5 + 4*x^4 + 12*x^3 - 9*x^2 + 3*x
def d194(x:ℝ):ℝ:=6*x^6 - 5*x^5 + 4*x^4 - 3*x^3 + 2*x^2
def d195(x:ℝ):ℝ:=6*x^6 - 5*x^5 + 4*x^4 - 3*x^3 + 2*x^2 - x + 1
def d196(x:ℝ):ℝ:=6*x^6 - 5*x^5 + 4*x^4 - 3*x^3 + 6*x^2 - 2*x + 1
def d197(x:ℝ):ℝ:=62*x^6 - 40*x^5 + 24*x^4 - 13*x^3 + 6*x^2 - 2*x + 1
def d198(x:ℝ):ℝ:=65*x^5 - 45*x^4 + 22*x^3 - 9*x^2 + 3*x
def d199(x:ℝ):ℝ:=66*x^11 - 56*x^10 + 46*x^9 - 37*x^8 + 29*x^7 - 22*x^6 + 86*x^5 + 74*x^4 - 70*x^3 + 20*x^2 - 4*x + 1
def d200(x:ℝ):ℝ:=67*x^11 - 56*x^10 + 46*x^9 - 37*x^8 + 29*x^7 - 22*x^6 + 16*x^5 + 165*x^4 - 70*x^3 + 20*x^2 - 4*x + 1
def d201(x:ℝ):ℝ:=7*x^3 - 4*x^2 + 2*x
def d202(x:ℝ):ℝ:=70*x^5 - 46*x^4 + 22*x^3 - 9*x^2 + 3*x
def d203(x:ℝ):ℝ:=8*x^8 + 203*x^7 - 148*x^6 + 86*x^5 - 46*x^4 + 22*x^3 - 9*x^2 + 4*x
def d204(x:ℝ):ℝ:=8*x^8 - 7*x^7 + 6*x^6 - 5*x^5 + 4*x^4 - 3*x^3 + 2*x^2
def d205(x:ℝ):ℝ:=8*x^8 - 7*x^7 + 6*x^6 - 5*x^5 + 4*x^4 - 3*x^3 + 2*x^2 + x
def d206(x:ℝ):ℝ:=8*x^8 - 7*x^7 + 6*x^6 - 5*x^5 + 4*x^4 - 3*x^3 + 2*x^2 - x + 1
def d207(x:ℝ):ℝ:=8*x^8 - 7*x^7 + 6*x^6 - 5*x^5 + 4*x^4 - 3*x^3 + 6*x^2 - x
def d208(x:ℝ):ℝ:=832*x^16 - 695*x^15 + 574*x^14 - 468*x^13 + 376*x^12 - 297*x^11 + 230*x^10 + 15699*x^9 - 8518*x^8 + 4166*x^7 - 1897*x^6 + 791*x^5 - 295*x^4 + 95*x^3 + x^2 - 7*x + 1
def d209(x:ℝ):ℝ:=85*x^5 - 46*x^4 + 22*x^3 - 9*x^2 + 3*x
def d210(x:ℝ):ℝ:=92*x^13 - 79*x^12 + 67*x^11 - 56*x^10 + 46*x^9 - 37*x^8 + 29*x^7 + 1022*x^6 - 496*x^5 + 200*x^4 - 70*x^3 + 20*x^2 - 4*x + 1
def d211(x:ℝ):ℝ:=x
def d212(x:ℝ):ℝ:=x + 1
def d213(x:ℝ):ℝ:=x^11 + 219*x^10 - 174*x^9 + 128*x^8 - 91*x^7 + 62*x^6 - 40*x^5 + 80*x^4 + 11*x^3 - 25*x^2 + 5*x
def d214(x:ℝ):ℝ:=x^11 - x^10 + x^9 - x^8 + x^7 - x^6 + 16*x^5 + 45*x^4 - 34*x^3 + 12*x^2 - 3*x + 1
def d215(x:ℝ):ℝ:=x^11 - x^10 + x^9 - x^8 + x^7 - x^6 + x^5 + 45*x^4 - 30*x^3 + 12*x^2 - 3*x + 1
def d216(x:ℝ):ℝ:=x^11 - x^10 + x^9 - x^8 + x^7 - x^6 + x^5 + 55*x^4 - 34*x^3 + 12*x^2 - 3*x + 1
def d217(x:ℝ):ℝ:=x^11 - x^10 + x^9 - x^8 + x^7 - x^6 + x^5 + 75*x^4 - 34*x^3 + 12*x^2 - 3*x + 1
def d218(x:ℝ):ℝ:=x^13 - x^12 + x^11 - x^10 + x^9 - x^8 + 29*x^7 + 230*x^6 - 166*x^5 + 80*x^4 - 34*x^3 + 12*x^2 - 3*x + 1
def d220(x:ℝ):ℝ:=x^13 - x^12 + x^11 - x^10 + x^9 - x^8 + x^7 + 307*x^6 - 166*x^5 + 80*x^4 - 34*x^3 + 12*x^2 - 3*x + 1
def d221(x:ℝ):ℝ:=x^15 - x^14 + x^13 - x^12 + x^11 - x^10 + 46*x^9 + 755*x^8 - 553*x^7 + 314*x^6 - 166*x^5 + 80*x^4 - 34*x^3 + 20*x^2 - 3*x
def d222(x:ℝ):ℝ:=x^15 - x^14 + x^13 - x^12 + x^11 - x^10 + x^9 + 911*x^8 - 553*x^7 + 314*x^6 - 166*x^5 + 80*x^4 - 34*x^3 + 12*x^2 - x
def d223(x:ℝ):ℝ:=x^17 - x^16 + x^15 - x^14 + x^13 - x^12 + x^11 + 2221*x^10 - 1461*x^9 + 920*x^8 - 553*x^7 + 314*x^6 - 166*x^5 + 80*x^4 + 77*x^3 - 36*x^2 + 6*x
def d224(x:ℝ):ℝ:=x^19 - x^18 + x^17 - x^16 + x^15 - x^14 + x^13 + 4731*x^12 - 3300*x^11 + 2232*x^10 - 1461*x^9 + 920*x^8 - 553*x^7 + 314*x^6 + 1330*x^5 - 581*x^4 + 161*x^3 - 36*x^2 + 6*x
def d225(x:ℝ):ℝ:=x^3 + 3*x^2 - 2*x + 1
def d226(x:ℝ):ℝ:=x^3 - 4*x^2 + 2*x
def d227(x:ℝ):ℝ:=x^3 - x^2 + 1
def d228(x:ℝ):ℝ:=x^3 - x^2 + 2*x
def d229(x:ℝ):ℝ:=x^3 - x^2 + x
def d230(x:ℝ):ℝ:=x^3 - x^2 + x + 1
def d231(x:ℝ):ℝ:=x^5 + 19*x^4 - 13*x^3 + 6*x^2 - 2*x + 1
def d232(x:ℝ):ℝ:=x^5 - 11*x^4 + 7*x^3 - 4*x^2 + 2*x
def d233(x:ℝ):ℝ:=x^5 - x^4 + 7*x^3 - 4*x^2 + 2*x
def d234(x:ℝ):ℝ:=x^5 - x^4 + x^3 + 3*x^2 - 2*x + 1
def d235(x:ℝ):ℝ:=x^5 - x^4 + x^3 - 4*x^2 + 2*x
def d236(x:ℝ):ℝ:=x^5 - x^4 + x^3 - x^2 + 1
def d237(x:ℝ):ℝ:=x^5 - x^4 + x^3 - x^2 + 2*x
def d238(x:ℝ):ℝ:=x^5 - x^4 + x^3 - x^2 + x
def d239(x:ℝ):ℝ:=x^5 - x^4 + x^3 - x^2 + x + 1
def d240(x:ℝ):ℝ:=x^7 + 55*x^6 - 40*x^5 + 24*x^4 - 13*x^3 + 6*x^2 - 2*x + 1
def d241(x:ℝ):ℝ:=x^7 - 22*x^6 + 16*x^5 - 11*x^4 + 7*x^3 - 4*x^2 + 2*x
def d242(x:ℝ):ℝ:=x^7 - x^6 + 16*x^5 - 11*x^4 + 7*x^3 - 4*x^2 + 2*x
def d243(x:ℝ):ℝ:=x^7 - x^6 + x^5 + 19*x^4 - 13*x^3 + 6*x^2 - 2*x + 1
def d244(x:ℝ):ℝ:=x^7 - x^6 + x^5 - 11*x^4 + 7*x^3 - 4*x^2 + 2*x
def d245(x:ℝ):ℝ:=x^7 - x^6 + x^5 - x^4 + 7*x^3 - 4*x^2 + 2*x
def d246(x:ℝ):ℝ:=x^7 - x^6 + x^5 - x^4 + x^3 + 3*x^2 - 2*x + 1
def d247(x:ℝ):ℝ:=x^7 - x^6 + x^5 - x^4 + x^3 - 4*x^2 + 2*x
def d248(x:ℝ):ℝ:=x^7 - x^6 + x^5 - x^4 + x^3 - x^2 + 1
def d249(x:ℝ):ℝ:=x^7 - x^6 + x^5 - x^4 + x^3 - x^2 + 2*x
def d250(x:ℝ):ℝ:=x^7 - x^6 + x^5 - x^4 + x^3 - x^2 + x
def d251(x:ℝ):ℝ:=x^7 - x^6 + x^5 - x^4 + x^3 - x^2 + x + 1
def d252(x:ℝ):ℝ:=x^9 + 119*x^8 - 91*x^7 + 62*x^6 - 40*x^5 + 24*x^4 - 13*x^3 + 12*x^2 - 2*x
def d253(x:ℝ):ℝ:=x^9 - x^8 + x^7 + 55*x^6 - 40*x^5 + 24*x^4 - 13*x^3 + 12*x^2 - 3*x + 1
def d254(x:ℝ):ℝ:=x^9 - x^8 + x^7 - x^6 + 16*x^5 - 11*x^4 + 7*x^3 + 2*x^2 - 3*x + 1
def d255(x:ℝ):ℝ:=x^9 - x^8 + x^7 - x^6 + x^5 - x^4 + 7*x^3 + 2*x^2 - 3*x + 1
def d256(x:ℝ):ℝ:=x^9 - x^8 + x^7 - x^6 + x^5 - x^4 + x^3 + 2*x^2 - x + 1
def d257(x:ℝ):ℝ:=x^9 - x^8 + x^7 - x^6 + x^5 - x^4 + x^3 + 5*x^2 - 3*x + 1
def d258(x:ℝ):ℝ:=x^9 - x^8 + x^7 - x^6 + x^5 - x^4 + x^3 + 9*x^2 - 3*x + 1
def d259(x:ℝ):ℝ:=x^9 - x^8 + x^7 - x^6 + x^5 - x^4 - 9*x^3 + 12*x^2 - 3*x + 1
lemma i0(t:ℝ):t * 0 + 0=0:=by ring
lemma i1(t:ℝ):t * 1 + 0=d211 t:=by unfold d211; ring
lemma i2(t:ℝ):t * 0 + 1=d129 t:=by unfold d129; ring
lemma i3(t:ℝ):t * (1 - d211 t) + 0=d94 t:=by unfold d211 d94; ring
lemma i4(t:ℝ):t * (1 - d129 t) + (1 - d211 t)=d131 t:=by unfold d129 d131 d211; ring
lemma i5(t:ℝ):t * 0 + (1 - d129 t)=0:=by unfold d129; ring
lemma i6(t:ℝ):t * (1 - d94 t) + 0=d229 t:=by unfold d229 d94; ring
lemma i7(t:ℝ):t * (1 - d131 t) + (1 - d94 t)=d159 t:=by unfold d131 d159 d94; ring
lemma i8(t:ℝ):t * 0 + (1 - d131 t)=d211 t:=by unfold d131 d211; ring
lemma i9(t:ℝ):t * (1 - d229 t) + 0=d102 t:=by unfold d102 d229; ring
lemma i10(t:ℝ):t * (1 - d159 t) + (1 - d229 t)=d32 t:=by unfold d159 d229 d32; ring
lemma i11(t:ℝ):t * (1 - d211 t) + (1 - d159 t)=d28 t:=by unfold d159 d211 d28; ring
lemma i12(t:ℝ):t * (1 - d102 t) + 0=d238 t:=by unfold d102 d238; ring
lemma i13(t:ℝ):t * 0 + (1 - d211 t)=d131 t:=by unfold d131 d211; ring
lemma i14(t:ℝ):t * (1 - d32 t) + (1 - d102 t)=d178 t:=by unfold d102 d178 d32; ring
lemma i15(t:ℝ):t * (1 - d28 t) + (1 - d32 t)=d189 t:=by unfold d189 d28 d32; ring
lemma i16(t:ℝ):t * (1 - d238 t) + 0=d112 t:=by unfold d112 d238; ring
lemma i17(t:ℝ):t * (1 - d131 t) + (1 - d28 t)=d173 t:=by unfold d131 d173 d28; ring
lemma i18(t:ℝ):t * (1 - d178 t) + (1 - d238 t)=d55 t:=by unfold d178 d238 d55; ring
lemma i19(t:ℝ):t * (1 - d189 t) + (1 - d178 t)=d2 t:=by unfold d178 d189 d2; ring
lemma i20(t:ℝ):t * (1 - d112 t) + 0=d250 t:=by unfold d112 d250; ring
lemma i21(t:ℝ):t * (1 - d173 t) + (1 - d189 t)=d0 t:=by unfold d0 d173 d189; ring
lemma i22(t:ℝ):t * (1 - d55 t) + (1 - d112 t)=d195 t:=by unfold d112 d195 d55; ring
lemma i23(t:ℝ):t * (1 - d211 t) + (1 - d173 t)=d50 t:=by unfold d173 d211 d50; ring
lemma i24(t:ℝ):t * (1 - d2 t) + (1 - d55 t)=d148 t:=by unfold d148 d2 d55; ring
lemma i25(t:ℝ):t * (1 - d250 t) + (1 - d211 t)=d123 t:=by unfold d123 d211 d250; ring
lemma i26(t:ℝ):t * (1 - d0 t) + (1 - d2 t)=d161 t:=by unfold d0 d161 d2; ring
lemma i27(t:ℝ):t * (1 - d195 t) + (1 - d250 t)=d66 t:=by unfold d195 d250 d66; ring
lemma i28(t:ℝ):t * (1 - d50 t) + (1 - d0 t)=d147 t:=by unfold d0 d147 d50; ring
lemma i29(t:ℝ):t * (1 - d148 t) + (1 - d195 t)=d23 t:=by unfold d148 d195 d23; ring
lemma i30(t:ℝ):t * (1 - d123 t) + (1 - d50 t)=d257 t:=by unfold d123 d257 d50; ring
lemma i31(t:ℝ):t * (1 - d161 t) + (1 - d148 t)=d39 t:=by unfold d148 d161 d39; ring
lemma i32(t:ℝ):t * (1 - d66 t) + (1 - d123 t)=d204 t:=by unfold d123 d204 d66; ring
lemma i33(t:ℝ):t * (1 - d147 t) + (1 - d161 t)=d38 t:=by unfold d147 d161 d38; ring
lemma i34(t:ℝ):t * (1 - d23 t) + (1 - d66 t)=d167 t:=by unfold d167 d23 d66; ring
lemma i35(t:ℝ):t * (1 - d257 t) + (1 - d147 t)=d82 t:=by unfold d147 d257 d82; ring
lemma i36(t:ℝ):t * (1 - d39 t) + (1 - d23 t)=d186 t:=by unfold d186 d23 d39; ring
lemma i37(t:ℝ):t * (1 - d204 t) + (1 - d257 t)=d76 t:=by unfold d204 d257 d76; ring
lemma i38(t:ℝ):t * (1 - d38 t) + (1 - d39 t)=d202 t:=by unfold d202 d38 d39; ring
lemma i39(t:ℝ):t * (1 - d167 t) + (1 - d204 t)=d41 t:=by unfold d167 d204 d41; ring
lemma i40(t:ℝ):t * (1 - d82 t) + (1 - d38 t)=d216 t:=by unfold d216 d38 d82; ring
lemma i41(t:ℝ):t * (1 - d112 t) + 1=d251 t:=by unfold d112 d251; ring
lemma i42(t:ℝ):t * (1 - d238 t) + 1=d113 t:=by unfold d113 d238; ring
lemma i43(t:ℝ):t * 1 + (1 - d211 t)=d129 t:=by unfold d129 d211; ring
lemma i44(t:ℝ):t * (1 - d129 t) + (1 - d28 t)=d170 t:=by unfold d129 d170 d28; ring
lemma i45(t:ℝ):t * (1 - d129 t) + (1 - d129 t)=0:=by unfold d129; ring
lemma i46(t:ℝ):t * (1 - d112 t) + (1 - d129 t)=d250 t:=by unfold d112 d129 d250; ring
lemma i47(t:ℝ):t * (1 - d170 t) + (1 - d189 t)=d73 t:=by unfold d170 d189 d73; ring
lemma i48(t:ℝ):t * 0 + (1 - d170 t)=d28 t:=by unfold d170 d28; ring
lemma i49(t:ℝ):t * (1 - d250 t) + 0=d124 t:=by unfold d124 d250; ring
lemma i50(t:ℝ):t * (1 - d73 t) + (1 - d2 t)=d154 t:=by unfold d154 d2 d73; ring
lemma i51(t:ℝ):t * (1 - d28 t) + (1 - d73 t)=d142 t:=by unfold d142 d28 d73; ring
lemma i52(t:ℝ):t * (1 - d124 t) + (1 - d28 t)=d256 t:=by unfold d124 d256 d28; ring
lemma i53(t:ℝ):t * (1 - d154 t) + (1 - d148 t)=d37 t:=by unfold d148 d154 d37; ring
lemma i54(t:ℝ):t * (1 - d66 t) + (1 - d124 t)=d206 t:=by unfold d124 d206 d66; ring
lemma i55(t:ℝ):t * (1 - d142 t) + (1 - d154 t)=d35 t:=by unfold d142 d154 d35; ring
lemma i56(t:ℝ):t * (1 - d256 t) + (1 - d142 t)=d81 t:=by unfold d142 d256 d81; ring
lemma i57(t:ℝ):t * (1 - d37 t) + (1 - d23 t)=d185 t:=by unfold d185 d23 d37; ring
lemma i58(t:ℝ):t * (1 - d206 t) + (1 - d256 t)=d77 t:=by unfold d206 d256 d77; ring
lemma i59(t:ℝ):t * (1 - d35 t) + (1 - d37 t)=d198 t:=by unfold d198 d35 d37; ring
lemma i60(t:ℝ):t * (1 - d167 t) + (1 - d206 t)=d40 t:=by unfold d167 d206 d40; ring
lemma i61(t:ℝ):t * (1 - d40 t) + (1 - d77 t)=d181 t:=by unfold d181 d40 d77; ring
lemma i62(t:ℝ):t * (1 - d81 t) + (1 - d35 t)=d215 t:=by unfold d215 d35 d81; ring
lemma i63(t:ℝ):t * (1 - d250 t) + 1=d125 t:=by unfold d125 d250; ring
lemma i64(t:ℝ):t * 1 + 1=d212 t:=by unfold d212; ring
lemma i65(t:ℝ):t * (1 - d102 t) + 1=d239 t:=by unfold d102 d239; ring
lemma i66(t:ℝ):t * (1 - d211 t) + (1 - d211 t)=d132 t:=by unfold d132 d211; ring
lemma i67(t:ℝ):t * (1 - d238 t) + (1 - d129 t)=d112 t:=by unfold d112 d129 d238; ring
lemma i68(t:ℝ):t * (1 - d132 t) + (1 - d28 t)=d225 t:=by unfold d132 d225 d28; ring
lemma i69(t:ℝ):t * (1 - d131 t) + (1 - d132 t)=d157 t:=by unfold d131 d132 d157; ring
lemma i70(t:ℝ):t * (1 - d112 t) + (1 - d131 t)=d249 t:=by unfold d112 d131 d249; ring
lemma i71(t:ℝ):t * (1 - d225 t) + (1 - d189 t)=d104 t:=by unfold d104 d189 d225; ring
lemma i72(t:ℝ):t * (1 - d157 t) + (1 - d225 t)=d34 t:=by unfold d157 d225 d34; ring
lemma i73(t:ℝ):t * (1 - d249 t) + (1 - d157 t)=d122 t:=by unfold d122 d157 d249; ring
lemma i74(t:ℝ):t * (1 - d104 t) + (1 - d2 t)=d231 t:=by unfold d104 d2 d231; ring
lemma i75(t:ℝ):t * (1 - d195 t) + (1 - d249 t)=d65 t:=by unfold d195 d249 d65; ring
lemma i76(t:ℝ):t * (1 - d34 t) + (1 - d104 t)=d174 t:=by unfold d104 d174 d34; ring
lemma i77(t:ℝ):t * (1 - d122 t) + (1 - d34 t)=d255 t:=by unfold d122 d255 d34; ring
lemma i78(t:ℝ):t * (1 - d231 t) + (1 - d148 t)=d115 t:=by unfold d115 d148 d231; ring
lemma i79(t:ℝ):t * (1 - d65 t) + (1 - d122 t)=d207 t:=by unfold d122 d207 d65; ring
lemma i80(t:ℝ):t * (1 - d174 t) + (1 - d231 t)=d58 t:=by unfold d174 d231 d58; ring
lemma i81(t:ℝ):t * (1 - d23 t) + (1 - d65 t)=d168 t:=by unfold d168 d23 d65; ring
lemma i82(t:ℝ):t * (1 - d255 t) + (1 - d174 t)=d80 t:=by unfold d174 d255 d80; ring
lemma i83(t:ℝ):t * (1 - d115 t) + (1 - d23 t)=d240 t:=by unfold d115 d23 d240; ring
lemma i84(t:ℝ):t * (1 - d207 t) + (1 - d255 t)=d74 t:=by unfold d207 d255 d74; ring
lemma i85(t:ℝ):t * (1 - d58 t) + (1 - d115 t)=d192 t:=by unfold d115 d192 d58; ring
lemma i86(t:ℝ):t * (1 - d168 t) + (1 - d207 t)=d42 t:=by unfold d168 d207 d42; ring
lemma i87(t:ℝ):t * (1 - d80 t) + (1 - d58 t)=d214 t:=by unfold d214 d58 d80; ring
lemma i88(t:ℝ):t * (1 - d240 t) + (1 - d168 t)=d128 t:=by unfold d128 d168 d240; ring
lemma i89(t:ℝ):t * (1 - d74 t) + (1 - d80 t)=d134 t:=by unfold d134 d74 d80; ring
lemma i90(t:ℝ):t * (1 - d192 t) + (1 - d240 t)=d67 t:=by unfold d192 d240 d67; ring
lemma i91(t:ℝ):t * (1 - d42 t) + (1 - d74 t)=d180 t:=by unfold d180 d42 d74; ring
lemma i92(t:ℝ):t * (1 - d214 t) + (1 - d192 t)=d85 t:=by unfold d192 d214 d85; ring
lemma i93(t:ℝ):t * (1 - d128 t) + (1 - d42 t)=d252 t:=by unfold d128 d252 d42; ring
lemma i94(t:ℝ):t * (1 - d134 t) + (1 - d214 t)=d6 t:=by unfold d134 d214 d6; ring
lemma i95(t:ℝ):t * (1 - d67 t) + (1 - d128 t)=d203 t:=by unfold d128 d203 d67; ring
lemma i96(t:ℝ):t * (1 - d180 t) + (1 - d134 t)=d60 t:=by unfold d134 d180 d60; ring
lemma i97(t:ℝ):t * (1 - d85 t) + (1 - d67 t)=d218 t:=by unfold d218 d67 d85; ring
lemma i98(t:ℝ):t * (1 - d252 t) + (1 - d180 t)=d84 t:=by unfold d180 d252 d84; ring
lemma i99(t:ℝ):t * (1 - d6 t) + (1 - d85 t)=d141 t:=by unfold d141 d6 d85; ring
lemma i100(t:ℝ):t * (1 - d203 t) + (1 - d252 t)=d78 t:=by unfold d203 d252 d78; ring
lemma i101(t:ℝ):t * (1 - d60 t) + (1 - d6 t)=d199 t:=by unfold d199 d6 d60; ring
lemma i102(t:ℝ):t * (1 - d218 t) + (1 - d203 t)=d89 t:=by unfold d203 d218 d89; ring
lemma i103(t:ℝ):t * (1 - d84 t) + (1 - d60 t)=d213 t:=by unfold d213 d60 d84; ring
lemma i104(t:ℝ):t * (1 - d141 t) + (1 - d218 t)=d13 t:=by unfold d13 d141 d218; ring
lemma i105(t:ℝ):t * (1 - d78 t) + (1 - d84 t)=d133 t:=by unfold d133 d78 d84; ring
lemma i106(t:ℝ):t * (1 - d133 t) + (1 - d213 t)=d9 t:=by unfold d133 d213 d9; ring
lemma i107(t:ℝ):t * (1 - d199 t) + (1 - d141 t)=d69 t:=by unfold d141 d199 d69; ring
lemma i108(t:ℝ):t * (1 - d89 t) + (1 - d78 t)=d221 t:=by unfold d221 d78 d89; ring
lemma i109(t:ℝ):t * (1 - d213 t) + (1 - d199 t)=d88 t:=by unfold d199 d213 d88; ring
lemma i110(t:ℝ):t * (1 - d13 t) + (1 - d89 t)=d145 t:=by unfold d13 d145 d89; ring
lemma i111(t:ℝ):t * 1 + (1 - d131 t)=d156 t:=by unfold d131 d156; ring
lemma i112(t:ℝ):t * (1 - d156 t) + (1 - d159 t)=d45 t:=by unfold d156 d159 d45; ring
lemma i113(t:ℝ):t * (1 - d129 t) + (1 - d156 t)=d130 t:=by unfold d129 d130 d156; ring
lemma i114(t:ℝ):t * (1 - d45 t) + (1 - d32 t)=d201 t:=by unfold d201 d32 d45; ring
lemma i115(t:ℝ):t * (1 - d130 t) + (1 - d45 t)=d188 t:=by unfold d130 d188 d45; ring
lemma i116(t:ℝ):t * 0 + (1 - d130 t)=d156 t:=by unfold d130 d156; ring
lemma i117(t:ℝ):t * (1 - d201 t) + (1 - d178 t)=d10 t:=by unfold d10 d178 d201; ring
lemma i118(t:ℝ):t * (1 - d188 t) + (1 - d201 t)=d14 t:=by unfold d14 d188 d201; ring
lemma i119(t:ℝ):t * (1 - d156 t) + (1 - d188 t)=d71 t:=by unfold d156 d188 d71; ring
lemma i120(t:ℝ):t * (1 - d10 t) + (1 - d55 t)=d152 t:=by unfold d10 d152 d55; ring
lemma i121(t:ℝ):t * (1 - d250 t) + (1 - d156 t)=d126 t:=by unfold d126 d156 d250; ring
lemma i122(t:ℝ):t * (1 - d14 t) + (1 - d10 t)=d166 t:=by unfold d10 d14 d166; ring
lemma i123(t:ℝ):t * (1 - d71 t) + (1 - d14 t)=d163 t:=by unfold d14 d163 d71; ring
lemma i124(t:ℝ):t * (1 - d152 t) + (1 - d195 t)=d25 t:=by unfold d152 d195 d25; ring
lemma i125(t:ℝ):t * (1 - d126 t) + (1 - d71 t)=d258 t:=by unfold d126 d258 d71; ring
lemma i126(t:ℝ):t * (1 - d166 t) + (1 - d152 t)=d46 t:=by unfold d152 d166 d46; ring
lemma i127(t:ℝ):t * (1 - d66 t) + (1 - d126 t)=d205 t:=by unfold d126 d205 d66; ring
lemma i128(t:ℝ):t * (1 - d163 t) + (1 - d166 t)=d48 t:=by unfold d163 d166 d48; ring
lemma i129(t:ℝ):t * (1 - d25 t) + (1 - d66 t)=d169 t:=by unfold d169 d25 d66; ring
lemma i130(t:ℝ):t * (1 - d258 t) + (1 - d163 t)=d83 t:=by unfold d163 d258 d83; ring
lemma i131(t:ℝ):t * (1 - d46 t) + (1 - d25 t)=d197 t:=by unfold d197 d25 d46; ring
lemma i132(t:ℝ):t * (1 - d205 t) + (1 - d258 t)=d75 t:=by unfold d205 d258 d75; ring
lemma i133(t:ℝ):t * (1 - d48 t) + (1 - d46 t)=d209 t:=by unfold d209 d46 d48; ring
lemma i134(t:ℝ):t * (1 - d169 t) + (1 - d205 t)=d44 t:=by unfold d169 d205 d44; ring
lemma i135(t:ℝ):t * (1 - d83 t) + (1 - d48 t)=d217 t:=by unfold d217 d48 d83; ring
lemma i136(t:ℝ):t * (1 - d197 t) + (1 - d169 t)=d79 t:=by unfold d169 d197 d79; ring
lemma i137(t:ℝ):t * (1 - d75 t) + (1 - d83 t)=d136 t:=by unfold d136 d75 d83; ring
lemma i138(t:ℝ):t * (1 - d209 t) + (1 - d197 t)=d17 t:=by unfold d17 d197 d209; ring
lemma i139(t:ℝ):t * (1 - d44 t) + (1 - d75 t)=d182 t:=by unfold d182 d44 d75; ring
lemma i140(t:ℝ):t * (1 - d217 t) + (1 - d209 t)=d87 t:=by unfold d209 d217 d87; ring
lemma i141(t:ℝ):t * (1 - d79 t) + (1 - d44 t)=d144 t:=by unfold d144 d44 d79; ring
lemma i142(t:ℝ):t * (1 - d136 t) + (1 - d217 t)=d7 t:=by unfold d136 d217 d7; ring
lemma i143(t:ℝ):t * (1 - d17 t) + (1 - d79 t)=d165 t:=by unfold d165 d17 d79; ring
lemma i144(t:ℝ):t * (1 - d182 t) + (1 - d136 t)=d61 t:=by unfold d136 d182 d61; ring
lemma i145(t:ℝ):t * (1 - d87 t) + (1 - d17 t)=d220 t:=by unfold d17 d220 d87; ring
lemma i146(t:ℝ):t * (1 - d144 t) + (1 - d182 t)=d21 t:=by unfold d144 d182 d21; ring
lemma i147(t:ℝ):t * (1 - d7 t) + (1 - d87 t)=d140 t:=by unfold d140 d7 d87; ring
lemma i148(t:ℝ):t * (1 - d165 t) + (1 - d144 t)=d43 t:=by unfold d144 d165 d43; ring
lemma i149(t:ℝ):t * (1 - d61 t) + (1 - d7 t)=d200 t:=by unfold d200 d61 d7; ring
lemma i150(t:ℝ):t * (1 - d220 t) + (1 - d165 t)=d90 t:=by unfold d165 d220 d90; ring
lemma i151(t:ℝ):t * (1 - d21 t) + (1 - d61 t)=d164 t:=by unfold d164 d21 d61; ring
lemma i152(t:ℝ):t * (1 - d140 t) + (1 - d220 t)=d12 t:=by unfold d12 d140 d220; ring
lemma i153(t:ℝ):t * (1 - d43 t) + (1 - d21 t)=d184 t:=by unfold d184 d21 d43; ring
lemma i154(t:ℝ):t * (1 - d200 t) + (1 - d140 t)=d70 t:=by unfold d140 d200 d70; ring
lemma i155(t:ℝ):t * (1 - d90 t) + (1 - d43 t)=d222 t:=by unfold d222 d43 d90; ring
lemma i156(t:ℝ):t * (1 - d164 t) + (1 - d200 t)=d27 t:=by unfold d164 d200 d27; ring
lemma i157(t:ℝ):t * (1 - d12 t) + (1 - d90 t)=d146 t:=by unfold d12 d146 d90; ring
lemma i158(t:ℝ):t * (1 - d184 t) + (1 - d164 t)=d68 t:=by unfold d164 d184 d68; ring
lemma i159(t:ℝ):t * (1 - d70 t) + (1 - d12 t)=d210 t:=by unfold d12 d210 d70; ring
lemma i160(t:ℝ):t * (1 - d222 t) + (1 - d184 t)=d91 t:=by unfold d184 d222 d91; ring
lemma i161(t:ℝ):t * (1 - d27 t) + (1 - d70 t)=d172 t:=by unfold d172 d27 d70; ring
lemma i162(t:ℝ):t * (1 - d146 t) + (1 - d222 t)=d18 t:=by unfold d146 d18 d222; ring
lemma i163(t:ℝ):t * (1 - d68 t) + (1 - d27 t)=d137 t:=by unfold d137 d27 d68; ring
lemma i164(t:ℝ):t * (1 - d210 t) + (1 - d146 t)=d5 t:=by unfold d146 d210 d5; ring
lemma i165(t:ℝ):t * (1 - d91 t) + (1 - d68 t)=d223 t:=by unfold d223 d68 d91; ring
lemma i166(t:ℝ):t * (1 - d172 t) + (1 - d210 t)=d49 t:=by unfold d172 d210 d49; ring
lemma i167(t:ℝ):t * (1 - d18 t) + (1 - d91 t)=d151 t:=by unfold d151 d18 d91; ring
lemma i168(t:ℝ):t * (1 - d137 t) + (1 - d172 t)=d16 t:=by unfold d137 d16 d172; ring
lemma i169(t:ℝ):t * (1 - d5 t) + (1 - d18 t)=d143 t:=by unfold d143 d18 d5; ring
lemma i170(t:ℝ):t * (1 - d223 t) + (1 - d137 t)=d92 t:=by unfold d137 d223 d92; ring
lemma i171(t:ℝ):t * (1 - d49 t) + (1 - d5 t)=d187 t:=by unfold d187 d49 d5; ring
lemma i172(t:ℝ):t * (1 - d151 t) + (1 - d223 t)=d20 t:=by unfold d151 d20 d223; ring
lemma i173(t:ℝ):t * (1 - d16 t) + (1 - d49 t)=d155 t:=by unfold d155 d16 d49; ring
lemma i174(t:ℝ):t * (1 - d143 t) + (1 - d151 t)=d15 t:=by unfold d143 d15 d151; ring
lemma i175(t:ℝ):t * (1 - d92 t) + (1 - d16 t)=d224 t:=by unfold d16 d224 d92; ring
lemma i176(t:ℝ):t * (1 - d187 t) + (1 - d143 t)=d62 t:=by unfold d143 d187 d62; ring
lemma i177(t:ℝ):t * (1 - d20 t) + (1 - d92 t)=d153 t:=by unfold d153 d20 d92; ring
lemma i178(t:ℝ):t * (1 - d155 t) + (1 - d187 t)=d26 t:=by unfold d155 d187 d26; ring
lemma i179(t:ℝ):t * (1 - d15 t) + (1 - d20 t)=d150 t:=by unfold d15 d150 d20; ring
lemma i180(t:ℝ):t * (1 - d224 t) + (1 - d155 t)=d96 t:=by unfold d155 d224 d96; ring
lemma i181(t:ℝ):t * (1 - d62 t) + (1 - d15 t)=d208 t:=by unfold d15 d208 d62; ring
lemma i182(t:ℝ):t * (1 - d153 t) + (1 - d224 t)=d22 t:=by unfold d153 d22 d224; ring
lemma i183(t:ℝ):t * (1 - d26 t) + (1 - d62 t)=d171 t:=by unfold d171 d26 d62; ring
lemma i184(t:ℝ):t * (1 - d171 t) + (1 - d208 t)=d47 t:=by unfold d171 d208 d47; ring
lemma i185(t:ℝ):t * (1 - d22 t) + (1 - d96 t)=d160 t:=by unfold d160 d22 d96; ring
lemma i186(t:ℝ):t * (1 - d229 t) + 1=d103 t:=by unfold d103 d229; ring
lemma i187(t:ℝ):t * (1 - d102 t) + (1 - d129 t)=d238 t:=by unfold d102 d129 d238; ring
lemma i188(t:ℝ):t * (1 - d94 t) + (1 - d211 t)=d227 t:=by unfold d211 d227 d94; ring
lemma i189(t:ℝ):t * (1 - d238 t) + (1 - d131 t)=d111 t:=by unfold d111 d131 d238; ring
lemma i190(t:ℝ):t * (1 - d227 t) + (1 - d28 t)=d98 t:=by unfold d227 d28 d98; ring
lemma i191(t:ℝ):t * (1 - d159 t) + (1 - d227 t)=d30 t:=by unfold d159 d227 d30; ring
lemma i192(t:ℝ):t * (1 - d111 t) + (1 - d159 t)=d247 t:=by unfold d111 d159 d247; ring
lemma i193(t:ℝ):t * (1 - d247 t) + (1 - d30 t)=d120 t:=by unfold d120 d247 d30; ring
lemma i194(t:ℝ):t * (1 - d211 t) + 1=d95 t:=by unfold d211 d95; ring
lemma i195(t:ℝ):t * 1 + (1 - d129 t)=d211 t:=by unfold d129 d211; ring
lemma i196(t:ℝ):t * (1 - d211 t) + (1 - d131 t)=d93 t:=by unfold d131 d211 d93; ring
lemma i197(t:ℝ):t * (1 - d93 t) + (1 - d159 t)=d226 t:=by unfold d159 d226 d93; ring
lemma i198(t:ℝ):t * (1 - d131 t) + (1 - d93 t)=d158 t:=by unfold d131 d158 d93; ring
lemma i199(t:ℝ):t * (1 - d226 t) + (1 - d32 t)=d97 t:=by unfold d226 d32 d97; ring
lemma i200(t:ℝ):t * (1 - d158 t) + (1 - d226 t)=d33 t:=by unfold d158 d226 d33; ring
lemma i201(t:ℝ):t * (1 - d211 t) + (1 - d158 t)=d29 t:=by unfold d158 d211 d29; ring
lemma i202(t:ℝ):t * (1 - d97 t) + (1 - d178 t)=d232 t:=by unfold d178 d232 d97; ring
lemma i203(t:ℝ):t * (1 - d112 t) + (1 - d211 t)=d248 t:=by unfold d112 d211 d248; ring
lemma i204(t:ℝ):t * (1 - d33 t) + (1 - d97 t)=d175 t:=by unfold d175 d33 d97; ring
lemma i205(t:ℝ):t * (1 - d29 t) + (1 - d33 t)=d191 t:=by unfold d191 d29 d33; ring
lemma i206(t:ℝ):t * (1 - d232 t) + (1 - d55 t)=d105 t:=by unfold d105 d232 d55; ring
lemma i207(t:ℝ):t * (1 - d248 t) + (1 - d29 t)=d121 t:=by unfold d121 d248 d29; ring
lemma i208(t:ℝ):t * (1 - d175 t) + (1 - d232 t)=d51 t:=by unfold d175 d232 d51; ring
lemma i209(t:ℝ):t * (1 - d195 t) + (1 - d248 t)=d64 t:=by unfold d195 d248 d64; ring
lemma i210(t:ℝ):t * (1 - d191 t) + (1 - d175 t)=d1 t:=by unfold d1 d175 d191; ring
lemma i211(t:ℝ):t * (1 - d105 t) + (1 - d195 t)=d241 t:=by unfold d105 d195 d241; ring
lemma i212(t:ℝ):t * (1 - d241 t) + (1 - d64 t)=d116 t:=by unfold d116 d241 d64; ring
lemma i213(t:ℝ):t * (1 - d121 t) + (1 - d191 t)=d259 t:=by unfold d121 d191 d259; ring
lemma i214(t:ℝ):t * (1 - d94 t) + 1=d230 t:=by unfold d230 d94; ring
lemma i215(t:ℝ):t * (1 - d229 t) + (1 - d129 t)=d102 t:=by unfold d102 d129 d229; ring
lemma i216(t:ℝ):t * (1 - d102 t) + (1 - d131 t)=d237 t:=by unfold d102 d131 d237; ring
lemma i217(t:ℝ):t * (1 - d229 t) + (1 - d211 t)=d100 t:=by unfold d100 d211 d229; ring
lemma i218(t:ℝ):t * (1 - d237 t) + (1 - d159 t)=d109 t:=by unfold d109 d159 d237; ring
lemma i219(t:ℝ):t * (1 - d100 t) + (1 - d28 t)=d234 t:=by unfold d100 d234 d28; ring
lemma i220(t:ℝ):t * (1 - d178 t) + (1 - d237 t)=d54 t:=by unfold d178 d237 d54; ring
lemma i221(t:ℝ):t * (1 - d32 t) + (1 - d100 t)=d176 t:=by unfold d100 d176 d32; ring
lemma i222(t:ℝ):t * (1 - d109 t) + (1 - d32 t)=d245 t:=by unfold d109 d245 d32; ring
lemma i223(t:ℝ):t * (1 - d234 t) + (1 - d189 t)=d114 t:=by unfold d114 d189 d234; ring
lemma i224(t:ℝ):t * (1 - d54 t) + (1 - d109 t)=d196 t:=by unfold d109 d196 d54; ring
lemma i225(t:ℝ):t * (1 - d176 t) + (1 - d234 t)=d57 t:=by unfold d176 d234 d57; ring
lemma i226(t:ℝ):t * (1 - d2 t) + (1 - d54 t)=d149 t:=by unfold d149 d2 d54; ring
lemma i227(t:ℝ):t * (1 - d245 t) + (1 - d176 t)=d119 t:=by unfold d119 d176 d245; ring
lemma i228(t:ℝ):t * (1 - d114 t) + (1 - d2 t)=d243 t:=by unfold d114 d2 d243; ring
lemma i229(t:ℝ):t * (1 - d196 t) + (1 - d245 t)=d63 t:=by unfold d196 d245 d63; ring
lemma i230(t:ℝ):t * (1 - d57 t) + (1 - d114 t)=d193 t:=by unfold d114 d193 d57; ring
lemma i231(t:ℝ):t * (1 - d149 t) + (1 - d196 t)=d24 t:=by unfold d149 d196 d24; ring
lemma i232(t:ℝ):t * (1 - d119 t) + (1 - d57 t)=d254 t:=by unfold d119 d254 d57; ring
lemma i233(t:ℝ):t * (1 - d243 t) + (1 - d149 t)=d127 t:=by unfold d127 d149 d243; ring
lemma i234(t:ℝ):t * (1 - d127 t) + (1 - d24 t)=d253 t:=by unfold d127 d24 d253; ring
lemma i235(t:ℝ):t * (1 - d211 t) + (1 - d129 t)=d94 t:=by unfold d129 d211 d94; ring
lemma i236(t:ℝ):t * (1 - d94 t) + (1 - d131 t)=d228 t:=by unfold d131 d228 d94; ring
lemma i237(t:ℝ):t * (1 - d228 t) + (1 - d159 t)=d99 t:=by unfold d159 d228 d99; ring
lemma i238(t:ℝ):t * (1 - d159 t) + (1 - d228 t)=d31 t:=by unfold d159 d228 d31; ring
lemma i239(t:ℝ):t * (1 - d99 t) + (1 - d32 t)=d233 t:=by unfold d233 d32 d99; ring
lemma i240(t:ℝ):t * (1 - d238 t) + (1 - d211 t)=d110 t:=by unfold d110 d211 d238; ring
lemma i241(t:ℝ):t * (1 - d31 t) + (1 - d99 t)=d179 t:=by unfold d179 d31 d99; ring
lemma i242(t:ℝ):t * (1 - d28 t) + (1 - d31 t)=d190 t:=by unfold d190 d28 d31; ring
lemma i243(t:ℝ):t * (1 - d233 t) + (1 - d178 t)=d106 t:=by unfold d106 d178 d233; ring
lemma i244(t:ℝ):t * (1 - d110 t) + (1 - d28 t)=d246 t:=by unfold d110 d246 d28; ring
lemma i245(t:ℝ):t * (1 - d179 t) + (1 - d233 t)=d52 t:=by unfold d179 d233 d52; ring
lemma i246(t:ℝ):t * (1 - d55 t) + (1 - d110 t)=d194 t:=by unfold d110 d194 d55; ring
lemma i247(t:ℝ):t * (1 - d190 t) + (1 - d179 t)=d4 t:=by unfold d179 d190 d4; ring
lemma i248(t:ℝ):t * (1 - d106 t) + (1 - d55 t)=d242 t:=by unfold d106 d242 d55; ring
lemma i249(t:ℝ):t * (1 - d242 t) + (1 - d194 t)=d117 t:=by unfold d117 d194 d242; ring
lemma i250(t:ℝ):t * (1 - d94 t) + (1 - d129 t)=d229 t:=by unfold d129 d229 d94; ring
lemma i251(t:ℝ):t * (1 - d229 t) + (1 - d131 t)=d101 t:=by unfold d101 d131 d229; ring
lemma i252(t:ℝ):t * (1 - d101 t) + (1 - d159 t)=d235 t:=by unfold d101 d159 d235; ring
lemma i253(t:ℝ):t * (1 - d102 t) + (1 - d211 t)=d236 t:=by unfold d102 d211 d236; ring
lemma i254(t:ℝ):t * (1 - d32 t) + (1 - d101 t)=d177 t:=by unfold d101 d177 d32; ring
lemma i255(t:ℝ):t * (1 - d235 t) + (1 - d32 t)=d107 t:=by unfold d107 d235 d32; ring
lemma i256(t:ℝ):t * (1 - d236 t) + (1 - d28 t)=d108 t:=by unfold d108 d236 d28; ring
lemma i257(t:ℝ):t * (1 - d177 t) + (1 - d235 t)=d56 t:=by unfold d177 d235 d56; ring
lemma i258(t:ℝ):t * (1 - d178 t) + (1 - d236 t)=d53 t:=by unfold d178 d236 d53; ring
lemma i259(t:ℝ):t * (1 - d189 t) + (1 - d177 t)=d3 t:=by unfold d177 d189 d3; ring
lemma i260(t:ℝ):t * (1 - d107 t) + (1 - d178 t)=d244 t:=by unfold d107 d178 d244; ring
lemma i261(t:ℝ):t * (1 - d244 t) + (1 - d53 t)=d118 t:=by unfold d118 d244 d53; ring
lemma e0{x:ℝ}(h0:(5/19:ℝ)≤x)(h1:x≤(10/21:ℝ)):0 < d65 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d65]
 have hx:0<x-(5/19):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d65]
 have hy:0<(10/21)-x:=by linarith
 rw[show d65 x=((920516098263367914:ℝ)/(5^7*17^7:ℝ))*((10/21)-x)^7+((5973817237816549653:ℝ)/(5^7*17^7:ℝ))*(x-(5/19))*((10/21)-x)^6+((16557987438341735274:ℝ)/(5^7*17^7:ℝ))*(x-(5/19))^2*((10/21)-x)^5+((5076287822749222863:ℝ)/(5^6*17^7:ℝ))*(x-(5/19))^3*((10/21)-x)^4+((4640294716845258618:ℝ)/(5^6*17^7:ℝ))*(x-(5/19))^4*((10/21)-x)^3+((12615209064620090019:ℝ)/(5^7*17^7:ℝ))*(x-(5/19))^5*((10/21)-x)^2+((3760069840575319803:ℝ)/(5^7*17^7:ℝ))*(x-(5/19))^6*((10/21)-x)+((7*19^7*75011903:ℝ)/(5^7*17^7:ℝ))*(x-(5/19))^7 by unfold d65;ring]
 positivity
lemma e1{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(7/15:ℝ)):0 < d257 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d257]
 have hy:0<(7/15)-x:=by linarith
 rw[show d257 x=((3^9*5^9:ℝ)/(7^9:ℝ))*((7/15)-x)^9+((292169531250:ℝ)/(7^9:ℝ))*(x-0)*((7/15)-x)^8+((3^7*5^9*233:ℝ)/(7^9:ℝ))*(x-0)^2*((7/15)-x)^7+((288456187500:ℝ)/(7^8:ℝ))*(x-0)^3*((7/15)-x)^6+((390084862500:ℝ)/(7^8:ℝ))*(x-0)^4*((7/15)-x)^5+((370267503750:ℝ)/(7^8:ℝ))*(x-0)^5*((7/15)-x)^4+((249045057000:ℝ)/(7^8:ℝ))*(x-0)^6*((7/15)-x)^3+((800524133550:ℝ)/(7^9:ℝ))*(x-0)^7*((7/15)-x)^2+((225270390585:ℝ)/(7^9:ℝ))*(x-0)^8*((7/15)-x)+((29159895892:ℝ)/(7^9:ℝ))*(x-0)^9 by unfold d257;ring]
 positivity
lemma e2{x:ℝ}(h0:(5/19:ℝ)≤x)(h1:x≤(2/5:ℝ)):0 < d60 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d60]
 have hx:0<x-(5/19):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d60]
 have hy:0<(2/5)-x:=by linarith
 rw[show d60 x=((52175279029257812500:ℝ)/(13^10:ℝ))*((2/5)-x)^10+((526089381296224609375:ℝ)/(13^10:ℝ))*(x-(5/19))*((2/5)-x)^9+((2377587947640873046875:ℝ)/(13^10:ℝ))*(x-(5/19))^2*((2/5)-x)^8+((6333866166706806484375:ℝ)/(13^10:ℝ))*(x-(5/19))^3*((2/5)-x)^7+((10998497107343487406250:ℝ)/(13^10:ℝ))*(x-(5/19))^4*((2/5)-x)^6+((12985614938262667818750:ℝ)/(13^10:ℝ))*(x-(5/19))^5*((2/5)-x)^5+((10535221082496904926250:ℝ)/(13^10:ℝ))*(x-(5/19))^6*((2/5)-x)^4+((5783808850328117305250:ℝ)/(13^10:ℝ))*(x-(5/19))^7*((2/5)-x)^3+((2048849233564156052825:ℝ)/(13^10:ℝ))*(x-(5/19))^8*((2/5)-x)^2+((420652872214856744910:ℝ)/(13^10:ℝ))*(x-(5/19))^9*((2/5)-x)+((3*5*19^10*409951:ℝ)/(13^10:ℝ))*(x-(5/19))^10 by unfold d60;ring]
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
lemma e4{x:ℝ}(h0:(11/31:ℝ)≤x)(h1:x≤(13/33:ℝ)):1 < d145 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d145]
 have hx:0<x-(11/31):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d145]
 have hy:0<(13/33)-x:=by linarith
 have hP:0<d145 x - 1:=by
  rw[show d145 x - 1=((3^14*11^14*229*1425427*1943274283:ℝ)/(2^41*5^14:ℝ))*((13/33)-x)^14+((3^14*11^13*31*13453293571492150153:ℝ)/(2^40*5^14:ℝ))*(x-(11/31))*((13/33)-x)^13+((3^13*11^12*31^2*357457455961087270937:ℝ)/(2^41*5^14:ℝ))*(x-(11/31))^2*((13/33)-x)^12+((3^11*11^11*31^3*397*33575279*128433958201:ℝ)/(2^39*5^14:ℝ))*(x-(11/31))^3*((13/33)-x)^11+((3^10*11^10*31^4*353*5563*13757252311368271:ℝ)/(2^41*5^14:ℝ))*(x-(11/31))^4*((13/33)-x)^10+((3^9*11^9*31^5*13903*2625677009452157459:ℝ)/(2^40*5^14:ℝ))*(x-(11/31))^5*((13/33)-x)^9+((3^8*11^8*31^6*407011993*349925394651211:ℝ)/(2^41*5^14:ℝ))*(x-(11/31))^6*((13/33)-x)^8+((3^7*11^7*13*17*31^7*383*304420926947294359:ℝ)/(2^38*5^14:ℝ))*(x-(11/31))^7*((13/33)-x)^7+((3^6*11^6*31^8*224021463228045846774247:ℝ)/(2^41*5^14:ℝ))*(x-(11/31))^8*((13/33)-x)^6+((3^11*11^5*31^9*311*701*574955284733143:ℝ)/(2^40*5^14:ℝ))*(x-(11/31))^9*((13/33)-x)^5+((3^4*11^4*31^10*191*578626066486627192471:ℝ)/(2^41*5^14:ℝ))*(x-(11/31))^10*((13/33)-x)^4+((3^3*11^4*31^11*67*167*1637*59744994257321:ℝ)/(2^39*5^14:ℝ))*(x-(11/31))^11*((13/33)-x)^3+((3^3*11^2*31^12*353*332989*40582337104489:ℝ)/(2^41*5^14:ℝ))*(x-(11/31))^12*((13/33)-x)^2+((3*11*31^13*2161*7243*83073626136313:ℝ)/(2^40*5^14:ℝ))*(x-(11/31))^13*((13/33)-x)+((31^14*218210295337231652281:ℝ)/(2^41*5^14:ℝ))*(x-(11/31))^14 by unfold d145;ring]
  positivity
 linarith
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
lemma e8{x:ℝ}(h0:(22/51:ℝ)≤x)(h1:x≤(29/62:ℝ)):1 < d214 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d214]
 have hx:0<x-(22/51):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d214]
 have hy:0<(29/62)-x:=by linarith
 have hP:0<d214 x - 1:=by
  rw[show d214 x - 1=((2^12*11*31^11*71*9248755218203:ℝ)/(5^11*23^11:ℝ))*((29/62)-x)^11+((2^10*3*7*17*31^10*239762103295712951:ℝ)/(5^11*23^11:ℝ))*(x-(22/51))*((29/62)-x)^10+((2^11*3^2*17^2*31^9*979712124087576041:ℝ)/(5^10*23^11:ℝ))*(x-(22/51))^2*((29/62)-x)^9+((620311947699067277832991726631361897984:ℝ)/(5^10*23^11:ℝ))*(x-(22/51))^3*((29/62)-x)^8+((1669675901517434309771644785945313377408:ℝ)/(5^10*23^11:ℝ))*(x-(22/51))^4*((29/62)-x)^7+((14808568611203736386350685336958801926016:ℝ)/(5^11*23^11:ℝ))*(x-(22/51))^5*((29/62)-x)^6+((18050151803054932922156566492953499844256:ℝ)/(5^11*23^11:ℝ))*(x-(22/51))^6*((29/62)-x)^5+((3059402185937596601904360800034312244368:ℝ)/(5^10*23^11:ℝ))*(x-(22/51))^7*((29/62)-x)^4+((1779211117238826029548013705346072623784:ℝ)/(5^10*23^11:ℝ))*(x-(22/51))^8*((29/62)-x)^3+((679357900396844732547862923256619306868:ℝ)/(5^10*23^11:ℝ))*(x-(22/51))^9*((29/62)-x)^2+((768846800601223708550151971965017419298:ℝ)/(5^11*23^11:ℝ))*(x-(22/51))^10*((29/62)-x)+((3^12*17^11*29*327721*452510696269:ℝ)/(5^11*23^11:ℝ))*(x-(22/51))^11 by unfold d214;ring]
  positivity
 linarith
lemma e9{x:ℝ}(h0:(2/13:ℝ)≤x)(h1:x≤(11/38:ℝ)):0 < d70 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d70]
 have hx:0<x-(2/13):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d70]
 have hy:0<(11/38)-x:=by linarith
 rw[show d70 x=((2^12*3*19^12*5257385310883:ℝ)/(67^12:ℝ))*((11/38)-x)^12+((2^13*3*13*19^11*6701*65809*102547:ℝ)/(67^12:ℝ))*(x-(2/13))*((11/38)-x)^11+((2^15*13^2*19^10*419*637979128079:ℝ)/(67^12:ℝ))*(x-(2/13))^2*((11/38)-x)^10+((29622477029925380244423887151096832:ℝ)/(67^12:ℝ))*(x-(2/13))^3*((11/38)-x)^9+((2^10*13^4*19^8*253241071*517502473:ℝ)/(67^12:ℝ))*(x-(2/13))^4*((11/38)-x)^8+((2^9*13^5*19^7*57653*143629*71998547:ℝ)/(67^12:ℝ))*(x-(2/13))^5*((11/38)-x)^7+((114275925871440631474008425819566080:ℝ)/(67^12:ℝ))*(x-(2/13))^6*((11/38)-x)^6+((93885408565668362408674248454764832:ℝ)/(67^12:ℝ))*(x-(2/13))^7*((11/38)-x)^5+((55555136146122123894601900757719696:ℝ)/(67^12:ℝ))*(x-(2/13))^8*((11/38)-x)^4+((22971069269236119867612859950994256:ℝ)/(67^12:ℝ))*(x-(2/13))^9*((11/38)-x)^3+((6250181099435490718576957590039032:ℝ)/(67^12:ℝ))*(x-(2/13))^10*((11/38)-x)^2+((991725523428399769868086757011678:ℝ)/(67^12:ℝ))*(x-(2/13))^11*((11/38)-x)+((67734931461837571112975716293735:ℝ)/(67^12:ℝ))*(x-(2/13))^12 by unfold d70;ring]
 positivity
lemma e10{x:ℝ}(h0:(5/19:ℝ)≤x)(h1:x≤(2/5:ℝ)):0 < d218 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d218]
 have hx:0<x-(5/19):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d218]
 have hy:0<(2/5)-x:=by linarith
 rw[show d218 x=((2665418582038101806640625:ℝ)/(13^12:ℝ))*((2/5)-x)^13+((34602786517283958007812500:ℝ)/(13^12:ℝ))*(x-(5/19))*((2/5)-x)^12+((207734081114879642529296875:ℝ)/(13^12:ℝ))*(x-(5/19))^2*((2/5)-x)^11+((763842542353276729482421875:ℝ)/(13^12:ℝ))*(x-(5/19))^3*((2/5)-x)^10+((1920054167843667468388671875:ℝ)/(13^12:ℝ))*(x-(5/19))^4*((2/5)-x)^9+((3485756108693783055892187500:ℝ)/(13^12:ℝ))*(x-(5/19))^5*((2/5)-x)^8+((4704513099685178509876171875:ℝ)/(13^12:ℝ))*(x-(5/19))^6*((2/5)-x)^7+((4782065979535518979087125000:ℝ)/(13^12:ℝ))*(x-(5/19))^7*((2/5)-x)^6+((3663326127178650199826287500:ℝ)/(13^12:ℝ))*(x-(5/19))^8*((2/5)-x)^5+((5^4*19^9*293*16889*2094377:ℝ)/(13^12:ℝ))*(x-(5/19))^9*((2/5)-x)^4+((2*3*5^3*19^10*187894681813:ℝ)/(13^12:ℝ))*(x-(5/19))^10*((2/5)-x)^3+((245163806006865071988126850:ℝ)/(13^12:ℝ))*(x-(5/19))^11*((2/5)-x)^2+((2^3*5*19^12*1129*428471:ℝ)/(13^12:ℝ))*(x-(5/19))^12*((2/5)-x)+((11*19^13*578693:ℝ)/(13^11:ℝ))*(x-(5/19))^13 by unfold d218;ring]
 positivity
lemma e11{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(13/28:ℝ)):0 < d167 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d167]
 have hy:0<(13/28)-x:=by linarith
 rw[show d167 x=((2^13*7^6:ℝ)/(13^6:ℝ))*(x-0)*((13/28)-x)^6+((4887744512:ℝ)/(13^6:ℝ))*(x-0)^2*((13/28)-x)^5+((10709151488:ℝ)/(13^6:ℝ))*(x-0)^3*((13/28)-x)^4+((12704259008:ℝ)/(13^6:ℝ))*(x-0)^4*((13/28)-x)^3+((8636873280:ℝ)/(13^6:ℝ))*(x-0)^5*((13/28)-x)^2+((3112820088:ℝ)/(13^6:ℝ))*(x-0)^6*((13/28)-x)+((530168884:ℝ)/(13^6:ℝ))*(x-0)^7 by unfold d167;ring]
 positivity
lemma e12{x:ℝ}(h0:(1/4:ℝ)≤x)(h1:x≤(7/26:ℝ)):0 < d151 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d151]
 have hx:0<x-(1/4):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d151]
 have hy:0<(7/26)-x:=by linarith
 rw[show d151 x=2^2*13^16*19*19275983*((7/26)-x)^16+2^2*3*13^15*25563523621*(x-(1/4))*((7/26)-x)^15+2^3*5*13^14*752875221823*(x-(1/4))^2*((7/26)-x)^14+557237090859295463763827606640*(x-(1/4))^3*((7/26)-x)^13+1824032361170508046420815444960*(x-(1/4))^4*((7/26)-x)^12+4409788456678574521872433933248*(x-(1/4))^5*((7/26)-x)^11+8145109655107584835133465664384*(x-(1/4))^6*((7/26)-x)^10+2^8*13^9*4318860989494038679*(x-(1/4))^7*((7/26)-x)^9+2^9*13^8*733*43420345077133987*(x-(1/4))^8*((7/26)-x)^8+11909246095342608458405405934592*(x-(1/4))^9*((7/26)-x)^7+8403586197764884489758838343680*(x-(1/4))^10*((7/26)-x)^6+4621299484738246365782069497856*(x-(1/4))^11*((7/26)-x)^5+1941562009297272298352468795392*(x-(1/4))^12*((7/26)-x)^4+602452444132726398022520750080*(x-(1/4))^13*((7/26)-x)^3+130204593292230060628119027712*(x-(1/4))^14*((7/26)-x)^2+17511759831929603254355820544*(x-(1/4))^15*((7/26)-x)+1104149779333563985846206464*(x-(1/4))^16 by unfold d151;ring]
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
lemma e18{x:ℝ}(h0:(5/19:ℝ)≤x)(h1:x≤(11/31:ℝ)):1 < d9 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d9]
 have hx:0<x-(5/19):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d9]
 have hy:0<(11/31)-x:=by linarith
 have hP:0<d9 x - 1:=by
  rw[show d9 x - 1=((5^2*31^11*3643*5869*26407:ℝ)/(2^11*3^33:ℝ))*((11/31)-x)^11+((5*19*31^10*151*565361*658139:ℝ)/(2^11*3^33:ℝ))*(x-(5/19))*((11/31)-x)^10+((5*19^2*31^9*251^2*1109*7062571:ℝ)/(2^11*3^33:ℝ))*(x-(5/19))^2*((11/31)-x)^9+((5*19^3*31^8*631*1336274889371:ℝ)/(2^11*3^32:ℝ))*(x-(5/19))^3*((11/31)-x)^8+((5*19^4*31^7*53*26423*1000797737:ℝ)/(2^10*3^32:ℝ))*(x-(5/19))^4*((11/31)-x)^7+((19^5*31^6*821*19277154404251:ℝ)/(2^10*3^32:ℝ))*(x-(5/19))^5*((11/31)-x)^6+((19^6*31^5*24650077899209177:ℝ)/(2^10*3^32:ℝ))*(x-(5/19))^6*((11/31)-x)^5+((19^7*31^4*1289*46073*441400657:ℝ)/(2^10*3^32:ℝ))*(x-(5/19))^7*((11/31)-x)^4+((19^8*31^3*36583940045703367:ℝ)/(2^11*3^32:ℝ))*(x-(5/19))^8*((11/31)-x)^3+((19^9*31^2*83*811*1847*368623459:ℝ)/(2^11*3^33:ℝ))*(x-(5/19))^9*((11/31)-x)^2+((19^10*31*9077923529535407:ℝ)/(2^11*3^33:ℝ))*(x-(5/19))^10*((11/31)-x)+((5*11*17*19^11*521*521720281:ℝ)/(2^11*3^33:ℝ))*(x-(5/19))^11 by unfold d9;ring]
  positivity
 linarith
lemma e19{x:ℝ}(h0:(7/27:ℝ)≤x)(h1:x≤(4/15:ℝ)):1 < d153 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d153]
 have hx:0<x-(7/27):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d153]
 have hy:0<(4/15)-x:=by linarith
 have hP:0<d153 x - 1:=by
  rw[show d153 x - 1=1251783355908343130640129089355468750*((4/15)-x)^18+39835302149377528990137123870849609375*(x-(7/27))*((4/15)-x)^17+486842121998944141115532535400390625000*(x-(7/27))^2*((4/15)-x)^16+3393361219479605399270973768035888671875*(x-(7/27))^3*((4/15)-x)^15+15736912486808999965309789988818359375000*(x-(7/27))^4*((4/15)-x)^14+52562695769909257904409298929104003906250*(x-(7/27))^5*((4/15)-x)^13+3^13*5^12*919*77347*2385983*2006292886817*(x-(7/27))^6*((4/15)-x)^12+259114593753272455738083234109191357421875*(x-(7/27))^7*((4/15)-x)^11+3^17*5^10*14693059*42665927*506853113513*(x-(7/27))^8*((4/15)-x)^10+494995057731095148093053924480002781250000*(x-(7/27))^9*((4/15)-x)^9+3^21*5^8*7*827*209549*98981010792322277*(x-(7/27))^10*((4/15)-x)^8+389889964523776772163554636081641259062500*(x-(7/27))^11*((4/15)-x)^7+3^25*5^6*17077*54251*5622901*3579734527*(x-(7/27))^12*((4/15)-x)^6+3^27*5^5*59*28087*55631*117163*477822703*(x-(7/27))^13*((4/15)-x)^5+47177766390768641474374035240788620805625*(x-(7/27))^14*((4/15)-x)^4+3^31*5^3*89*151*857*15131184595641781*(x-(7/27))^15*((4/15)-x)^3+2^4*3^33*5^2*709*249163487*6843004141*(x-(7/27))^16*((4/15)-x)^2+2*3^35*5*28187129*23813390573779*(x-(7/27))^17*((4/15)-x)+2^3*3^37*19*137*2106645696859199*(x-(7/27))^18 by unfold d153;ring]
  positivity
 linarith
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
lemma e22{x:ℝ}(h0:(1/4:ℝ)≤x)(h1:x≤(7/26:ℝ)):0 < d5 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d5]
 have hx:0<x-(1/4):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d5]
 have hy:0<(7/26)-x:=by linarith
 rw[show d5 x=2*13^14*19*41*101921*((7/26)-x)^14+2^3*13^13*3599804993*(x-(1/4))*((7/26)-x)^13+2^3*5^2*13^12*12123088447*(x-(1/4))^2*((7/26)-x)^12+2^9*13^11*173*12457*113837*(x-(1/4))^3*((7/26)-x)^11+616644915282859693865346400*(x-(1/4))^4*((7/26)-x)^10+2^7*13^9*3763621*240444797*(x-(1/4))^5*((7/26)-x)^9+1834889138832856857896655744*(x-(1/4))^6*((7/26)-x)^8+2088031207064207053915508736*(x-(1/4))^7*((7/26)-x)^7+1818927105003577681155809792*(x-(1/4))^8*((7/26)-x)^6+1207052615802129174433052672*(x-(1/4))^9*((7/26)-x)^5+600657620540056764367661056*(x-(1/4))^10*((7/26)-x)^4+217345299533321433785106432*(x-(1/4))^11*((7/26)-x)^3+54058969688054873899016192*(x-(1/4))^12*((7/26)-x)^2+8272745368413368862343168*(x-(1/4))^13*((7/26)-x)+587666077027135016566784*(x-(1/4))^14 by unfold d5;ring]
 positivity
lemma e23{x:ℝ}(h0:(8/23:ℝ)≤x)(h1:x≤(14/37:ℝ)):0 < d254 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d254]
 have hx:0<x-(8/23):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d254]
 have hy:0<(14/37)-x:=by linarith
 rw[show d254 x=((3*11*37^9*223*383*263423:ℝ)/(2^9*13^9:ℝ))*((14/37)-x)^9+((3*11*23*37^8*326359458947:ℝ)/(2^9*13^9:ℝ))*(x-(8/23))*((14/37)-x)^8+((17*23^2*37^7*1021577491673:ℝ)/(2^7*13^9:ℝ))*(x-(8/23))^2*((14/37)-x)^7+((2040877433162143213801150509:ℝ)/(2^7*13^9:ℝ))*(x-(8/23))^3*((14/37)-x)^6+((6143392862456896230401678857:ℝ)/(2^8*13^9:ℝ))*(x-(8/23))^4*((14/37)-x)^5+((6167342939431980498878400539:ℝ)/(2^8*13^9:ℝ))*(x-(8/23))^5*((14/37)-x)^4+((7*23^6*37^3*39338484206599:ℝ)/(2^7*13^9:ℝ))*(x-(8/23))^6*((14/37)-x)^3+((889292251405179409255737801:ℝ)/(2^7*13^9:ℝ))*(x-(8/23))^7*((14/37)-x)^2+((3*23^8*37*1493*68896298929:ℝ)/(2^9*13^9:ℝ))*(x-(8/23))^8*((14/37)-x)+((5^2*19*23^9*116814219073:ℝ)/(2^9*13^9:ℝ))*(x-(8/23))^9 by unfold d254;ring]
 positivity
lemma e24{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):1 < d113 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 have hP:0<d113 x - 1:=by
  rw[show d113 x - 1=32*(x-0)*((1/2)-x)^5+144*(x-0)^2*((1/2)-x)^4+264*(x-0)^3*((1/2)-x)^3+244*(x-0)^4*((1/2)-x)^2+114*(x-0)^5*((1/2)-x)+21*(x-0)^6 by unfold d113;ring]
  positivity
 linarith
lemma e25{x:ℝ}(h0:(1/4:ℝ)≤x)(h1:x<(1/2:ℝ)):0 < d104 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d104]
 have hx:0<x-(1/4):=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d104 x=187*((1/2)-x)^4+700*(x-(1/4))*((1/2)-x)^3+960*(x-(1/4))^2*((1/2)-x)^2+528*(x-(1/4))^3*((1/2)-x)+80*(x-(1/4))^4 by unfold d104;ring]
 positivity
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
lemma e28{x:ℝ}(h0:(1/4:ℝ)≤x)(h1:x≤(14/37:ℝ)):0 < d57 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d57]
 have hx:0<x-(1/4):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d57]
 have hy:0<(14/37)-x:=by linarith
 rw[show d57 x=((37376392823:ℝ)/(19^5:ℝ))*((14/37)-x)^5+((196816891576:ℝ)/(19^5:ℝ))*(x-(1/4))*((14/37)-x)^4+((408200775504:ℝ)/(19^5:ℝ))*(x-(1/4))^2*((14/37)-x)^3+((417145646272:ℝ)/(19^5:ℝ))*(x-(1/4))^3*((14/37)-x)^2+((210031171328:ℝ)/(19^5:ℝ))*(x-(1/4))^4*((14/37)-x)+((41633421312:ℝ)/(19^5:ℝ))*(x-(1/4))^5 by unfold d57;ring]
 positivity
lemma e29{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d177 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d177 x=16*((1/2)-x)^4+48*(x-0)*((1/2)-x)^3+56*(x-0)^2*((1/2)-x)^2+26*(x-0)^3*((1/2)-x)+6*(x-0)^4 by unfold d177;ring]
 positivity
lemma e30{x:ℝ}(h0:(13/40:ℝ)≤x)(h1:x≤(4003/12000:ℝ)):1 < d258 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d258]
 have hx:0<x-(13/40):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d258]
 have hy:0<(4003/12000)-x:=by linarith
 have hP:0<d258 x - 1:=by
  rw[show d258 x - 1=((2^18*3^9*5^18*7*11*13*17*23768749:ℝ)/(103^9:ℝ))*((4003/12000)-x)^9+((2^16*3^9*5^16*461*2288011501709:ℝ)/(103^9:ℝ))*(x-(13/40))*((4003/12000)-x)^8+((2^16*3^8*5^14*107*257443*19060316399:ℝ)/(103^9:ℝ))*(x-(13/40))^2*((4003/12000)-x)^7+((2^14*3^6*5^12*1543586583621154676543:ℝ)/(103^9:ℝ))*(x-(13/40))^3*((4003/12000)-x)^6+((8693306110222316039859665940000000000:ℝ)/(103^9:ℝ))*(x-(13/40))^4*((4003/12000)-x)^5+((10647707981502005874555915349800000000:ℝ)/(103^9:ℝ))*(x-(13/40))^5*((4003/12000)-x)^4+((8409903378097002856110860960844000000:ℝ)/(103^9:ℝ))*(x-(13/40))^6*((4003/12000)-x)^3+((4169928314844938452410045998908920000:ℝ)/(103^9:ℝ))*(x-(13/40))^7*((4003/12000)-x)^2+((1184813701370785881563857615025159100:ℝ)/(103^9:ℝ))*(x-(13/40))^8*((4003/12000)-x)+((147561785323379744779408350989483683:ℝ)/(103^9:ℝ))*(x-(13/40))^9 by unfold d258;ring]
  positivity
 linarith
lemma e31{x:ℝ}(h0:(5/19:ℝ)≤x)(h1:x≤(29/62:ℝ)):0 < d192 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d192]
 have hx:0<x-(5/19):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d192]
 have hy:0<(29/62)-x:=by linarith
 rw[show d192 x=((1150539039962411840:ℝ)/(241^6:ℝ))*((29/62)-x)^6+((7496189591393098624:ℝ)/(241^6:ℝ))*(x-(5/19))*((29/62)-x)^5+((20394233458198097616:ℝ)/(241^6:ℝ))*(x-(5/19))^2*((29/62)-x)^4+((30101292294989357888:ℝ)/(241^6:ℝ))*(x-(5/19))^3*((29/62)-x)^3+((25856494260937727804:ℝ)/(241^6:ℝ))*(x-(5/19))^4*((29/62)-x)^2+((12479655366717794058:ℝ)/(241^6:ℝ))*(x-(5/19))^5*((29/62)-x)+((2677046077566885956:ℝ)/(241^6:ℝ))*(x-(5/19))^6 by unfold d192;ring]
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
lemma e34{x:ℝ}(h0:(8/23:ℝ)≤x)(h1:x≤(14/37:ℝ)):0 < d243 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d243]
 have hx:0<x-(8/23):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d243]
 have hy:0<(14/37)-x:=by linarith
 rw[show d243 x=((3*37^7*653*1330001:ℝ)/(2^7*13^7:ℝ))*((14/37)-x)^7+((23*37^6*29458488791:ℝ)/(2^7*13^7:ℝ))*(x-(8/23))*((14/37)-x)^6+((5238156806094918567287:ℝ)/(2^7*13^7:ℝ))*(x-(8/23))^2*((14/37)-x)^5+((8771962207410930863733:ℝ)/(2^7*13^7:ℝ))*(x-(8/23))^3*((14/37)-x)^4+((8817218900959280672401:ℝ)/(2^7*13^7:ℝ))*(x-(8/23))^4*((14/37)-x)^3+((5319704935657035247243:ℝ)/(2^7*13^7:ℝ))*(x-(8/23))^5*((14/37)-x)^2+((23^6*37*325668998233:ℝ)/(2^7*13^7:ℝ))*(x-(8/23))^6*((14/37)-x)+((23^7*1531*49196531:ℝ)/(2^7*13^7:ℝ))*(x-(8/23))^7 by unfold d243;ring]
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
lemma e37{x:ℝ}(h0:(5/19:ℝ)≤x)(h1:x≤(10/21:ℝ)):0 < d231 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d231]
 have hx:0<x-(5/19):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d231]
 have hy:0<(10/21)-x:=by linarith
 rw[show d231 x=((7530526806264:ℝ)/(5^5*17^5:ℝ))*((10/21)-x)^5+((1494565481052:ℝ)/(5^3*17^5:ℝ))*(x-(5/19))*((10/21)-x)^4+((15180319539567:ℝ)/(5^4*17^5:ℝ))*(x-(5/19))^2*((10/21)-x)^3+((15915466295694:ℝ)/(5^4*17^5:ℝ))*(x-(5/19))^3*((10/21)-x)^2+((8735384440713:ℝ)/(5^4*17^5:ℝ))*(x-(5/19))^4*((10/21)-x)+((10172015256019:ℝ)/(5^5*17^5:ℝ))*(x-(5/19))^5 by unfold d231;ring]
 positivity
lemma e38{x:ℝ}(h0:(4003/12000:ℝ)≤x)(h1:x<(1/2:ℝ)):1 < d188 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d188]
 have hx:0<x-(4003/12000):=by linarith
 have hy:0<(1/2)-x:=by linarith
 have hP:0<d188 x - 1:=by
  rw[show d188 x - 1=((72054:ℝ)/(1997^2:ℝ))*((1/2)-x)^2+((48144000:ℝ)/(1997^2:ℝ))*(x-(4003/12000))*((1/2)-x)+((72000000:ℝ)/(1997^2:ℝ))*(x-(4003/12000))^2 by unfold d188;ring]
  positivity
 linarith
lemma e39{x:ℝ}(h0:(7/26:ℝ)≤x)(h1:x≤(11/38:ℝ)):1 < d137 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d137]
 have hx:0<x-(7/26):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d137]
 have hy:0<(11/38)-x:=by linarith
 have hP:0<d137 x - 1:=by
  rw[show d137 x - 1=((7*19^11*8608825450229:ℝ)/(2^11*5^11:ℝ))*((11/38)-x)^11+((13*19^10*23*53*1539636792731:ℝ)/(2^11*5^11:ℝ))*(x-(7/26))*((11/38)-x)^10+((13^2*19^9*43*109*877523881471:ℝ)/(2^11*5^10:ℝ))*(x-(7/26))^2*((11/38)-x)^9+((904180397680534297005402906511:ℝ)/(2^11*5^10:ℝ))*(x-(7/26))^3*((11/38)-x)^8+((1142800255211148226806237318961:ℝ)/(2^10*5^10:ℝ))*(x-(7/26))^4*((11/38)-x)^7+((3^5*13^5*19^7*120552167590397:ℝ)/(2^10*5^11:ℝ))*(x-(7/26))^5*((11/38)-x)^6+((11498806294192229730703759706647:ℝ)/(2^10*5^11:ℝ))*(x-(7/26))^6*((11/38)-x)^5+((13^9*19^4*807337*1706763011:ℝ)/(2^10*5^10:ℝ))*(x-(7/26))^7*((11/38)-x)^4+((2173889332533004760092252742961:ℝ)/(2^11*5^10:ℝ))*(x-(7/26))^8*((11/38)-x)^3+((13^9*19^2*213472703062349329:ℝ)/(2^11*5^10:ℝ))*(x-(7/26))^9*((11/38)-x)^2+((912596317066214092130414927227:ℝ)/(2^11*5^11:ℝ))*(x-(7/26))^10*((11/38)-x)+((91892203096234381732344339887:ℝ)/(2^11*5^11:ℝ))*(x-(7/26))^11 by unfold d137;ring]
  positivity
 linarith
lemma e40{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(13/40:ℝ)):0 < d46 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d46]
 have hy:0<(13/40)-x:=by linarith
 rw[show d46 x=((2^15*5^5:ℝ)/(13^5:ℝ))*((13/40)-x)^5+((445440000:ℝ)/(13^5:ℝ))*(x-0)*((13/40)-x)^4+((822656000:ℝ)/(13^5:ℝ))*(x-0)^2*((13/40)-x)^3+((773630400:ℝ)/(13^5:ℝ))*(x-0)^3*((13/40)-x)^2+((376471360:ℝ)/(13^5:ℝ))*(x-0)^4*((13/40)-x)+((67605240:ℝ)/(13^5:ℝ))*(x-0)^5 by unfold d46;ring]
 positivity
lemma e41{x:ℝ}(h0:(1/4:ℝ)≤x)(h1:x≤(7/27:ℝ)):0 < d208 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d208]
 have hx:0<x-(1/4):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d208]
 have hy:0<(7/27)-x:=by linarith
 rw[show d208 x=2^2*3^48*5^2*7*103*8233*((7/27)-x)^16+2^2*3^48*2397580357*(x-(1/4))*((7/27)-x)^15+2^4*3^43*1103161038767*(x-(1/4))^2*((7/27)-x)^14+2^6*3^40*11*311*20347*504187*(x-(1/4))^3*((7/27)-x)^13+2^8*3^36*7*257*1046681*1238911*(x-(1/4))^4*((7/27)-x)^12+2^12*3^33*31*43*557*12853546247*(x-(1/4))^5*((7/27)-x)^11+2^15*3^30*67*89*163*359*170953879*(x-(1/4))^6*((7/27)-x)^10+2^14*3^27*32635067*142453476281*(x-(1/4))^7*((7/27)-x)^9+2^16*3^24*35668323413562652823*(x-(1/4))^8*((7/27)-x)^8+2^18*3^22*5*263*54813523202393261*(x-(1/4))^9*((7/27)-x)^7+2^21*3^18*280859*1838019213481877*(x-(1/4))^10*((7/27)-x)^6+2^23*3^15*5*2753*139536100128916409*(x-(1/4))^11*((7/27)-x)^5+2^25*3^16*122978489*548065670657*(x-(1/4))^12*((7/27)-x)^4+30275293057131825630832024375787520*(x-(1/4))^13*((7/27)-x)^3+6557364353637278177712438018834432*(x-(1/4))^14*((7/27)-x)^2+883777096546539041274884675076096*(x-(1/4))^15*((7/27)-x)+2^34*511541*50964737*124667581*(x-(1/4))^16 by unfold d208;ring]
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
lemma e46{x:ℝ}(h0:(1/4:ℝ)≤x)(h1:x≤(6/13:ℝ)):0 < d202 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d202]
 have hx:0<x-(1/4):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d202]
 have hy:0<(6/13)-x:=by linarith
 rw[show d202 x=((159655990:ℝ)/(11^5:ℝ))*((6/13)-x)^5+((888132856:ℝ)/(11^5:ℝ))*(x-(1/4))*((6/13)-x)^4+((1976175136:ℝ)/(11^5:ℝ))*(x-(1/4))^2*((6/13)-x)^3+((2267368896:ℝ)/(11^5:ℝ))*(x-(1/4))^3*((6/13)-x)^2+((1392059136:ℝ)/(11^5:ℝ))*(x-(1/4))^4*((6/13)-x)+((383662080:ℝ)/(11^5:ℝ))*(x-(1/4))^5 by unfold d202;ring]
 positivity
lemma e47{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(10/23:ℝ)):0 < d81 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d81]
 have hy:0<(10/23)-x:=by linarith
 rw[show d81 x=((23^10:ℝ)/(2^10*5^10:ℝ))*((10/23)-x)^10+((23^9:ℝ)/(2^7*5^8:ℝ))*(x-0)*((10/23)-x)^9+((3^3*23^8*137:ℝ)/(2^10*5^9:ℝ))*(x-0)^2*((10/23)-x)^8+((23^7*3251:ℝ)/(2^4*5^9:ℝ))*(x-0)^3*((10/23)-x)^7+((23^6*43*91099:ℝ)/(2^9*5^9:ℝ))*(x-0)^4*((10/23)-x)^6+((410546263950863:ℝ)/(2^6*5^10:ℝ))*(x-0)^5*((10/23)-x)^5+((102743416907183:ℝ)/(2^9*5^8:ℝ))*(x-0)^6*((10/23)-x)^4+((2098919764909:ℝ)/(7812500:ℝ))*(x-0)^7*((10/23)-x)^3+((174846060309473:ℝ)/(2^10*5^9:ℝ))*(x-0)^8*((10/23)-x)^2+((3790473947967:ℝ)/(2^7*5^9:ℝ))*(x-0)^9*((10/23)-x)+((9169466274659:ℝ)/(2^10*5^10:ℝ))*(x-0)^10 by unfold d81;ring]
 positivity
lemma e48{x:ℝ}(h0:(5/19:ℝ)≤x)(h1:x≤(10/21:ℝ)):0 < d115 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d115]
 have hx:0<x-(5/19):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d115]
 have hy:0<(10/21)-x:=by linarith
 rw[show d115 x=((2921862285108711:ℝ)/(5^6*17^6:ℝ))*((10/21)-x)^6+((17001437814439911:ℝ)/(5^6*17^6:ℝ))*(x-(5/19))*((10/21)-x)^5+((8215377160485348:ℝ)/(5^5*17^6:ℝ))*(x-(5/19))^2*((10/21)-x)^4+((10455212102999139:ℝ)/(5^5*17^6:ℝ))*(x-(5/19))^3*((10/21)-x)^3+((7274469327861393:ℝ)/(5^5*17^6:ℝ))*(x-(5/19))^4*((10/21)-x)^2+((12685051175624016:ℝ)/(5^6*17^6:ℝ))*(x-(5/19))^5*((10/21)-x)+((19^6*577*58613:ℝ)/(5^6*17^6:ℝ))*(x-(5/19))^6 by unfold d115;ring]
 positivity
lemma e49{x:ℝ}(h0:(1/4:ℝ)≤x)(h1:x≤(14/37:ℝ)):0 < d196 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d196]
 have hx:0<x-(1/4):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d196]
 have hy:0<(14/37)-x:=by linarith
 rw[show d196 x=((2*37^6*1721:ℝ)/(19^6:ℝ))*((14/37)-x)^6+((53830604315788:ℝ)/(19^6:ℝ))*(x-(1/4))*((14/37)-x)^5+((137519457079584:ℝ)/(19^6:ℝ))*(x-(1/4))^2*((14/37)-x)^4+((188390832293184:ℝ)/(19^6:ℝ))*(x-(1/4))^3*((14/37)-x)^3+((145902977173504:ℝ)/(19^6:ℝ))*(x-(1/4))^4*((14/37)-x)^2+((60547111856128:ℝ)/(19^6:ℝ))*(x-(1/4))^5*((14/37)-x)+((10515166187520:ℝ)/(19^6:ℝ))*(x-(1/4))^6 by unfold d196;ring]
 positivity
lemma e50{x:ℝ}(h0:(10/23:ℝ)≤x)(h1:x≤(7/16:ℝ)):0 < d41 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d41]
 have hx:0<x-(10/23):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d41]
 have hy:0<(7/16)-x:=by linarith
 rw[show d41 x=336364552027893661696*((7/16)-x)^8+2690193001628020244480*(x-(10/23))*((7/16)-x)^7+9413135270996822982656*(x-(10/23))^2*((7/16)-x)^6+18821173416945299488768*(x-(10/23))^3*((7/16)-x)^5+23520074433972838662144*(x-(10/23))^4*((7/16)-x)^4+18810928842951572865024*(x-(10/23))^5*((7/16)-x)^3+9402890606925722545152*(x-(10/23))^6*((7/16)-x)^2+2685802366969529142704*(x-(10/23))^7*((7/16)-x)+335632764571143889292*(x-(10/23))^8 by unfold d41;ring]
 positivity
lemma e51{x:ℝ}(h0:(10/23:ℝ)≤x)(h1:x≤(6/13:ℝ)):1 < d216 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d216]
 have hx:0<x-(10/23):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d216]
 have hy:0<(6/13)-x:=by linarith
 have hP:0<d216 x - 1:=by
  rw[show d216 x - 1=((5*13^11*373*37269788081:ℝ)/(2^32:ℝ))*((6/13)-x)^11+((1515387305272691368365077763:ℝ)/(2^32:ℝ))*(x-(10/23))*((6/13)-x)^10+((13^9*23^2*1483337975679503:ℝ)/(2^32:ℝ))*(x-(10/23))^2*((6/13)-x)^9+((27253407074381788591608603845:ℝ)/(2^32:ℝ))*(x-(10/23))^3*((6/13)-x)^8+((29601268916887795302493828497:ℝ)/(2^31:ℝ))*(x-(10/23))^4*((6/13)-x)^7+((44811529636714362346032911183:ℝ)/(2^31:ℝ))*(x-(10/23))^5*((6/13)-x)^6+((48265516671874675705487435987:ℝ)/(2^31:ℝ))*(x-(10/23))^6*((6/13)-x)^5+((37003744389242451513986327541:ℝ)/(2^31:ℝ))*(x-(10/23))^7*((6/13)-x)^4+((39594448478053615462233637057:ℝ)/(2^32:ℝ))*(x-(10/23))^8*((6/13)-x)^3+((3*13^2*23^9*15421704784363:ℝ)/(2^32:ℝ))*(x-(10/23))^9*((6/13)-x)^2+((3*13*23^10*157*11818503157:ℝ)/(2^32:ℝ))*(x-(10/23))^10*((6/13)-x)+((3^2*23^11*8293*4069523:ℝ)/(2^32:ℝ))*(x-(10/23))^11 by unfold d216;ring]
  positivity
 linarith
lemma e52{x:ℝ}(h0:(2/13:ℝ)≤x)(h1:x≤(11/38:ℝ)):0 < d200 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d200]
 have hx:0<x-(2/13):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d200]
 have hy:0<(11/38)-x:=by linarith
 rw[show d200 x=((2^11*19^11*5441*229468189:ℝ)/(67^11:ℝ))*((11/38)-x)^11+((2^11*13*19^11*1049392725989:ℝ)/(67^11:ℝ))*(x-(2/13))*((11/38)-x)^10+((2^11*13^2*19^9*5783*25166527051:ℝ)/(67^11:ℝ))*(x-(2/13))^2*((11/38)-x)^9+((49017326905257832549300843503104:ℝ)/(67^11:ℝ))*(x-(2/13))^3*((11/38)-x)^8+((99258179798602385019999613583744:ℝ)/(67^11:ℝ))*(x-(2/13))^4*((11/38)-x)^7+((141849051924022287700095990422400:ℝ)/(67^11:ℝ))*(x-(2/13))^5*((11/38)-x)^6+((2^7*13^6*19^5*95513821165731523:ℝ)/(67^11:ℝ))*(x-(2/13))^6*((11/38)-x)^5+((108579210966046733459009738200432:ℝ)/(67^11:ℝ))*(x-(2/13))^7*((11/38)-x)^4+((57072980330834361042364659272712:ℝ)/(67^11:ℝ))*(x-(2/13))^8*((11/38)-x)^3+((20215598489735678738365215867152:ℝ)/(67^11:ℝ))*(x-(2/13))^9*((11/38)-x)^2+((4342352625376221837588625002468:ℝ)/(67^11:ℝ))*(x-(2/13))^10*((11/38)-x)+((13^11*192271*1243064527207:ℝ)/(67^11:ℝ))*(x-(2/13))^11 by unfold d200;ring]
 positivity
lemma e53{x:ℝ}(h0:(5/19:ℝ)≤x)(h1:x≤(10/21:ℝ)):0 < d207 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d207]
 have hx:0<x-(5/19):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d207]
 have hy:0<(10/21)-x:=by linarith
 rw[show d207 x=((14404420541349628776:ℝ)/(5^7*17^8:ℝ))*((10/21)-x)^8+((32577355701297209124:ℝ)/(5^6*17^8:ℝ))*(x-(5/19))*((10/21)-x)^7+((764303987062886798682:ℝ)/(5^7*17^8:ℝ))*(x-(5/19))^2*((10/21)-x)^6+((1971011030239558944378:ℝ)/(5^7*17^8:ℝ))*(x-(5/19))^3*((10/21)-x)^5+((616743830154830131908:ℝ)/(5^6*17^8:ℝ))*(x-(5/19))^4*((10/21)-x)^4+((3016594905250513170276:ℝ)/(5^7*17^8:ℝ))*(x-(5/19))^5*((10/21)-x)^3+((362084473433672523261:ℝ)/(5^6*17^8:ℝ))*(x-(5/19))^6*((10/21)-x)^2+((611758485771222750387:ℝ)/(5^7*17^8:ℝ))*(x-(5/19))^7*((10/21)-x)+((2*19^8*277*9502247:ℝ)/(5^7*17^8:ℝ))*(x-(5/19))^8 by unfold d207;ring]
 positivity
lemma e54{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(11/34:ℝ)):0 < d182 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d182]
 have hy:0<(11/34)-x:=by linarith
 rw[show d182 x=((2^9*17^9:ℝ)/(11^9:ℝ))*((11/34)-x)^9+((2^9*17^8*131:ℝ)/(11^9:ℝ))*(x-0)*((11/34)-x)^8+((1620765538743552:ℝ)/(11^9:ℝ))*(x-0)^2*((11/34)-x)^7+((3359395020014656:ℝ)/(11^9:ℝ))*(x-0)^3*((11/34)-x)^6+((4663803470062368:ℝ)/(11^9:ℝ))*(x-0)^4*((11/34)-x)^5+((4557210270884320:ℝ)/(11^9:ℝ))*(x-0)^5*((11/34)-x)^4+((3151321859895568:ℝ)/(11^9:ℝ))*(x-0)^6*((11/34)-x)^3+((1479770609595468:ℝ)/(11^9:ℝ))*(x-0)^7*((11/34)-x)^2+((422712147904286:ℝ)/(11^9:ℝ))*(x-0)^8*((11/34)-x)+((55174571388828:ℝ)/(11^9:ℝ))*(x-0)^9 by unfold d182;ring]
 positivity
lemma e55{x:ℝ}(h0:(5/19:ℝ)≤x)(h1:x≤(22/51:ℝ)):0 < d134 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d134]
 have hx:0<x-(5/19):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d134]
 have hy:0<(22/51)-x:=by linarith
 rw[show d134 x=((2*3^10*5*17^10*953*211195781:ℝ)/(163^10:ℝ))*((22/51)-x)^10+((2439965661899563061952926815278:ℝ)/(163^10:ℝ))*(x-(5/19))*((22/51)-x)^9+((11285372024020445450119075867788:ℝ)/(163^10:ℝ))*(x-(5/19))^2*((22/51)-x)^8+((31328571322738037111921612286876:ℝ)/(163^10:ℝ))*(x-(5/19))^3*((22/51)-x)^7+((57963853375749647043665866622154:ℝ)/(163^10:ℝ))*(x-(5/19))^4*((22/51)-x)^6+((74806540858306202392902238699518:ℝ)/(163^10:ℝ))*(x-(5/19))^5*((22/51)-x)^5+((68219413903915336529392115131947:ℝ)/(163^10:ℝ))*(x-(5/19))^6*((22/51)-x)^4+((43364604066098343840338576271723:ℝ)/(163^10:ℝ))*(x-(5/19))^7*((22/51)-x)^3+((18351461652943478052316339181250:ℝ)/(163^10:ℝ))*(x-(5/19))^8*((22/51)-x)^2+((4656431881171901002895063885640:ℝ)/(163^10:ℝ))*(x-(5/19))^9*((22/51)-x)+((2^5*11*19^11*3613*53381*67829:ℝ)/(163^10:ℝ))*(x-(5/19))^10 by unfold d134;ring]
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
lemma e57{x:ℝ}(h0:(1/4:ℝ)≤x)(h1:x≤(7/26:ℝ)):0 < d49 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d49]
 have hx:0<x-(1/4):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d49]
 have hy:0<(7/26)-x:=by linarith
 rw[show d49 x=2^2*13^13*6308671*((7/26)-x)^13+2^3*3*13^12*19*9254053*(x-(1/4))*((7/26)-x)^12+583314509937396909786192*(x-(1/4))^2*((7/26)-x)^11+2^5*13^10*479105753221*(x-(1/4))^3*((7/26)-x)^10+2^7*13^10*295692907619*(x-(1/4))^4*((7/26)-x)^9+9267367008143214682742784*(x-(1/4))^5*((7/26)-x)^8+12182711401004092306315776*(x-(1/4))^6*((7/26)-x)^7+12001064859186114205578240*(x-(1/4))^7*((7/26)-x)^6+8858481806742123090689024*(x-(1/4))^8*((7/26)-x)^5+4838831930034061166864384*(x-(1/4))^9*((7/26)-x)^4+1901078866245804382818304*(x-(1/4))^10*((7/26)-x)^3+508676244953126260514816*(x-(1/4))^11*((7/26)-x)^2+83076822960407608164352*(x-(1/4))^12*((7/26)-x)+6254071684911563735040*(x-(1/4))^13 by unfold d49;ring]
 positivity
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
lemma e62{x:ℝ}(h0:(5/19:ℝ)≤x)(h1:x≤(21/53:ℝ)):0 < d133 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d133]
 have hx:0<x-(5/19):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d133]
 have hy:0<(21/53)-x:=by linarith
 rw[show d133 x=((53^10*463*112852813:ℝ)/(2^8*67^10:ℝ))*((21/53)-x)^10+((5*19*53^9*159503*1983389:ℝ)/(2^8*67^10:ℝ))*(x-(5/19))*((21/53)-x)^9+((3*19^3*53^8*464062258333:ℝ)/(2^8*67^10:ℝ))*(x-(5/19))^2*((21/53)-x)^8+((13*19^3*53^7*59*373*499904753:ℝ)/(2^7*67^10:ℝ))*(x-(5/19))^3*((21/53)-x)^7+((3^2*19^4*53^6*17851*3178158793:ℝ)/(2^6*67^10:ℝ))*(x-(5/19))^4*((21/53)-x)^6+((2524921841916126452995622708851:ℝ)/(2^6*67^10:ℝ))*(x-(5/19))^5*((21/53)-x)^5+((3*19^6*53^4*337*484281003707:ℝ)/(2^2*67^10:ℝ))*(x-(5/19))^6*((21/53)-x)^4+((4457396640162524643480820767155:ℝ)/(2^7*67^10:ℝ))*(x-(5/19))^7*((21/53)-x)^3+((4368903098047481263671838717905:ℝ)/(2^8*67^10:ℝ))*(x-(5/19))^8*((21/53)-x)^2+((3*19^9*53*797*30363894338059:ℝ)/(2^8*67^10:ℝ))*(x-(5/19))^9*((21/53)-x)+((19^11*1339273247053297:ℝ)/(2^8*67^10:ℝ))*(x-(5/19))^10 by unfold d133;ring]
 positivity
lemma e63{x:ℝ}(h0:(1/4:ℝ)≤x)(h1:x≤(7/27:ℝ)):0 < d22 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d22]
 have hx:0<x-(1/4):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d22]
 have hy:0<(7/27)-x:=by linarith
 rw[show d22 x=3^58*7*3221*703309*((7/27)-x)^19+2^2*3^56*239*1543*1780351*(x-(1/4))*((7/27)-x)^18+2^5*3^51*83*1213*1724137411*(x-(1/4))^2*((7/27)-x)^17+2^7*3^48*659*9729130666039*(x-(1/4))^3*((7/27)-x)^16+2^8*3^48*11^2*349*431663*678157*(x-(1/4))^4*((7/27)-x)^15+2^10*3^43*11*25703*7668134596393*(x-(1/4))^5*((7/27)-x)^14+2^14*3^39*13*401*757*516757*12061351*(x-(1/4))^6*((7/27)-x)^13+2^14*3^38*47*2794190777426374163*(x-(1/4))^7*((7/27)-x)^12+2^16*3^34*5^4*302227*20190549610261*(x-(1/4))^8*((7/27)-x)^11+2^18*3^30*131*2187463*314106634193129*(x-(1/4))^9*((7/27)-x)^10+2^21*3^27*29*9959833626869377316591*(x-(1/4))^10*((7/27)-x)^9+2^30*3^24*7*1100503*1533124386006751*(x-(1/4))^11*((7/27)-x)^8+2^25*3^21*43*181*825323140418494871129*(x-(1/4))^12*((7/27)-x)^7+2^27*3^20*233*2210983*12893269*367249609*(x-(1/4))^13*((7/27)-x)^6+2^28*3^15*7*16981853268837696227518669*(x-(1/4))^14*((7/27)-x)^5+2^31*3^12*53*1237*2909*652659249801153703*(x-(1/4))^15*((7/27)-x)^4+2^34*3^10*26893*1203913323286175513197*(x-(1/4))^16*((7/27)-x)^3+2^35*3^6*1212283*175204697303584197527*(x-(1/4))^17*((7/27)-x)^2+537698521085464079000021614831821914112*(x-(1/4))^18*((7/27)-x)+2^38*29*49379741*64676282012778041*(x-(1/4))^19 by unfold d22;ring]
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
lemma e70{x:ℝ}(h0:(8/31:ℝ)≤x)(h1:x≤(7/27:ℝ)):1 < d160 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d160]
 have hx:0<x-(8/31):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d160]
 have hy:0<(7/27)-x:=by linarith
 have hP:0<d160 x - 1:=by
  rw[show d160 x - 1=2^4*3^60*2116788873504868406638043371*((7/27)-x)^20+2*3^57*5*31*45990604897*1302584990794090537*(x-(8/31))*((7/27)-x)^19+2^3*3^55*5*31^2*61*758436396749*906412402302713*(x-(8/31))^2*((7/27)-x)^18+3^51*31^3*139*5077*37822901134951653598688177*(x-(8/31))^3*((7/27)-x)^17+3^48*17*29*31^4*109*12554869*148615536472211648881*(x-(8/31))^4*((7/27)-x)^16+2^5*3^46*31^5*79*5261*209025227*33996602434496567*(x-(8/31))^5*((7/27)-x)^15+2^4*3^44*5*31^6*97*13427893809487*667803967911263*(x-(8/31))^6*((7/27)-x)^14+3^39*5^2*31^7*2221*43427*44983*53507*190644970385069*(x-(8/31))^7*((7/27)-x)^13+2^2*3^36*5*31^9*229399*11165238894074924684117219*(x-(8/31))^8*((7/27)-x)^12+2*3^33*31^9*103*22387207*93947917697*4315451266081*(x-(8/31))^9*((7/27)-x)^11+2^2*3^31*23*31^10*10091*652000328036345664683926979*(x-(8/31))^10*((7/27)-x)^10+3^27*31^11*103671688361*14056764187792838889907*(x-(8/31))^11*((7/27)-x)^9+2*3^24*31^12*433469*4891490629*227486496924623201*(x-(8/31))^12*((7/27)-x)^8+3^21*31^14*16899762970186777054004252885321*(x-(8/31))^13*((7/27)-x)^7+3^19*5*31^14*971*411118746721*38599320701053787*(x-(8/31))^14*((7/27)-x)^6+3^16*5^2*31^15*3912947030147*277928595322113613*(x-(8/31))^15*((7/27)-x)^5+2^2*3^12*31^16*577*5869*21611*24097*3187346106684463*(x-(8/31))^16*((7/27)-x)^4+2*3^9*31^17*4396463*530642527284830688975307*(x-(8/31))^17*((7/27)-x)^3+2*3^7*31^18*342490096639*333720375895461979*(x-(8/31))^18*((7/27)-x)^2+2*3^3*31^19*21587*1143091*53579033*24071320829*(x-(8/31))^19*((7/27)-x)+7*31^20*400822784468296990154654459*(x-(8/31))^20 by unfold d160;ring]
  positivity
 linarith
lemma e71{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(7/18:ℝ)):0 < d244 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d244]
 have hy:0<(7/18)-x:=by linarith
 rw[show d244 x=((68024448:ℝ)/(7^6:ℝ))*(x-0)*((7/18)-x)^6+((355238784:ℝ)/(7^6:ℝ))*(x-0)^2*((7/18)-x)^5+((791833968:ℝ)/(7^6:ℝ))*(x-0)^3*((7/18)-x)^4+((953432856:ℝ)/(7^6:ℝ))*(x-0)^4*((7/18)-x)^3+((642093804:ℝ)/(7^6:ℝ))*(x-0)^5*((7/18)-x)^2+((222875154:ℝ)/(7^6:ℝ))*(x-0)^6*((7/18)-x)+((29712223:ℝ)/(7^6:ℝ))*(x-0)^7 by unfold d244;ring]
 positivity
lemma e72{x:ℝ}(h0:(8/23:ℝ)≤x)(h1:x≤(14/37:ℝ)):0 < d193 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d193]
 have hx:0<x-(8/23):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d193]
 have hy:0<(14/37)-x:=by linarith
 rw[show d193 x=((37^6*2411*3863:ℝ)/(38614472:ℝ))*((14/37)-x)^6+((582710765074376157:ℝ)/(2^5*13^6:ℝ))*(x-(8/23))*((14/37)-x)^5+((23^3*37^4*64937749:ℝ)/(2^5*13^6:ℝ))*(x-(8/23))^2*((14/37)-x)^4+((1003886745170794213:ℝ)/(77228944:ℝ))*(x-(8/23))^3*((14/37)-x)^3+((766012650560626161:ℝ)/(77228944:ℝ))*(x-(8/23))^4*((14/37)-x)^2+((623770031265714409:ℝ)/(2^5*13^6:ℝ))*(x-(8/23))^5*((14/37)-x)+((105873340829632887:ℝ)/(2^5*13^6:ℝ))*(x-(8/23))^6 by unfold d193;ring]
 positivity
lemma e73{x:ℝ}(h0:(1/4:ℝ)≤x)(h1:x≤(4/15:ℝ)):0 < d187 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d187]
 have hx:0<x-(1/4):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d187]
 have hy:0<(4/15)-x:=by linarith
 rw[show d187 x=2*3^14*5^14*53*1429403*((4/15)-x)^14+2^4*3^13*5^14*2179*183611*(x-(1/4))*((4/15)-x)^13+407342838971012484375000000*(x-(1/4))^2*((4/15)-x)^12+1639397115878182059375000000*(x-(1/4))^3*((4/15)-x)^11+4536614215457450505000000000*(x-(1/4))^4*((4/15)-x)^10+9131223889104125652000000000*(x-(1/4))^5*((4/15)-x)^9+13786080563971625126400000000*(x-(1/4))^6*((4/15)-x)^8+15860175600862044748800000000*(x-(1/4))^7*((4/15)-x)^7+13971633973263664376832000000*(x-(1/4))^8*((4/15)-x)^6+9378735017302244900044800000*(x-(1/4))^9*((4/15)-x)^5+4722380822902698609868800000*(x-(1/4))^10*((4/15)-x)^4+1729556263994787274162176000*(x-(1/4))^11*((4/15)-x)^3+435553948444642375001702400*(x-(1/4))^12*((4/15)-x)^2+67508418635288165492981760*(x-(1/4))^13*((4/15)-x)+2^30*4525042397766391*(x-(1/4))^14 by unfold d187;ring]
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
lemma e75{x:ℝ}(h0:(5/19:ℝ)≤x)(h1:x≤(9/19:ℝ)):0 < d74 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d74]
 have hx:0<x-(5/19):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d74]
 have hy:0<(9/19)-x:=by linarith
 rw[show d74 x=((245516298845:ℝ)/(2^18:ℝ))*((9/19)-x)^9+((2276048047301:ℝ)/(2^18:ℝ))*(x-(5/19))*((9/19)-x)^8+((2305907430961:ℝ)/(2^16:ℝ))*(x-(5/19))^2*((9/19)-x)^7+((5356633714837:ℝ)/(2^16:ℝ))*(x-(5/19))^3*((9/19)-x)^6+((15693451473563:ℝ)/(2^17:ℝ))*(x-(5/19))^4*((9/19)-x)^5+((14987412395755:ℝ)/(2^17:ℝ))*(x-(5/19))^5*((9/19)-x)^4+((4642275782885:ℝ)/(2^16:ℝ))*(x-(5/19))^6*((9/19)-x)^3+((1783689590817:ℝ)/(2^16:ℝ))*(x-(5/19))^7*((9/19)-x)^2+((1519513959701:ℝ)/(2^18:ℝ))*(x-(5/19))^8*((9/19)-x)+((132497640333:ℝ)/(2^18:ℝ))*(x-(5/19))^9 by unfold d74;ring]
 positivity
lemma e76{x:ℝ}(h0:(5/19:ℝ)≤x)(h1:x≤(22/51:ℝ)):0 < d67 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d67]
 have hx:0<x-(5/19):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d67]
 have hy:0<(22/51)-x:=by linarith
 rw[show d67 x=((332579782485266272065:ℝ)/(163^7:ℝ))*((22/51)-x)^7+((2411421151349546010459:ℝ)/(163^7:ℝ))*(x-(5/19))*((22/51)-x)^6+((7396046583807983126805:ℝ)/(163^7:ℝ))*(x-(5/19))^2*((22/51)-x)^5+((12404239631635302172494:ℝ)/(163^7:ℝ))*(x-(5/19))^3*((22/51)-x)^4+((12204827400578314526352:ℝ)/(163^7:ℝ))*(x-(5/19))^4*((22/51)-x)^3+((6950089233631710869175:ℝ)/(163^7:ℝ))*(x-(5/19))^5*((22/51)-x)^2+((2060475081012775264569:ℝ)/(163^7:ℝ))*(x-(5/19))^6*((22/51)-x)+((228157431391091629394:ℝ)/(163^7:ℝ))*(x-(5/19))^7 by unfold d67;ring]
 positivity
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
lemma e81{x:ℝ}(h0:(5/19:ℝ)≤x)(h1:x≤(10/21:ℝ)):0 < d174 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d174]
 have hx:0<x-(5/19):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d174]
 have hy:0<(10/21)-x:=by linarith
 rw[show d174 x=((2048273892:ℝ)/(10440125:ℝ))*((10/21)-x)^4+((9324595287:ℝ)/(10440125:ℝ))*(x-(5/19))*((10/21)-x)^3+((16175458404:ℝ)/(10440125:ℝ))*(x-(5/19))^2*((10/21)-x)^2+((2672931723:ℝ)/(2088025:ℝ))*(x-(5/19))^3*((10/21)-x)+((4507282106:ℝ)/(10440125:ℝ))*(x-(5/19))^4 by unfold d174;ring]
 positivity
lemma e82{x:ℝ}(h0:(11/26:ℝ)≤x)(h1:x<(1/2:ℝ)):1 < d33 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d33]
 have hx:0<x-(11/26):=by linarith
 have hy:0<(1/2)-x:=by linarith
 have hP:0<d33 x - 1:=by
  rw[show d33 x - 1=((11:ℝ)/(8:ℝ))*((1/2)-x)^3+((2015:ℝ)/(8:ℝ))*(x-(11/26))*((1/2)-x)^2+((4225:ℝ)/(8:ℝ))*(x-(11/26))^2*((1/2)-x)+((2197:ℝ)/(8:ℝ))*(x-(11/26))^3 by unfold d33;ring]
  positivity
 linarith
lemma e83{x:ℝ}(h0:(5/19:ℝ)≤x)(h1:x≤(21/53:ℝ)):0 < d13 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d13]
 have hx:0<x-(5/19):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d13]
 have hy:0<(21/53)-x:=by linarith
 rw[show d13 x=((5*53^13*223*337*26035018637:ℝ)/(2^12*67^13:ℝ))*((21/53)-x)^13+((17*19*53^12*79*1871*47351*3004669:ℝ)/(2^12*67^13:ℝ))*(x-(5/19))*((21/53)-x)^12+((19^2*53^11*3003476339573198023:ℝ)/(2^11*67^13:ℝ))*(x-(5/19))^2*((21/53)-x)^11+((19^3*53^10*79*1051*52051*7104242153:ℝ)/(2^11*67^13:ℝ))*(x-(5/19))^3*((21/53)-x)^10+((3*5*7*19^4*53^9*14082571*287869069379:ℝ)/(2^12*67^13:ℝ))*(x-(5/19))^4*((21/53)-x)^9+((19^5*23*53^8*2309*73609*539824736431:ℝ)/(2^12*67^13:ℝ))*(x-(5/19))^5*((21/53)-x)^8+((7*19^6*53^7*2753*99682955514585559:ℝ)/(2^10*67^13:ℝ))*(x-(5/19))^6*((21/53)-x)^7+((7*19^7*53^6*11489*64523511276207791:ℝ)/(2^10*67^13:ℝ))*(x-(5/19))^7*((21/53)-x)^6+((5*19^8*53^5*877*9453578611322757361:ℝ)/(2^12*67^13:ℝ))*(x-(5/19))^8*((21/53)-x)^5+((13*19^9*53^4*12823*20981*17197445864147:ℝ)/(2^12*67^13:ℝ))*(x-(5/19))^9*((21/53)-x)^4+((5^2*19^10*43*53^3*28441809911376243869:ℝ)/(2^11*67^13:ℝ))*(x-(5/19))^10*((21/53)-x)^3+((11*19^11*53^2*547*12653*267367815871699:ℝ)/(2^11*67^13:ℝ))*(x-(5/19))^11*((21/53)-x)^2+((19^12*53*352346633*44046662751551:ℝ)/(2^12*67^13:ℝ))*(x-(5/19))^12*((21/53)-x)+((3*7*19^13*31*89*1613*25883889853517:ℝ)/(2^12*67^13:ℝ))*(x-(5/19))^13 by unfold d13;ring]
 positivity
lemma e84{x:ℝ}(h0:(1/4:ℝ)≤x)(h1:x≤(13/28:ℝ)):0 < d186 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d186]
 have hx:0<x-(1/4):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d186]
 have hy:0<(13/28)-x:=by linarith
 rw[show d186 x=((7^6*379:ℝ)/(5832:ℝ))*((13/28)-x)^6+((43748621:ℝ)/(972:ℝ))*(x-(1/4))*((13/28)-x)^5+((72214877:ℝ)/(648:ℝ))*(x-(1/4))^2*((13/28)-x)^4+((217168049:ℝ)/(1458:ℝ))*(x-(1/4))^3*((13/28)-x)^3+((221953879:ℝ)/(1944:ℝ))*(x-(1/4))^4*((13/28)-x)^2+((15650831:ℝ)/(324:ℝ))*(x-(1/4))^5*((13/28)-x)+((52820971:ℝ)/(5832:ℝ))*(x-(1/4))^6 by unfold d186;ring]
 positivity
lemma e85{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d173 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d173 x=4*((1/2)-x)^2+4*(x-0)*((1/2)-x)+4*(x-0)^2 by unfold d173;ring]
 positivity
lemma e86{x:ℝ}(h0:(1/4:ℝ)≤x)(h1:x≤(4/15:ℝ)):0 < d224 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d224]
 have hx:0<x-(1/4):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d224]
 have hy:0<(4/15)-x:=by linarith
 rw[show d224 x=3^19*5^20*19*47^2*1110643*((4/15)-x)^19+2^2*3^18*5^18*16762153658629*(x-(1/4))*((4/15)-x)^18+2^4*3^18*5^17*823*276781*835661*(x-(1/4))^2*((4/15)-x)^17+2^6*3^17*5^16*4083585780783143*(x-(1/4))^3*((4/15)-x)^16+2^8*3^15*5^15*29*6397424025679553*(x-(1/4))^4*((4/15)-x)^15+62996211813507602909161781250000000000*(x-(1/4))^5*((4/15)-x)^14+148424119800016327207209315000000000000*(x-(1/4))^6*((4/15)-x)^13+278352373420581487824053412000000000000*(x-(1/4))^7*((4/15)-x)^12+421660567407441283138224806400000000000*(x-(1/4))^8*((4/15)-x)^11+2^24*3^10*5^10*47*1144698394098063017*(x-(1/4))^9*((4/15)-x)^10+525727749312196842581042006016000000000*(x-(1/4))^10*((4/15)-x)^9+2^24*3^11*5^9*17*4402998604058765839*(x-(1/4))^11*((4/15)-x)^8+292611362404190540643394887352320000000*(x-(1/4))^12*((4/15)-x)^7+159176013523175910959687537786880000000*(x-(1/4))^13*((4/15)-x)^6+68922789070319217223767351204249600000*(x-(1/4))^14*((4/15)-x)^5+23213123705420813742340069077811200000*(x-(1/4))^15*((4/15)-x)^4+5864018245766465320950136213340160000*(x-(1/4))^16*((4/15)-x)^3+1045728173027691236948895684624384000*(x-(1/4))^17*((4/15)-x)^2+117423932469076589020019716364697600*(x-(1/4))^18*((4/15)-x)+2^41*83*883*179258917*216203551*(x-(1/4))^19 by unfold d224;ring]
 positivity
lemma e87{x:ℝ}(h0:(1/4:ℝ)≤x)(h1:x<(1/2:ℝ)):0 < d114 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d114]
 have hx:0<x-(1/4):=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d114 x=2995*((1/2)-x)^6+17216*(x-(1/4))*((1/2)-x)^5+40892*(x-(1/4))^2*((1/2)-x)^4+50688*(x-(1/4))^3*((1/2)-x)^3+33936*(x-(1/4))^4*((1/2)-x)^2+11264*(x-(1/4))^5*((1/2)-x)+1344*(x-(1/4))^6 by unfold d114;ring]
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
lemma e91{x:ℝ}(h0:(13/33:ℝ)≤x)(h1:x≤(2/5:ℝ)):1 < d221 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d221]
 have hx:0<x-(13/33):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d221]
 have hy:0<(2/5)-x:=by linarith
 have hP:0<d221 x - 1:=by
  rw[show d221 x - 1=2*5^15*2001833*42579782470591*((2/5)-x)^15+178257803396758976461578369140625*(x-(13/33))*((2/5)-x)^14+1951867981174461796659364013671875*(x-(13/33))^2*((2/5)-x)^13+11520025368931990988663429443359375*(x-(13/33))^3*((2/5)-x)^12+43779043572062007695893196044921875*(x-(13/33))^4*((2/5)-x)^11+3^7*5^10*7*11^5*4845576259478387987*(x-(13/33))^5*((2/5)-x)^10+228496903389307675477199374470703125*(x-(13/33))^6*((2/5)-x)^9+2*3^7*5^10*11^7*405719781002300099*(x-(13/33))^7*((2/5)-x)^8+3^9*5^7*11^8*47*771227*31955745683*(x-(13/33))^8*((2/5)-x)^7+331389086155178738173044840947671875*(x-(13/33))^9*((2/5)-x)^6+219562821471383513206510609834987500*(x-(13/33))^10*((2/5)-x)^5+109258387527384297769742031831170625*(x-(13/33))^11*((2/5)-x)^4+2*3^12*5^3*11^12*94930649313911*(x-(13/33))^12*((2/5)-x)^3+3^15*5^2*11^13*11789*67587491*(x-(13/33))^13*((2/5)-x)^2+2*3^14*5*11^14*15137*5509327*(x-(13/33))^14*((2/5)-x)+3^15*11^15*1097*1642709*(x-(13/33))^15 by unfold d221;ring]
  positivity
 linarith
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
lemma e95{x:ℝ}(h0:(1/4:ℝ)≤x)(h1:x≤(4/15:ℝ)):0 < d15 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d15]
 have hx:0<x-(1/4):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d15]
 have hy:0<(4/15)-x:=by linarith
 rw[show d15 x=3^16*5^17*11*19*29*123547*((4/15)-x)^16+2^2*3^16*5^15*199*375553019*(x-(1/4))*((4/15)-x)^15+2^5*3^15*5^14*7*149831362753*(x-(1/4))^2*((4/15)-x)^14+2^8*3^13*5^14*181*2111*14380459*(x-(1/4))^3*((4/15)-x)^13+2^8*3^12*5^13*17*15722073823721*(x-(1/4))^4*((4/15)-x)^12+106287998949691211220750000000000*(x-(1/4))^5*((4/15)-x)^11+2^14*3^10*5^10*20576255518792277*(x-(1/4))^6*((4/15)-x)^10+2^16*3^9*5^9*491*223951917773249*(x-(1/4))^7*((4/15)-x)^9+310877785369993488886886400000000*(x-(1/4))^8*((4/15)-x)^8+275612630134244190766018560000000*(x-(1/4))^9*((4/15)-x)^7+192406970508942788563009536000000*(x-(1/4))^10*((4/15)-x)^6+104655982872269311319841177600000*(x-(1/4))^11*((4/15)-x)^5+43480835887829890332088074240000*(x-(1/4))^12*((4/15)-x)^4+13338876652580489504118276096000*(x-(1/4))^13*((4/15)-x)^3+2849549090677255229206324838400*(x-(1/4))^14*((4/15)-x)^2+378736113938043438292984135680*(x-(1/4))^15*((4/15)-x)+23593694494407077011828768768*(x-(1/4))^16 by unfold d15;ring]
 positivity
lemma e96{x:ℝ}(h0:(5/19:ℝ)≤x)(h1:x≤(2/5:ℝ)):0 < d84 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d84]
 have hx:0<x-(5/19):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d84]
 have hy:0<(2/5)-x:=by linarith
 rw[show d84 x=((4527959874023437500:ℝ)/(13^9:ℝ))*((2/5)-x)^10+((45669727845800781250:ℝ)/(13^9:ℝ))*(x-(5/19))*((2/5)-x)^9+((15821475928548046875:ℝ)/(13^8:ℝ))*(x-(5/19))^2*((2/5)-x)^8+((544387518131305546875:ℝ)/(13^9:ℝ))*(x-(5/19))^3*((2/5)-x)^7+((937072153377376218750:ℝ)/(13^9:ℝ))*(x-(5/19))^4*((2/5)-x)^6+((1094980140436132625000:ℝ)/(13^9:ℝ))*(x-(5/19))^5*((2/5)-x)^5+((878349264771727728750:ℝ)/(13^9:ℝ))*(x-(5/19))^6*((2/5)-x)^4+((476607147000661094250:ℝ)/(13^9:ℝ))*(x-(5/19))^7*((2/5)-x)^3+((166917457713359192650:ℝ)/(13^9:ℝ))*(x-(5/19))^8*((2/5)-x)^2+((5*19^9*563*37337:ℝ)/(13^9:ℝ))*(x-(5/19))^9*((2/5)-x)+((2*3*19^10*81937:ℝ)/(13^9:ℝ))*(x-(5/19))^10 by unfold d84;ring]
 positivity
lemma e97{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d249 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d249 x=128*(x-0)*((1/2)-x)^6+736*(x-0)^2*((1/2)-x)^5+1776*(x-0)^3*((1/2)-x)^4+2296*(x-0)^4*((1/2)-x)^3+1676*(x-0)^5*((1/2)-x)^2+654*(x-0)^6*((1/2)-x)+107*(x-0)^7 by unfold d249;ring]
 positivity
lemma e98{x:ℝ}(h0:(5/19:ℝ)≤x)(h1:x<(1/2:ℝ)):0 < d122 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d122]
 have hx:0<x-(5/19):=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d122 x=((4350280418816:ℝ)/(3^16:ℝ))*((1/2)-x)^8+((33821548254976:ℝ)/(3^16:ℝ))*(x-(5/19))*((1/2)-x)^7+((114089744038208:ℝ)/(3^16:ℝ))*(x-(5/19))^2*((1/2)-x)^6+((217923175668160:ℝ)/(3^16:ℝ))*(x-(5/19))^3*((1/2)-x)^5+((257498519861024:ℝ)/(3^16:ℝ))*(x-(5/19))^4*((1/2)-x)^4+((192418247553760:ℝ)/(3^16:ℝ))*(x-(5/19))^5*((1/2)-x)^3+((88593039428720:ℝ)/(3^16:ℝ))*(x-(5/19))^6*((1/2)-x)^2+((2*19^7*12809:ℝ)/(3^16:ℝ))*(x-(5/19))^7*((1/2)-x)+((19^8*149:ℝ)/(3^16:ℝ))*(x-(5/19))^8 by unfold d122;ring]
 positivity
lemma e99{x:ℝ}(h0:(1/4:ℝ)≤x)(h1:x≤(11/38:ℝ)):0 < d68 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d68]
 have hx:0<x-(1/4):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d68]
 have hy:0<(11/38)-x:=by linarith
 rw[show d68 x=((2*19^10*223009:ℝ)/(3^10:ℝ))*((11/38)-x)^10+((26146376074664508404:ℝ)/(3^10:ℝ))*(x-(1/4))*((11/38)-x)^9+((2^4*7*19^8*6539327:ℝ)/(3^8:ℝ))*(x-(1/4))^2*((11/38)-x)^8+((94146497264534314112:ℝ)/(3^9:ℝ))*(x-(1/4))^3*((11/38)-x)^7+((154841725502493384896:ℝ)/(3^9:ℝ))*(x-(1/4))^4*((11/38)-x)^6+((57751591810062201472:ℝ)/(3^8:ℝ))*(x-(1/4))^5*((11/38)-x)^5+((133347156239050780160:ℝ)/(3^9:ℝ))*(x-(1/4))^6*((11/38)-x)^4+((69557219872498724864:ℝ)/(3^9:ℝ))*(x-(1/4))^7*((11/38)-x)^3+((7820830686283155968:ℝ)/(3^8:ℝ))*(x-(1/4))^8*((11/38)-x)^2+((13803595265867777024:ℝ)/(3^10:ℝ))*(x-(1/4))^9*((11/38)-x)+((1187200801777848320:ℝ)/(3^10:ℝ))*(x-(1/4))^10 by unfold d68;ring]
 positivity
lemma e100{x:ℝ}(h0:(8/23:ℝ)≤x)(h1:x≤(14/37:ℝ)):1 < d253 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d253]
 have hx:0<x-(8/23):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d253]
 have hy:0<(14/37)-x:=by linarith
 have hP:0<d253 x - 1:=by
  rw[show d253 x - 1=((3^2*37^9*2671125749:ℝ)/(2^6*13^9:ℝ))*((14/37)-x)^9+((124744707973827847549130205:ℝ)/(2^8*13^9:ℝ))*(x-(8/23))*((14/37)-x)^8+((34330008837072824239022335:ℝ)/(2^4*13^9:ℝ))*(x-(8/23))^2*((14/37)-x)^7+((87620960609034088463822905:ℝ)/(2^4*13^9:ℝ))*(x-(8/23))^3*((14/37)-x)^6+((23^4*37^5*7368459797801:ℝ)/(2^4*13^9:ℝ))*(x-(8/23))^4*((14/37)-x)^5+((3*23^5*37^4*34227349471817:ℝ)/(2^7*13^9:ℝ))*(x-(8/23))^5*((14/37)-x)^4+((55654148086365470477063383:ℝ)/(2^3*13^9:ℝ))*(x-(8/23))^6*((14/37)-x)^3+((17*23^7*37^2*1293685680359:ℝ)/(2^5*13^9:ℝ))*(x-(8/23))^7*((14/37)-x)^2+((23^8*37*18329*26777*38603:ℝ)/(2^6*13^9:ℝ))*(x-(8/23))^8*((14/37)-x)+((3*7*23^9*59*67*174269867:ℝ)/(2^8*13^9:ℝ))*(x-(8/23))^9 by unfold d253;ring]
  positivity
 linarith
lemma e101{x:ℝ}(h0:(5/19:ℝ)≤x)(h1:x≤(2/5:ℝ)):0 < d203 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d203]
 have hx:0<x-(5/19):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d203]
 have hy:0<(2/5)-x:=by linarith
 rw[show d203 x=((4557676535156250:ℝ)/(13^8:ℝ))*((2/5)-x)^8+((38185921838515625:ℝ)/(13^8:ℝ))*(x-(5/19))*((2/5)-x)^7+((139653648537640625:ℝ)/(13^8:ℝ))*(x-(5/19))^2*((2/5)-x)^6+((291482560976081250:ℝ)/(13^8:ℝ))*(x-(5/19))^3*((2/5)-x)^5+((380184033534155625:ℝ)/(13^8:ℝ))*(x-(5/19))^4*((2/5)-x)^4+((317755682461949000:ℝ)/(13^8:ℝ))*(x-(5/19))^5*((2/5)-x)^3+((166483661963072075:ℝ)/(13^8:ℝ))*(x-(5/19))^6*((2/5)-x)^2+((50106766936775320:ℝ)/(13^8:ℝ))*(x-(5/19))^7*((2/5)-x)+((6651918169142388:ℝ)/(13^8:ℝ))*(x-(5/19))^8 by unfold d203;ring]
 positivity
lemma e102{x:ℝ}(h0:(14/37:ℝ)≤x)(h1:x<(1/2:ℝ)):1 < d196 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d196]
 have hx:0<x-(14/37):=by linarith
 have hy:0<(1/2)-x:=by linarith
 have hP:0<d196 x - 1:=by
  rw[show d196 x - 1=((92981504:ℝ)/(3^12:ℝ))*((1/2)-x)^6+((12738028480:ℝ)/(3^11:ℝ))*(x-(14/37))*((1/2)-x)^5+((67408508608:ℝ)/(3^11:ℝ))*(x-(14/37))^2*((1/2)-x)^4+((429328749640:ℝ)/(3^12:ℝ))*(x-(14/37))^3*((1/2)-x)^3+((151882007440:ℝ)/(3^11:ℝ))*(x-(14/37))^4*((1/2)-x)^2+((80577678034:ℝ)/(3^11:ℝ))*(x-(14/37))^5*((1/2)-x)+((2^2*5*37^6:ℝ)/(3^12:ℝ))*(x-(14/37))^6 by unfold d196;ring]
  positivity
 linarith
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
lemma e106{x:ℝ}(h0:(5/19:ℝ)≤x)(h1:x≤(9/19:ℝ)):0 < d168 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d168]
 have hx:0<x-(5/19):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d168]
 have hy:0<(9/19)-x:=by linarith
 rw[show d168 x=((538659815:ℝ)/(2^14:ℝ))*((9/19)-x)^7+((4114869537:ℝ)/(2^14:ℝ))*(x-(5/19))*((9/19)-x)^6+((13338972451:ℝ)/(2^14:ℝ))*(x-(5/19))^2*((9/19)-x)^5+((23851457813:ℝ)/(2^14:ℝ))*(x-(5/19))^3*((9/19)-x)^4+((25469287413:ℝ)/(2^14:ℝ))*(x-(5/19))^4*((9/19)-x)^3+((16285779395:ℝ)/(2^14:ℝ))*(x-(5/19))^5*((9/19)-x)^2+((5795566017:ℝ)/(2^14:ℝ))*(x-(5/19))^6*((9/19)-x)+((890837703:ℝ)/(2^14:ℝ))*(x-(5/19))^7 by unfold d168;ring]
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
lemma e111{x:ℝ}(h0:(5/19:ℝ)≤x)(h1:x≤(22/51:ℝ)):0 < d214 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d214]
 have hx:0<x-(5/19):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d214]
 have hy:0<(22/51)-x:=by linarith
 rw[show d214 x=((3^11*17^11*863*291437*304609:ℝ)/(163^11:ℝ))*((22/51)-x)^11+((3^10*5*17^10*19*2719*166043450269:ℝ)/(163^11:ℝ))*(x-(5/19))*((22/51)-x)^10+((3^12*17^9*19^2*37*71*428490986633:ℝ)/(163^11:ℝ))*(x-(5/19))^2*((22/51)-x)^9+((77557342678754736509598248898193485:ℝ)/(163^11:ℝ))*(x-(5/19))^3*((22/51)-x)^8+((157741006233407565537438215658167493:ℝ)/(163^11:ℝ))*(x-(5/19))^4*((22/51)-x)^7+((226485270601509186092487425776960680:ℝ)/(163^11:ℝ))*(x-(5/19))^5*((22/51)-x)^6+((234492263200059014722713379044268851:ℝ)/(163^11:ℝ))*(x-(5/19))^6*((22/51)-x)^5+((3^5*17^4*19^7*28918121*333985143967:ℝ)/(163^11:ℝ))*(x-(5/19))^7*((22/51)-x)^4+((92649578629727648214207454558024674:ℝ)/(163^11:ℝ))*(x-(5/19))^8*((22/51)-x)^3+((33024017447975171269043542113959511:ℝ)/(163^11:ℝ))*(x-(5/19))^9*((22/51)-x)^2+((7139845760682252015339194893349682:ℝ)/(163^11:ℝ))*(x-(5/19))^10*((22/51)-x)+((13*19^11*73*898853*7134265121:ℝ)/(163^11:ℝ))*(x-(5/19))^11 by unfold d214;ring]
 positivity
lemma e112{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(11/26:ℝ)):0 < d175 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d175]
 have hy:0<(11/26)-x:=by linarith
 rw[show d175 x=((456976:ℝ)/(11^4:ℝ))*((11/26)-x)^4+((1441232:ℝ)/(11^4:ℝ))*(x-0)*((11/26)-x)^3+((2072616:ℝ)/(11^4:ℝ))*(x-0)^2*((11/26)-x)^2+((1199562:ℝ)/(11^4:ℝ))*(x-0)^3*((11/26)-x)+((169766:ℝ)/(11^4:ℝ))*(x-0)^4 by unfold d175;ring]
 positivity
lemma e113{x:ℝ}(h0:(5/19:ℝ)≤x)(h1:x≤(3/7:ℝ)):0 < d85 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d85]
 have hx:0<x-(5/19):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d85]
 have hy:0<(3/7)-x:=by linarith
 rw[show d85 x=((7^12*653*558862561573:ℝ)/(2^10*11^12:ℝ))*((3/7)-x)^12+((59703926469549804158215065:ℝ)/(2^10*11^12:ℝ))*(x-(5/19))*((3/7)-x)^11+((14667774924035428489069167:ℝ)/(2^9*11^11:ℝ))*(x-(5/19))^2*((3/7)-x)^10+((95753165609348452339116311:ℝ)/(2^10*11^11:ℝ))*(x-(5/19))^3*((3/7)-x)^9+((209888141023666146371930859:ℝ)/(2^10*11^11:ℝ))*(x-(5/19))^4*((3/7)-x)^8+((162406719530346466682987487:ℝ)/(2^9*11^11:ℝ))*(x-(5/19))^5*((3/7)-x)^7+((90722566130195307825310689:ℝ)/(2^8*11^11:ℝ))*(x-(5/19))^6*((3/7)-x)^6+((146888271142628988960971991:ℝ)/(2^9*11^11:ℝ))*(x-(5/19))^7*((3/7)-x)^5+((7^4*19^8*83^2*5623*107671:ℝ)/(2^10*11^11:ℝ))*(x-(5/19))^8*((3/7)-x)^4+((68076084842176278608263159:ℝ)/(2^10*11^11:ℝ))*(x-(5/19))^9*((3/7)-x)^3+((8811196794410501040308535:ℝ)/(2^9*11^11:ℝ))*(x-(5/19))^10*((3/7)-x)^2+((3*7*19^11*11580680399:ℝ)/(2^10*11^12:ℝ))*(x-(5/19))^11*((3/7)-x)+((19^12*747346003:ℝ)/(2^10*11^12:ℝ))*(x-(5/19))^12 by unfold d85;ring]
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
lemma e116{x:ℝ}(h0:(5/19:ℝ)≤x)(h1:x≤(3/7:ℝ)):0 < d252 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d252]
 have hx:0<x-(5/19):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d252]
 have hy:0<(3/7)-x:=by linarith
 rw[show d252 x=((962252395547851765:ℝ)/(2^8*11^9:ℝ))*((3/7)-x)^9+((5809174966932609069:ℝ)/(2^7*11^9:ℝ))*(x-(5/19))*((3/7)-x)^8+((14913906943385145213:ℝ)/(2^6*11^9:ℝ))*(x-(5/19))^2*((3/7)-x)^7+((2704911593435126943:ℝ)/(2^2*11^9:ℝ))*(x-(5/19))^3*((3/7)-x)^6+((157694303977053147927:ℝ)/(2^7*11^9:ℝ))*(x-(5/19))^4*((3/7)-x)^5+((94043142896976789635:ℝ)/(2^6*11^9:ℝ))*(x-(5/19))^5*((3/7)-x)^4+((73739840112390394509:ℝ)/(2^6*11^9:ℝ))*(x-(5/19))^6*((3/7)-x)^3+((2298635115103830545:ℝ)/(2^2*11^9:ℝ))*(x-(5/19))^7*((3/7)-x)^2+((5*7*19^8*23*3106993:ℝ)/(2^8*11^9:ℝ))*(x-(5/19))^8*((3/7)-x)+((3*19^9*199*14083:ℝ)/(2^7*11^9:ℝ))*(x-(5/19))^9 by unfold d252;ring]
 positivity
lemma e117{x:ℝ}(h0:(1/4:ℝ)≤x)(h1:x≤(7/26:ℝ)):0 < d223 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d223]
 have hx:0<x-(1/4):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d223]
 have hy:0<(7/26)-x:=by linarith
 rw[show d223 x=13^17*11287284941*((7/26)-x)^17+2*7*13^16*317*567323863*(x-(1/4))*((7/26)-x)^16+2^4*13^15*541*30535144147*(x-(1/4))^2*((7/26)-x)^15+2^5*13^14*1450819*373560931*(x-(1/4))^3*((7/26)-x)^14+2^8*13^13*3111847609500401*(x-(1/4))^4*((7/26)-x)^13+2^8*11*13^12*19*829*612892300807*(x-(1/4))^5*((7/26)-x)^12+2^8*13^11*9289129*300096280999*(x-(1/4))^6*((7/26)-x)^11+2029323398504706427616782652187136*(x-(1/4))^7*((7/26)-x)^10+2561485545617156532211767968143872*(x-(1/4))^8*((7/26)-x)^9+2586714953033403527862833648702464*(x-(1/4))^9*((7/26)-x)^8+2089877437738392348233589420462080*(x-(1/4))^10*((7/26)-x)^7+1343178030876793282040106665598976*(x-(1/4))^11*((7/26)-x)^6+678321679137577903350820604182528*(x-(1/4))^12*((7/26)-x)^5+263523117541079883447776454246400*(x-(1/4))^13*((7/26)-x)^4+76055539568521408115094225747968*(x-(1/4))^14*((7/26)-x)^3+15366125527915444535924640579584*(x-(1/4))^15*((7/26)-x)^2+1940442672550027426203348303872*(x-(1/4))^16*((7/26)-x)+115318972334730451442622136320*(x-(1/4))^17 by unfold d223;ring]
 positivity
lemma e118{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(7/19:ℝ)):0 < d190 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d190]
 have hy:0<(7/19)-x:=by linarith
 rw[show d190 x=((1083:ℝ)/(49:ℝ))*(x-0)*((7/19)-x)^2+((1634:ℝ)/(49:ℝ))*(x-0)^2*((7/19)-x)+((845:ℝ)/(49:ℝ))*(x-0)^3 by unfold d190;ring]
 positivity
lemma e119{x:ℝ}(h0:(5/19:ℝ)≤x)(h1:x≤(2/5:ℝ)):0 < d89 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d89]
 have hx:0<x-(5/19):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d89]
 have hy:0<(2/5)-x:=by linarith
 rw[show d89 x=((5^14*7993*119069*25737121:ℝ)/(13^13:ℝ))*((2/5)-x)^14+((2013397265810149077148437500:ℝ)/(13^13:ℝ))*(x-(5/19))*((2/5)-x)^13+((966294579391005221435546875:ℝ)/(13^12:ℝ))*(x-(5/19))^2*((2/5)-x)^12+((3699331048578409136816406250:ℝ)/(13^12:ℝ))*(x-(5/19))^3*((2/5)-x)^11+((9699224887018213829638671875:ℝ)/(13^12:ℝ))*(x-(5/19))^4*((2/5)-x)^10+((18399921738195749552015625000:ℝ)/(13^12:ℝ))*(x-(5/19))^5*((2/5)-x)^9+((25999121602606700435589453125:ℝ)/(13^12:ℝ))*(x-(5/19))^6*((2/5)-x)^8+((3*5^7*19^7*132357498738187:ℝ)/(13^12:ℝ))*(x-(5/19))^7*((2/5)-x)^7+((22352275664997278014009171875:ℝ)/(13^12:ℝ))*(x-(5/19))^8*((2/5)-x)^6+((13480299043244107504527243750:ℝ)/(13^12:ℝ))*(x-(5/19))^9*((2/5)-x)^5+((5^4*19^10*1549410505679:ℝ)/(13^12:ℝ))*(x-(5/19))^10*((2/5)-x)^4+((2*5^3*19^11*62679504539:ℝ)/(13^12:ℝ))*(x-(5/19))^11*((2/5)-x)^3+((3^3*5^2*19^12*241072373:ℝ)/(13^12:ℝ))*(x-(5/19))^12*((2/5)-x)^2+((2*5*19^13*601*1965443:ℝ)/(13^13:ℝ))*(x-(5/19))^13*((2/5)-x)+((3^2*7*19^14*331*1009:ℝ)/(13^13:ℝ))*(x-(5/19))^14 by unfold d89;ring]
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
lemma e123{x:ℝ}(h0:(5/19:ℝ)≤x)(h1:x≤(21/53:ℝ)):0 < d213 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d213]
 have hx:0<x-(5/19):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d213]
 have hy:0<(21/53)-x:=by linarith
 rw[show d213 x=((5^2*53^11*421*1579*29137:ℝ)/(2^6*67^11:ℝ))*((21/53)-x)^11+((5*7*19*53^10*251*509*24949843:ℝ)/(2^9*67^11:ℝ))*(x-(5/19))*((21/53)-x)^10+((3^2*5*19^2*53^9*139*4861*49484077:ℝ)/(2^9*67^11:ℝ))*(x-(5/19))^2*((21/53)-x)^9+((19^3*53^8*6701*473929475161:ℝ)/(2^7*67^11:ℝ))*(x-(5/19))^3*((21/53)-x)^8+((719856687437761640726933974777283:ℝ)/(2^5*67^11:ℝ))*(x-(5/19))^4*((21/53)-x)^7+((19^5*53^6*24107*1456267*4676951:ℝ)/(2^8*67^11:ℝ))*(x-(5/19))^5*((21/53)-x)^6+((19^6*53^5*534939181861697507:ℝ)/(2^8*67^11:ℝ))*(x-(5/19))^6*((21/53)-x)^5+((19^7*53^4*127*4130837*612523853:ℝ)/(2^6*67^11:ℝ))*(x-(5/19))^7*((21/53)-x)^4+((19^8*53^3*107*6769171*380444387:ℝ)/(2^5*67^11:ℝ))*(x-(5/19))^8*((21/53)-x)^3+((4611440910354731572934741815613409:ℝ)/(2^9*67^11:ℝ))*(x-(5/19))^9*((21/53)-x)^2+((19^10*53*3461*1019639109765359:ℝ)/(2^9*67^11:ℝ))*(x-(5/19))^10*((21/53)-x)+((3*7*19^11*1759*6883*1091100947:ℝ)/(2^7*67^11:ℝ))*(x-(5/19))^11 by unfold d213;ring]
 positivity
lemma e124{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d50 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d50 x=6*(x-0)*((1/2)-x)+(x-0)^2 by unfold d50;ring]
 positivity
lemma e125{x:ℝ}(h0:(1/4:ℝ)≤x)(h1:x≤(4/15:ℝ)):0 < d155 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d155]
 have hx:0<x-(1/4):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d155]
 have hy:0<(4/15)-x:=by linarith
 rw[show d155 x=3^13*5^13*149*337*1051*((4/15)-x)^13+2^8*3^15*5^12*1500853*(x-(1/4))*((4/15)-x)^12+8142736035894918750000000*(x-(1/4))^2*((4/15)-x)^11+30110533061306866875000000*(x-(1/4))^3*((4/15)-x)^10+75932979156251941500000000*(x-(1/4))^4*((4/15)-x)^9+137902136886049546800000000*(x-(1/4))^5*((4/15)-x)^8+185555800851909825600000000*(x-(1/4))^6*((4/15)-x)^7+187299547148297018880000000*(x-(1/4))^7*((4/15)-x)^6+141826751154579144499200000*(x-(1/4))^8*((4/15)-x)^5+79569076174839707074560000*(x-(1/4))^9*((4/15)-x)^4+32148591522476320751616000*(x-(1/4))^10*((4/15)-x)^3+8858242364426566395494400*(x-(1/4))^11*((4/15)-x)^2+1491945988091971035463680*(x-(1/4))^12*((4/15)-x)+116002298838851902242816*(x-(1/4))^13 by unfold d155;ring]
 positivity
lemma e126{x:ℝ}(h0:(1/4:ℝ)≤x)(h1:x≤(7/26:ℝ)):0 < d137 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d137]
 have hx:0<x-(1/4):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d137]
 have hy:0<(7/26)-x:=by linarith
 rw[show d137 x=13^11*199*18521*((7/26)-x)^11+2*13^10*11299*23603*(x-(1/4))*((7/26)-x)^10+372169026531145340276*(x-(1/4))^2*((7/26)-x)^9+1130513899263971107704*(x-(1/4))^3*((7/26)-x)^8+2289993686108403988960*(x-(1/4))^4*((7/26)-x)^7+3247907059431606734656*(x-(1/4))^5*((7/26)-x)^6+3291217617206536817280*(x-(1/4))^6*((7/26)-x)^5+2382824522575617865472*(x-(1/4))^7*((7/26)-x)^4+1207910427411033798400*(x-(1/4))^8*((7/26)-x)^3+408313655302186789376*(x-(1/4))^9*((7/26)-x)^2+82834377288697881600*(x-(1/4))^10*((7/26)-x)+7640281631005448192*(x-(1/4))^11 by unfold d137;ring]
 positivity
lemma e127{x:ℝ}(h0:(6/17:ℝ)≤x)(h1:x≤(11/31:ℝ)):0 < d145 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d145]
 have hx:0<x-(6/17):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d145]
 have hy:0<(11/31)-x:=by linarith
 rw[show d145 x=2*3*31^14*133117*209381691601*((11/31)-x)^14+17*31^13*4513*519119*1823446711*(x-(6/17))*((11/31)-x)^13+3*5*17^2*31^12*13186457*256149493427*(x-(6/17))^2*((11/31)-x)^12+2^4*17^3*31^11*83*643*1279*338585103037*(x-(6/17))^3*((11/31)-x)^11+2^3*17^4*31^10*83*8693*321452871545857*(x-(6/17))^4*((11/31)-x)^10+5*7*17^5*19^2*31^9*53*10111352653999823*(x-(6/17))^5*((11/31)-x)^9+17^6*23*31^8*21649*7294117*5102569321*(x-(6/17))^6*((11/31)-x)^8+17^7*31^7*89^2*265831*18353110576111*(x-(6/17))^7*((11/31)-x)^7+13*17^9*31^6*9803*28479248738869751*(x-(6/17))^8*((11/31)-x)^6+17^9*31^5*37*7103*285576072117739069*(x-(6/17))^9*((11/31)-x)^5+3*17^10*31^4*22823975357690351268793*(x-(6/17))^10*((11/31)-x)^4+46385327842276805673435191361563297238130*(x-(6/17))^11*((11/31)-x)^3+2*3*17^12*31^2*3454014160019980515353*(x-(6/17))^12*((11/31)-x)^2+3*5*17^13*31*387836848507590562933*(x-(6/17))^13*((11/31)-x)+3*7*11*17^14*3282305598354868829*(x-(6/17))^14 by unfold d145;ring]
 positivity
lemma e128{x:ℝ}(h0:(1/4:ℝ)≤x)(h1:x≤(8/31:ℝ)):0 < d171 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d171]
 have hx:0<x-(1/4):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d171]
 have hy:0<(8/31)-x:=by linarith
 rw[show d171 x=2^2*31^15*2749*16361*((8/31)-x)^15+2^3*3*7*31^14*59*8550253*(x-(1/4))*((8/31)-x)^14+2^7*31^13*145552260109*(x-(1/4))^2*((8/31)-x)^13+2^8*5*19*31^12*104247291391*(x-(1/4))^3*((8/31)-x)^12+2^13*5*31^11*571*10212170989*(x-(1/4))^4*((8/31)-x)^11+2^10*3*31^10*4326611*1241423507*(x-(1/4))^5*((8/31)-x)^10+22831444312918884976602011293806592*(x-(1/4))^6*((8/31)-x)^9+2^14*31^9*68638843664112577*(x-(1/4))^7*((8/31)-x)^8+2^17*31^7*29443*283646646809833*(x-(1/4))^8*((8/31)-x)^7+2^20*7^2*31^6*1451*358566175310923*(x-(1/4))^9*((8/31)-x)^6+2^20*31^5*480265682327272210709*(x-(1/4))^10*((8/31)-x)^5+2^24*31^4*5424161*78975825297557*(x-(1/4))^11*((8/31)-x)^4+2240727750306099138357884140650496*(x-(1/4))^12*((8/31)-x)^3+523690989210057953241441310343168*(x-(1/4))^13*((8/31)-x)^2+75766414625755811410546001969152*(x-(1/4))^14*((8/31)-x)+2^33*5*43*2769802412630367931*(x-(1/4))^15 by unfold d171;ring]
 positivity
lemma e129{x:ℝ}(h0:(10/21:ℝ)≤x)(h1:x<(1/2:ℝ)):1 < d231 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d231]
 have hx:0<x-(10/21):=by linarith
 have hy:0<(1/2)-x:=by linarith
 have hP:0<d231 x - 1:=by
  rw[show d231 x - 1=767360*((1/2)-x)^5+14212128*(x-(10/21))*((1/2)-x)^4+50238720*(x-(10/21))^2*((1/2)-x)^3+73161900*(x-(10/21))^3*((1/2)-x)^2+48620250*(x-(10/21))^4*((1/2)-x)+3^6*7^5*(x-(10/21))^5 by unfold d231;ring]
  positivity
 linarith
lemma e130{x:ℝ}(h0:(8/23:ℝ)≤x)(h1:x≤(14/37:ℝ)):0 < d119 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d119]
 have hx:0<x-(8/23):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d119]
 have hy:0<(14/37)-x:=by linarith
 rw[show d119 x=((3^3*37^8*2903822587:ℝ)/(2^8*13^8:ℝ))*((14/37)-x)^8+((5*23*37^7*67*1499998727:ℝ)/(2^7*13^8:ℝ))*(x-(8/23))*((14/37)-x)^7+((3824196695181299656627071:ℝ)/(2^7*13^8:ℝ))*(x-(8/23))^2*((14/37)-x)^6+((7615401503131951813723259:ℝ)/(2^7*13^8:ℝ))*(x-(8/23))^3*((14/37)-x)^5+((2369128985839259656669903:ℝ)/(2^5*13^8:ℝ))*(x-(8/23))^4*((14/37)-x)^4+((7545794867476163350043825:ℝ)/(2^7*13^8:ℝ))*(x-(8/23))^5*((14/37)-x)^3+((3754557269044601931103401:ℝ)/(2^7*13^8:ℝ))*(x-(8/23))^6*((14/37)-x)^2+((23^7*37*8472120208219:ℝ)/(2^7*13^8:ℝ))*(x-(8/23))^7*((14/37)-x)+((265422435140415737537887:ℝ)/(2^8*13^8:ℝ))*(x-(8/23))^8 by unfold d119;ring]
 positivity
lemma e131{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(11/26:ℝ)):0 < d248 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d248]
 have hy:0<(11/26)-x:=by linarith
 rw[show d248 x=((2^7*13^7:ℝ)/(11^7:ℝ))*((11/26)-x)^7+((2^7*7*13^7:ℝ)/(11^7:ℝ))*(x-0)*((11/26)-x)^6+((167230367200:ℝ)/(11^7:ℝ))*(x-0)^2*((11/26)-x)^5+((274533358736:ℝ)/(11^7:ℝ))*(x-0)^3*((11/26)-x)^4+((268912501208:ℝ)/(11^7:ℝ))*(x-0)^4*((11/26)-x)^3+((157277838900:ℝ)/(11^7:ℝ))*(x-0)^5*((11/26)-x)^2+((50867068694:ℝ)/(11^7:ℝ))*(x-0)^6*((11/26)-x)+((7027365581:ℝ)/(11^7:ℝ))*(x-0)^7 by unfold d248;ring]
 positivity
lemma e132{x:ℝ}(h0:(10/23:ℝ)≤x)(h1:x≤(14/29:ℝ)):1 < d256 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d256]
 have hx:0<x-(10/23):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d256]
 have hy:0<(14/29)-x:=by linarith
 have hP:0<d256 x - 1:=by
  rw[show d256 x - 1=((5*29^9*41*163*19973:ℝ)/(2^44:ℝ))*((14/29)-x)^9+((23*29^8*31*263*8267041:ℝ)/(2^44:ℝ))*(x-(10/23))*((14/29)-x)^8+((23^2*29^7*162642462211:ℝ)/(2^42:ℝ))*(x-(10/23))^2*((14/29)-x)^7+((23^3*29^6*598877*1191457:ℝ)/(2^42:ℝ))*(x-(10/23))^3*((14/29)-x)^6+((20738129116719134697600553:ℝ)/(2^43:ℝ))*(x-(10/23))^4*((14/29)-x)^5+((23^5*29^4*5739466676191:ℝ)/(2^43:ℝ))*(x-(10/23))^5*((14/29)-x)^4+((10553869417194581001389123:ℝ)/(2^42:ℝ))*(x-(10/23))^6*((14/29)-x)^3+((5334312562996495215377887:ℝ)/(2^42:ℝ))*(x-(10/23))^7*((14/29)-x)^2+((3*23^8*29*59*15340217803:ℝ)/(2^44:ℝ))*(x-(10/23))^8*((14/29)-x)+((7*23^9*1279*4127*11719:ℝ)/(2^44:ℝ))*(x-(10/23))^9 by unfold d256;ring]
  positivity
 linarith
lemma e133{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(7/19:ℝ)):0 < d52 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d52]
 have hy:0<(7/19)-x:=by linarith
 rw[show d52 x=((19^5:ℝ)/(7^5:ℝ))*((7/19)-x)^5+((10556001:ℝ)/(7^5:ℝ))*(x-0)*((7/19)-x)^4+((19479560:ℝ)/(7^5:ℝ))*(x-0)^2*((7/19)-x)^3+((18253965:ℝ)/(7^5:ℝ))*(x-0)^3*((7/19)-x)^2+((8095235:ℝ)/(7^5:ℝ))*(x-0)^4*((7/19)-x)+((1156893:ℝ)/(7^5:ℝ))*(x-0)^5 by unfold d52;ring]
 positivity
lemma e134{x:ℝ}(h0:(4/15:ℝ)≤x)(h1:x≤(13/33:ℝ)):0 < d221 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d221]
 have hx:0<x-(4/15):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d221]
 have hy:0<(13/33)-x:=by linarith
 rw[show d221 x=((2^2*11^15*53*39581*12403361197:ℝ)/(3^15*7^15:ℝ))*((13/33)-x)^15+((5*11^14*3083*3371*125978696003:ℝ)/(3^14*7^15:ℝ))*(x-(4/15))*((13/33)-x)^14+((2*5^2*11^13*83*19642626992983367:ℝ)/(3^14*7^14:ℝ))*(x-(4/15))^2*((13/33)-x)^13+((41066646106635340576982753192851375:ℝ)/(3^15*7^14:ℝ))*(x-(4/15))^3*((13/33)-x)^12+((2^4*5^4*11^11*16043403488782739777:ℝ)/(3^14*7^14:ℝ))*(x-(4/15))^4*((13/33)-x)^11+((111578744361367207619400665825284375:ℝ)/(3^14*7^14:ℝ))*(x-(4/15))^5*((13/33)-x)^10+((615050983363297601446177159160187500:ℝ)/(3^15*7^14:ℝ))*(x-(4/15))^6*((13/33)-x)^9+((675194829299851759489008740217500000:ℝ)/(3^13*7^15:ℝ))*(x-(4/15))^7*((13/33)-x)^8+((5^9*11^7*18701*1037670094747336993:ℝ)/(3^13*7^15:ℝ))*(x-(4/15))^8*((13/33)-x)^7+((805559370110702034366983231175781250:ℝ)/(3^15*7^14:ℝ))*(x-(4/15))^9*((13/33)-x)^6+((175300573090652831466618352070312500:ℝ)/(3^14*7^14:ℝ))*(x-(4/15))^10*((13/33)-x)^5+((86536595239350384277640895507812500:ℝ)/(3^14*7^14:ℝ))*(x-(4/15))^11*((13/33)-x)^4+((93849206675645837482519959472656250:ℝ)/(3^15*7^14:ℝ))*(x-(4/15))^12*((13/33)-x)^3+((7821809806575579656432368164062500:ℝ)/(3^14*7^14:ℝ))*(x-(4/15))^13*((13/33)-x)^2+((8470426653824806099215515136718750:ℝ)/(3^14*7^15:ℝ))*(x-(4/15))^14*((13/33)-x)+((5^15*13*373*207941*59614270024307:ℝ)/(3^15*7^15:ℝ))*(x-(4/15))^15 by unfold d221;ring]
 positivity
lemma e135{x:ℝ}(h0:(1/4:ℝ)≤x)(h1:x≤(7/26:ℝ)):0 < d16 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d16]
 have hx:0<x-(1/4):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d16]
 have hy:0<(7/26)-x:=by linarith
 rw[show d16 x=13^12*61*96353*((7/26)-x)^12+1594333858574745329496*(x-(1/4))*((7/26)-x)^11+8491043237911590601752*(x-(1/4))^2*((7/26)-x)^10+27346907859381537168352*(x-(1/4))^3*((7/26)-x)^9+59307310528003364423792*(x-(1/4))^4*((7/26)-x)^8+91217544617232491677440*(x-(1/4))^5*((7/26)-x)^7+101993356352718405243136*(x-(1/4))^6*((7/26)-x)^6+83504082934754756205568*(x-(1/4))^7*((7/26)-x)^5+49660921924820506217216*(x-(1/4))^8*((7/26)-x)^4+20910913179384207456256*(x-(1/4))^9*((7/26)-x)^3+5913806243597319821312*(x-(1/4))^10*((7/26)-x)^2+1007768364350332362752*(x-(1/4))^11*((7/26)-x)+78177262482692771840*(x-(1/4))^12 by unfold d16;ring]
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
lemma e138{x:ℝ}(h0:(1/4:ℝ)≤x)(h1:x≤(7/26:ℝ)):0 < d143 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d143]
 have hx:0<x-(1/4):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d143]
 have hy:0<(7/26)-x:=by linarith
 rw[show d143 x=13^15*71*271*8297*((7/26)-x)^15+2*13^14*59*61*4412099*(x-(1/4))*((7/26)-x)^14+2^2*13^13*31*32909*722411*(x-(1/4))^2*((7/26)-x)^13+3946212444237559720858104744*(x-(1/4))^3*((7/26)-x)^12+12073435314065052155799743120*(x-(1/4))^4*((7/26)-x)^11+27085754605315186889466906912*(x-(1/4))^5*((7/26)-x)^10+46029731844768214367909284928*(x-(1/4))^6*((7/26)-x)^9+60338714857638594143410730112*(x-(1/4))^7*((7/26)-x)^8+61514364903889219070639750912*(x-(1/4))^8*((7/26)-x)^7+48773374677613211913564659200*(x-(1/4))^9*((7/26)-x)^6+29830316529637067727355943936*(x-(1/4))^10*((7/26)-x)^5+13820852525577845844461680640*(x-(1/4))^11*((7/26)-x)^4+4695607530331004627241414656*(x-(1/4))^12*((7/26)-x)^3+1104406928573573686416662528*(x-(1/4))^13*((7/26)-x)^2+160795663574941013772255232*(x-(1/4))^14*((7/26)-x)+10924779809520385056145408*(x-(1/4))^15 by unfold d143;ring]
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
lemma e143{x:ℝ}(h0:(5/19:ℝ)≤x)(h1:x≤(2/5:ℝ)):0 < d78 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d78]
 have hx:0<x-(5/19):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d78]
 have hy:0<(2/5)-x:=by linarith
 rw[show d78 x=((589016075281250000:ℝ)/(13^9:ℝ))*((2/5)-x)^9+((5048142619593359375:ℝ)/(13^9:ℝ))*(x-(5/19))*((2/5)-x)^8+((19069535540300703125:ℝ)/(13^9:ℝ))*(x-(5/19))^2*((2/5)-x)^7+((41610131304898968750:ℝ)/(13^9:ℝ))*(x-(5/19))^3*((2/5)-x)^6+((57670852599779768750:ℝ)/(13^9:ℝ))*(x-(5/19))^4*((2/5)-x)^5+((52478021999619205000:ℝ)/(13^9:ℝ))*(x-(5/19))^5*((2/5)-x)^4+((31189649131103547750:ℝ)/(13^9:ℝ))*(x-(5/19))^6*((2/5)-x)^3+((11573942272715030200:ℝ)/(13^9:ℝ))*(x-(5/19))^7*((2/5)-x)^2+((2394770873144443610:ℝ)/(13^9:ℝ))*(x-(5/19))^8*((2/5)-x)+((19^9*630907:ℝ)/(13^9:ℝ))*(x-(5/19))^9 by unfold d78;ring]
 positivity
lemma e144{x:ℝ}(h0:(8/23:ℝ)≤x)(h1:x≤(14/37:ℝ)):0 < d63 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d63]
 have hx:0<x-(8/23):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d63]
 have hy:0<(14/37)-x:=by linarith
 rw[show d63 x=((5*37^7*349*1019687:ℝ)/(2^7*13^7:ℝ))*((14/37)-x)^7+((23*37^6*1601*12291607:ℝ)/(2^7*13^7:ℝ))*(x-(8/23))*((14/37)-x)^6+((3418564770260660377463:ℝ)/(2^7*13^7:ℝ))*(x-(8/23))^2*((14/37)-x)^5+((5585572558216553403253:ℝ)/(2^7*13^7:ℝ))*(x-(8/23))^3*((14/37)-x)^4+((5470198331193356343361:ℝ)/(2^7*13^7:ℝ))*(x-(8/23))^4*((14/37)-x)^3+((3210823200119720047579:ℝ)/(2^7*13^7:ℝ))*(x-(8/23))^5*((14/37)-x)^2+((23^6*37*190931743721:ℝ)/(2^7*13^7:ℝ))*(x-(8/23))^6*((14/37)-x)+((23^7*911*47004127:ℝ)/(2^7*13^7:ℝ))*(x-(8/23))^7 by unfold d63;ring]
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
lemma e148{x:ℝ}(h0:(5/19:ℝ)≤x)(h1:x≤(3/7:ℝ)):0 < d180 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d180]
 have hx:0<x-(5/19):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d180]
 have hy:0<(3/7)-x:=by linarith
 rw[show d180 x=((7^9*38906038117:ℝ)/(2^8*11^9:ℝ))*((3/7)-x)^9+((13602699090469719027:ℝ)/(2^8*11^9:ℝ))*(x-(5/19))*((3/7)-x)^8+((13685431133057663007:ℝ)/(2^6*11^9:ℝ))*(x-(5/19))^2*((3/7)-x)^7+((16837137063929366961:ℝ)/(2^5*11^9:ℝ))*(x-(5/19))^3*((3/7)-x)^6+((111269873374536460857:ℝ)/(2^7*11^9:ℝ))*(x-(5/19))^4*((3/7)-x)^5+((126921977701005703335:ℝ)/(2^7*11^9:ℝ))*(x-(5/19))^5*((3/7)-x)^4+((49458742666499146687:ℝ)/(2^6*11^9:ℝ))*(x-(5/19))^6*((3/7)-x)^3+((3143881230850834747:ℝ)/(2^3*11^9:ℝ))*(x-(5/19))^7*((3/7)-x)^2+((7*19^8*29*8719801:ℝ)/(2^8*11^9:ℝ))*(x-(5/19))^8*((3/7)-x)+((19^9*12400397:ℝ)/(2^8*11^9:ℝ))*(x-(5/19))^9 by unfold d180;ring]
 positivity
lemma e149{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d55 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d55 x=32*((1/2)-x)^5+144*(x-0)*((1/2)-x)^4+272*(x-0)^2*((1/2)-x)^3+260*(x-0)^3*((1/2)-x)^2+128*(x-0)^4*((1/2)-x)+23*(x-0)^5 by unfold d55;ring]
 positivity
lemma e150{x:ℝ}(h0:(1/4:ℝ)≤x)(h1:x≤(7/26:ℝ)):0 < d92 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d92]
 have hx:0<x-(1/4):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d92]
 have hy:0<(7/26)-x:=by linarith
 rw[show d92 x=13^19*73*14990407*((7/26)-x)^18+2^4*13^17*200485804889*(x-(1/4))*((7/26)-x)^17+2^2*13^18*179*691*4075657*(x-(1/4))^2*((7/26)-x)^16+2^6*3*13^15*118011576073121*(x-(1/4))^3*((7/26)-x)^15+2^6*13^14*487*55259*613304897*(x-(1/4))^4*((7/26)-x)^14+2^8*13^13*89*2521*13297*47991127*(x-(1/4))^5*((7/26)-x)^13+2^8*5*7*13^12*7459*2021609*7258871*(x-(1/4))^6*((7/26)-x)^12+37062686692154837349302578017659904*(x-(1/4))^7*((7/26)-x)^11+2^9*13^10*191*3560566650262813151*(x-(1/4))^8*((7/26)-x)^10+49977578823473109392554530174111744*(x-(1/4))^9*((7/26)-x)^9+2^11*13^8*29*864742652458135276799*(x-(1/4))^10*((7/26)-x)^8+28179037299482276001862038683598848*(x-(1/4))^11*((7/26)-x)^7+15074465637224639042891679984467968*(x-(1/4))^12*((7/26)-x)^6+6315386221738557934094477382189056*(x-(1/4))^13*((7/26)-x)^5+2021542310913847643143316620378112*(x-(1/4))^14*((7/26)-x)^4+475435614839985253545203724451840*(x-(1/4))^15*((7/26)-x)^3+76972906803090246967184720592896*(x-(1/4))^16*((7/26)-x)^2+7595322725768420782414562852864*(x-(1/4))^17*((7/26)-x)+339235959355321293999389802496*(x-(1/4))^18 by unfold d92;ring]
 positivity
lemma e151{x:ℝ}(h0:(1/4:ℝ)≤x)(h1:x≤(5/19:ℝ)):0 < d62 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d62]
 have hx:0<x-(1/4):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d62]
 have hy:0<(5/19)-x:=by linarith
 rw[show d62 x=5*19^15*2311*89227*((5/19)-x)^15+2^2*19^14*449*10663*15307*(x-(1/4))*((5/19)-x)^14+2^4*19^13*15391*157938023*(x-(1/4))^2*((5/19)-x)^13+2^6*19^12*59*4289*197236847*(x-(1/4))^3*((5/19)-x)^12+2^10*7*19^11*67*5861*64522853*(x-(1/4))^4*((5/19)-x)^11+2^12*19^10*71*193*134910461531*(x-(1/4))^5*((5/19)-x)^10+2^18*19^9*912325228691143*(x-(1/4))^6*((5/19)-x)^9+98960315205141390709666056093696*(x-(1/4))^7*((5/19)-x)^8+98692376775071542292816392159232*(x-(1/4))^8*((5/19)-x)^7+76548907866177404058622998085632*(x-(1/4))^9*((5/19)-x)^6+45800137291648530222967594942464*(x-(1/4))^10*((5/19)-x)^5+20758531425170797005592055513088*(x-(1/4))^11*((5/19)-x)^4+6899270891604629686010471514112*(x-(1/4))^12*((5/19)-x)^3+1587389505416959676201920626688*(x-(1/4))^13*((5/19)-x)^2+226079770310626197895236288512*(x-(1/4))^14*((5/19)-x)+15025182139228890916964007936*(x-(1/4))^15 by unfold d62;ring]
 positivity
lemma e152{x:ℝ}(h0:(1/4:ℝ)≤x)(h1:x≤(8/31:ℝ)):1 < d47 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d47]
 have hx:0<x-(1/4):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d47]
 have hy:0<(8/31)-x:=by linarith
 have hP:0<d47 x - 1:=by
  rw[show d47 x - 1=2^3*31^16*1997*18793*((8/31)-x)^16+2^2*3^2*31^15*4061487979*(x-(1/4))*((8/31)-x)^15+2^5*5*19*31^15*269*1315661*(x-(1/4))^2*((8/31)-x)^14+2^9*3*31^13*3079580349007*(x-(1/4))^3*((8/31)-x)^13+2^10*31^12*47*106331*91221203*(x-(1/4))^4*((8/31)-x)^12+2^12*3*31^11*46444219*59560967*(x-(1/4))^5*((8/31)-x)^11+2^12*5*31^10*12301*7498175204813*(x-(1/4))^6*((8/31)-x)^10+2^16*31^9*643*1939199241979169*(x-(1/4))^7*((8/31)-x)^9+2^19*3*31^8*227*7789019582775461*(x-(1/4))^8*((8/31)-x)^8+2055095309163721293697628477448519680*(x-(1/4))^9*((8/31)-x)^7+2^24*3*31^6*43*269*2710660271735959*(x-(1/4))^10*((8/31)-x)^6+742835173848589707124355892160495616*(x-(1/4))^11*((8/31)-x)^5+2^27*31^4*53197*45579892537842151*(x-(1/4))^12*((8/31)-x)^4+89667177157052797505511187017629696*(x-(1/4))^13*((8/31)-x)^3+2^29*31^2*36053410531701693504973*(x-(1/4))^14*((8/31)-x)^2+2396885047544291081820621877805056*(x-(1/4))^15*((8/31)-x)+144506467600979128380974056865792*(x-(1/4))^16 by unfold d47;ring]
  positivity
 linarith
lemma e153{x:ℝ}(h0:(5/19:ℝ)≤x)(h1:x≤(2/5:ℝ)):0 < d141 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d141]
 have hx:0<x-(5/19):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d141]
 have hy:0<(2/5)-x:=by linarith
 rw[show d141 x=((5^13*15902582985917:ℝ)/(13^11:ℝ))*((2/5)-x)^12+((5^11*19*257371931772589:ℝ)/(13^11:ℝ))*(x-(5/19))*((2/5)-x)^11+((1348997065056707978515625:ℝ)/(13^11:ℝ))*(x-(5/19))^2*((2/5)-x)^10+((4633794002054930419921875:ℝ)/(13^11:ℝ))*(x-(5/19))^3*((2/5)-x)^9+((10789948381481724166015625:ℝ)/(13^11:ℝ))*(x-(5/19))^4*((2/5)-x)^8+((17962722280322846110546875:ℝ)/(13^11:ℝ))*(x-(5/19))^5*((2/5)-x)^7+((21945862391825914228218750:ℝ)/(13^11:ℝ))*(x-(5/19))^6*((2/5)-x)^6+((19845871463172400989993750:ℝ)/(13^11:ℝ))*(x-(5/19))^7*((2/5)-x)^5+((13194890628960509030947500:ℝ)/(13^11:ℝ))*(x-(5/19))^8*((2/5)-x)^4+((6294080063364957520736750:ℝ)/(13^11:ℝ))*(x-(5/19))^9*((2/5)-x)^3+((2^4*5^3*19^10*166797571:ℝ)/(13^11:ℝ))*(x-(5/19))^10*((2/5)-x)^2+((2^2*5*19^11*491*355379:ℝ)/(13^11:ℝ))*(x-(5/19))^11*((2/5)-x)+((2^3*19^12*12487:ℝ)/(13^9:ℝ))*(x-(5/19))^12 by unfold d141;ring]
 positivity
lemma e154{x:ℝ}(h0:(5/19:ℝ)≤x)(h1:x≤(10/21:ℝ)):0 < d255 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d255]
 have hx:0<x-(5/19):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d255]
 have hy:0<(10/21)-x:=by linarith
 rw[show d255 x=((3^9*7^10*149*146278273:ℝ)/(5^9*17^9:ℝ))*((10/21)-x)^9+((1060730340881652514933776:ℝ)/(5^9*17^9:ℝ))*(x-(5/19))*((10/21)-x)^8+((4207525473147900053175459:ℝ)/(5^9*17^9:ℝ))*(x-(5/19))^2*((10/21)-x)^7+((9947369153350126674943641:ℝ)/(5^9*17^9:ℝ))*(x-(5/19))^3*((10/21)-x)^6+((15458020476150492704644929:ℝ)/(5^9*17^9:ℝ))*(x-(5/19))^4*((10/21)-x)^5+((16360804783486247526974259:ℝ)/(5^9*17^9:ℝ))*(x-(5/19))^5*((10/21)-x)^4+((11768635110275768113056801:ℝ)/(5^9*17^9:ℝ))*(x-(5/19))^6*((10/21)-x)^3+((5530885245250908746172984:ℝ)/(5^9*17^9:ℝ))*(x-(5/19))^7*((10/21)-x)^2+((1535725565832439809720816:ℝ)/(5^9*17^9:ℝ))*(x-(5/19))^8*((10/21)-x)+((19^9*41*23117*625483:ℝ)/(5^9*17^9:ℝ))*(x-(5/19))^9 by unfold d255;ring]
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
lemma e157{x:ℝ}(h0:(14/29:ℝ)≤x)(h1:x<(1/2:ℝ)):1 < d154 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d154]
 have hx:0<x-(14/29):=by linarith
 have hy:0<(1/2)-x:=by linarith
 have hP:0<d154 x - 1:=by
  rw[show d154 x - 1=24640*((1/2)-x)^4+733584*(x-(14/29))*((1/2)-x)^3+2099136*(x-(14/29))^2*((1/2)-x)^2+2097454*(x-(14/29))^3*((1/2)-x)+29^4*(x-(14/29))^4 by unfold d154;ring]
  positivity
 linarith
lemma e158{x:ℝ}(h0:(4/15:ℝ)≤x)(h1:x≤(11/28:ℝ)):0 < d88 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d88]
 have hx:0<x-(4/15):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d88]
 have hy:0<(11/28)-x:=by linarith
 rw[show d88 x=((2^26*7^12*37*233*2706364051:ℝ)/(53^12:ℝ))*((11/28)-x)^12+((266260139640988823287889563484160:ℝ)/(53^12:ℝ))*(x-(4/15))*((11/28)-x)^11+((1491897157491022747907563428249600:ℝ)/(53^12:ℝ))*(x-(4/15))^2*((11/28)-x)^10+((5036435809794141862491160805376000:ℝ)/(53^12:ℝ))*(x-(4/15))^3*((11/28)-x)^9+((11395690100922862308610783272960000:ℝ)/(53^12:ℝ))*(x-(4/15))^4*((11/28)-x)^8+((18179775717505256853567255859200000:ℝ)/(53^12:ℝ))*(x-(4/15))^5*((11/28)-x)^7+((20928503881902462780089877120000000:ℝ)/(53^12:ℝ))*(x-(4/15))^6*((11/28)-x)^6+((17473635559094659650836862480000000:ℝ)/(53^12:ℝ))*(x-(4/15))^7*((11/28)-x)^5+((10465146245979358850119921200000000:ℝ)/(53^12:ℝ))*(x-(4/15))^8*((11/28)-x)^4+((4362783814416804175870868250000000:ℝ)/(53^12:ℝ))*(x-(4/15))^9*((11/28)-x)^3+((1192507225940847652522844062500000:ℝ)/(53^12:ℝ))*(x-(4/15))^10*((11/28)-x)^2+((189436763384737526634895898437500:ℝ)/(53^12:ℝ))*(x-(4/15))^11*((11/28)-x)+((12911129894682631783834716796875:ℝ)/(53^12:ℝ))*(x-(4/15))^12 by unfold d88;ring]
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
lemma e165{x:ℝ}(h0:(8/23:ℝ)≤x)(h1:x≤(14/37:ℝ)):0 < d127 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d127]
 have hx:0<x-(8/23):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d127]
 have hy:0<(14/37)-x:=by linarith
 rw[show d127 x=((5*11*37^8*4211*105557:ℝ)/(2^8*13^8:ℝ))*((14/37)-x)^8+((23*37^7*1327*6373*18143:ℝ)/(2^7*13^8:ℝ))*(x-(8/23))*((14/37)-x)^7+((23^2*37^6*27073*31087207:ℝ)/(2^7*13^8:ℝ))*(x-(8/23))^2*((14/37)-x)^6+((2222870211310351255985975:ℝ)/(2^7*13^8:ℝ))*(x-(8/23))^3*((14/37)-x)^5+((674926307305350494808983:ℝ)/(2^5*13^8:ℝ))*(x-(8/23))^4*((14/37)-x)^4+((23^5*37^3*6426633807047:ℝ)/(2^7*13^8:ℝ))*(x-(8/23))^5*((14/37)-x)^3+((1014559021160521932260233:ℝ)/(2^7*13^8:ℝ))*(x-(8/23))^6*((14/37)-x)^2+((280197816168446651370661:ℝ)/(2^7*13^8:ℝ))*(x-(8/23))^7*((14/37)-x)+((3*23^8*6491*44308463:ℝ)/(2^8*13^8:ℝ))*(x-(8/23))^8 by unfold d127;ring]
 positivity
lemma e166{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(4003/12000:ℝ)):0 < d126 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d126]
 have hy:0<(4003/12000)-x:=by linarith
 rw[show d126 x=((2^40*3^8*5^24:ℝ)/(4003^8:ℝ))*((4003/12000)-x)^8+((2^35*3^7*5^21*91997:ℝ)/(4003^8:ℝ))*(x-0)*((4003/12000)-x)^7+((2^30*3^6*5^18*1601*2298391:ℝ)/(4003^8:ℝ))*(x-0)^2*((4003/12000)-x)^6+((2^25*3^5*5^15*769*47161*2304403:ℝ)/(4003^8:ℝ))*(x-0)^3*((4003/12000)-x)^5+((24435272917082168688384000000000000:ℝ)/(4003^8:ℝ))*(x-0)^4*((4003/12000)-x)^4+((18241900574037917873315904000000000:ℝ)/(4003^8:ℝ))*(x-0)^5*((4003/12000)-x)^3+((8442047475849346689443799024000000:ℝ)/(4003^8:ℝ))*(x-0)^6*((4003/12000)-x)^2+((2211574994424623410735907018244000:ℝ)/(4003^8:ℝ))*(x-0)^7*((4003/12000)-x)+((250651628160578629832773332253439:ℝ)/(4003^8:ℝ))*(x-0)^8 by unfold d126;ring]
 positivity
lemma e167{x:ℝ}(h0:(7/19:ℝ)≤x)(h1:x<(1/2:ℝ)):1 < d179 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d179]
 have hx:0<x-(7/19):=by linarith
 have hy:0<(1/2)-x:=by linarith
 have hP:0<d179 x - 1:=by
  rw[show d179 x - 1=((2576:ℝ)/(625:ℝ))*((1/2)-x)^4+((558904:ℝ)/(625:ℝ))*(x-(7/19))*((1/2)-x)^3+((1875756:ℝ)/(625:ℝ))*(x-(7/19))^2*((1/2)-x)^2+((2098854:ℝ)/(625:ℝ))*(x-(7/19))^3*((1/2)-x)+((781926:ℝ)/(625:ℝ))*(x-(7/19))^4 by unfold d179;ring]
  positivity
 linarith
lemma e168{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(10/31:ℝ)):0 < d21 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d21]
 have hy:0<(10/31)-x:=by linarith
 rw[show d21 x=((31^8:ℝ)/(2^8*5^7:ℝ))*(x-0)*((10/31)-x)^8+((3*19*31^7:ℝ)/(5000000:ℝ))*(x-0)^2*((10/31)-x)^7+((4949608028937:ℝ)/(5000000:ℝ))*(x-0)^3*((10/31)-x)^6+((8739878588129:ℝ)/(5000000:ℝ))*(x-0)^4*((10/31)-x)^5+((3759549633127:ℝ)/(2000000:ℝ))*(x-0)^5*((10/31)-x)^4+((31^4*6768569:ℝ)/(5000000:ℝ))*(x-0)^6*((10/31)-x)^3+((2472157063457:ℝ)/(5000000:ℝ))*(x-0)^7*((10/31)-x)^2+((515551901407:ℝ)/(5000000:ℝ))*(x-0)^8*((10/31)-x)+((159332682961:ℝ)/(2^8*5^7:ℝ))*(x-0)^9 by unfold d21;ring]
 positivity
lemma e169{x:ℝ}(h0:(1/4:ℝ)≤x)(h1:x≤(13/28:ℝ)):0 < d82 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d82]
 have hx:0<x-(1/4):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d82]
 have hy:0<(13/28)-x:=by linarith
 rw[show d82 x=((7^11*31*3307:ℝ)/(60466176:ℝ))*((13/28)-x)^10+((7^10*983*3559:ℝ)/(30233088:ℝ))*(x-(1/4))*((13/28)-x)^9+((5*7^8*33236179:ℝ)/(6718464:ℝ))*(x-(1/4))^2*((13/28)-x)^8+((920330311905473:ℝ)/(2519424:ℝ))*(x-(1/4))^3*((13/28)-x)^7+((6109072452738185:ℝ)/(2^9*3^9:ℝ))*(x-(1/4))^4*((13/28)-x)^6+((1137741385616395:ℝ)/(1679616:ℝ))*(x-(1/4))^5*((13/28)-x)^5+((5163611971495481:ℝ)/(2^9*3^9:ℝ))*(x-(1/4))^6*((13/28)-x)^4+((645164307589025:ℝ)/(2519424:ℝ))*(x-(1/4))^7*((13/28)-x)^3+((532663060188623:ℝ)/(6718464:ℝ))*(x-(1/4))^8*((13/28)-x)^2+((397620314681009:ℝ)/(30233088:ℝ))*(x-(1/4))^9*((13/28)-x)+((47497141451731:ℝ)/(60466176:ℝ))*(x-(1/4))^10 by unfold d82;ring]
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
lemma e172{x:ℝ}(h0:(1/4:ℝ)≤x)(h1:x≤(7/27:ℝ)):0 < d26 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d26]
 have hx:0<x-(1/4):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d26]
 have hy:0<(7/27)-x:=by linarith
 rw[show d26 x=3^42*29*4525991*((7/27)-x)^14+2^3*3^39*6169587119*(x-(1/4))*((7/27)-x)^13+2^4*3^36*19*66413*426763*(x-(1/4))^2*((7/27)-x)^12+2^12*3^33*5*17*3823*695329*(x-(1/4))^3*((7/27)-x)^11+2^12*3^30*5813*2870056879*(x-(1/4))^4*((7/27)-x)^10+2^10*3^27*17^2*1303*9515375833*(x-(1/4))^5*((7/27)-x)^9+2^14*3^26*5*5557*36059115119*(x-(1/4))^6*((7/27)-x)^8+2^15*3^21*138292216179821863*(x-(1/4))^7*((7/27)-x)^7+41223378060128808220364508561408*(x-(1/4))^8*((7/27)-x)^6+2^18*3^17*29*39711011*700517771*(x-(1/4))^9*((7/27)-x)^5+2^27*3^12*47*32503*124515571469*(x-(1/4))^10*((7/27)-x)^4+4901389437146860075406736752640*(x-(1/4))^11*((7/27)-x)^3+1217111812504725169220226121728*(x-(1/4))^12*((7/27)-x)^2+2^33*3^3*250703*3198175053833*(x-(1/4))^13*((7/27)-x)+2^29*5*28080053*174973571743*(x-(1/4))^14 by unfold d26;ring]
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
lemma e175{x:ℝ}(h0:(11/34:ℝ)≤x)(h1:x≤(13/40:ℝ)):1 < d136 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d136]
 have hx:0<x-(11/34):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d136]
 have hy:0<(13/40)-x:=by linarith
 have hP:0<d136 x - 1:=by
  rw[show d136 x - 1=2^22*3*5^10*197*4425585517*((13/40)-x)^10+1275399808429982720000000000*(x-(11/34))*((13/40)-x)^9+6658780713884581324800000000*(x-(11/34))^2*((13/40)-x)^8+20211664482598742835200000000*(x-(11/34))^3*((13/40)-x)^7+39671709515326580398592000000*(x-(11/34))^4*((13/40)-x)^6+52773846011587931987520000000*(x-(11/34))^5*((13/40)-x)^5+48289904326885010326633600000*(x-(11/34))^6*((13/40)-x)^4+30061035695150950286398080000*(x-(11/34))^7*((13/40)-x)^3+12199057377471872760526001600*(x-(11/34))^8*((13/40)-x)^2+2^3*5*17^9*614937540927341*(x-(11/34))^9*((13/40)-x)+312327808653173792910657490*(x-(11/34))^10 by unfold d136;ring]
  positivity
 linarith
lemma e176{x:ℝ}(h0:(5/19:ℝ)≤x)(h1:x≤(2/5:ℝ)):0 < d199 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d199]
 have hx:0<x-(5/19):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d199]
 have hy:0<(2/5)-x:=by linarith
 rw[show d199 x=((2927831327902783203125:ℝ)/(13^11:ℝ))*((2/5)-x)^11+((31678584445882011718750:ℝ)/(13^11:ℝ))*(x-(5/19))*((2/5)-x)^10+((156831771585330703125000:ℝ)/(13^11:ℝ))*(x-(5/19))^2*((2/5)-x)^9+((469954698044100917968750:ℝ)/(13^11:ℝ))*(x-(5/19))^3*((2/5)-x)^8+((949290027599559189140625:ℝ)/(13^11:ℝ))*(x-(5/19))^4*((2/5)-x)^7+((1360343486859622620750000:ℝ)/(13^11:ℝ))*(x-(5/19))^5*((2/5)-x)^6+((1413975873992960359368750:ℝ)/(13^11:ℝ))*(x-(5/19))^6*((2/5)-x)^5+((1067534238458148035430000:ℝ)/(13^11:ℝ))*(x-(5/19))^7*((2/5)-x)^4+((574029293881658519392125:ℝ)/(13^11:ℝ))*(x-(5/19))^8*((2/5)-x)^3+((5^2*19^9*25942871467:ℝ)/(13^11:ℝ))*(x-(5/19))^9*((2/5)-x)^2+((46504045262218073805945:ℝ)/(13^11:ℝ))*(x-(5/19))^10*((2/5)-x)+((19^11*40876373:ℝ)/(13^11:ℝ))*(x-(5/19))^11 by unfold d199;ring]
 positivity
lemma e177{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(7/19:ℝ)):0 < d246 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d246]
 have hy:0<(7/19)-x:=by linarith
 rw[show d246 x=((19^7:ℝ)/(7^7:ℝ))*((7/19)-x)^7+((17*19^6:ℝ)/(7^6:ℝ))*(x-0)*((7/19)-x)^6+((2169062724:ℝ)/(7^6:ℝ))*(x-0)^2*((7/19)-x)^5+((3324358389:ℝ)/(7^6:ℝ))*(x-0)^3*((7/19)-x)^4+((3130694524:ℝ)/(7^6:ℝ))*(x-0)^4*((7/19)-x)^3+((1822342801:ℝ)/(7^6:ℝ))*(x-0)^5*((7/19)-x)^2+((87030108:ℝ)/(7^5:ℝ))*(x-0)^6*((7/19)-x)+((632103141:ℝ)/(7^7:ℝ))*(x-0)^7 by unfold d246;ring]
 positivity
lemma e178{x:ℝ}(h0:(4/15:ℝ)≤x)(h1:x≤(21/53:ℝ)):0 < d69 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d69]
 have hx:0<x-(4/15):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d69]
 have hy:0<(21/53)-x:=by linarith
 rw[show d69 x=((3^3*53^12*3833*4133*199999:ℝ)/(103^12:ℝ))*((21/53)-x)^12+((2^3*3*5^2*53^11*90068019073073:ℝ)/(103^12:ℝ))*(x-(4/15))*((21/53)-x)^11+((2*3^2*5^2*53^10*2333*479629*30980161:ℝ)/(103^12:ℝ))*(x-(4/15))^2*((21/53)-x)^10+((2*3^3*5^3*53^9*126307*3187033920157:ℝ)/(103^12:ℝ))*(x-(4/15))^3*((21/53)-x)^9+((3^4*5^4*53^8*109*57539323478208149:ℝ)/(103^12:ℝ))*(x-(4/15))^4*((21/53)-x)^8+((30733413262009703369037110862640462500:ℝ)/(103^12:ℝ))*(x-(4/15))^5*((21/53)-x)^7+((34443844430547354586379772058672875000:ℝ)/(103^12:ℝ))*(x-(4/15))^6*((21/53)-x)^6+((3^7*5^8*53^5*1201*1249*52096503976679:ℝ)/(103^12:ℝ))*(x-(4/15))^7*((21/53)-x)^5+((3^8*5^8*7*53^4*46757*2439015342599413:ℝ)/(103^12:ℝ))*(x-(4/15))^8*((21/53)-x)^4+((6430146882110327281909603403250000000:ℝ)/(103^12:ℝ))*(x-(4/15))^9*((21/53)-x)^3+((1646395294372532791062380729296875000:ℝ)/(103^12:ℝ))*(x-(4/15))^10*((21/53)-x)^2+((235116843443254518015687528515625000:ℝ)/(103^12:ℝ))*(x-(4/15))^11*((21/53)-x)+((2*3^12*5^12*57571439*868631983753:ℝ)/(103^12:ℝ))*(x-(4/15))^12 by unfold d69;ring]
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
lemma e182{x:ℝ}(h0:(8/23:ℝ)≤x)(h1:x≤(14/37:ℝ)):0 < d24 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d24]
 have hx:0<x-(8/23):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d24]
 have hy:0<(14/37)-x:=by linarith
 rw[show d24 x=((3*5*37^6*163411:ℝ)/(38614472:ℝ))*((14/37)-x)^6+((139086548069064093:ℝ)/(2^5*13^6:ℝ))*(x-(8/23))*((14/37)-x)^5+((316751776093750163:ℝ)/(2^5*13^6:ℝ))*(x-(8/23))^2*((14/37)-x)^4+((189613632816050623:ℝ)/(77228944:ℝ))*(x-(8/23))^3*((14/37)-x)^3+((125345986404721971:ℝ)/(77228944:ℝ))*(x-(8/23))^4*((14/37)-x)^2+((86212822636368133:ℝ)/(2^5*13^6:ℝ))*(x-(8/23))^5*((14/37)-x)+((11926809097457779:ℝ)/(2^5*13^6:ℝ))*(x-(8/23))^6 by unfold d24;ring]
 positivity
lemma e183{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d227 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d227 x=8*((1/2)-x)^3+24*(x-0)*((1/2)-x)^2+22*(x-0)^2*((1/2)-x)+7*(x-0)^3 by unfold d227;ring]
 positivity
lemma e184{x:ℝ}(h0:(1/4:ℝ)≤x)(h1:x≤(7/27:ℝ)):0 < d153 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d153]
 have hx:0<x-(1/4):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d153]
 have hy:0<(7/27)-x:=by linarith
 rw[show d153 x=2*3^55*19*853*647363*((7/27)-x)^18+2^2*3^52*5*11*67*695300299*(x-(1/4))*((7/27)-x)^17+2^4*3^48*181*25471*96137843*(x-(1/4))^2*((7/27)-x)^16+2^6*3^46*13*411181721511601*(x-(1/4))^3*((7/27)-x)^15+2^8*3^42*7*220579*264216545693*(x-(1/4))^4*((7/27)-x)^14+2^12*3^39*5*13*17^2*19*139*39052147349*(x-(1/4))^5*((7/27)-x)^13+2^14*3^36*37*1471*1483*352839331139*(x-(1/4))^6*((7/27)-x)^12+2^14*3^34*7^3*1979*945817*687915253*(x-(1/4))^7*((7/27)-x)^11+2^16*3^31*5*7645387*107783968847417*(x-(1/4))^8*((7/27)-x)^10+2^19*3^27*5*9318645512257787749957*(x-(1/4))^9*((7/27)-x)^9+2^20*3^24*7^2*113167*128526733*798449917*(x-(1/4))^10*((7/27)-x)^8+2^23*3^21*7*5323*4889509*7706861717813*(x-(1/4))^11*((7/27)-x)^7+72248818707212003151774612828728900714496*(x-(1/4))^12*((7/27)-x)^6+33522015611709328660476584482287862677504*(x-(1/4))^13*((7/27)-x)^5+2^28*3^12*229*823*447655910970781801669*(x-(1/4))^14*((7/27)-x)^4+3226686092262686483862823742943396888576*(x-(1/4))^15*((7/27)-x)^3+2^32*3^8*174197*123911515648530341983*(x-(1/4))^16*((7/27)-x)^2+71944619756693315888802500842635657216*(x-(1/4))^17*((7/27)-x)+4018569623405799355552096641896939520*(x-(1/4))^18 by unfold d153;ring]
 positivity
lemma e185{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(11/26:ℝ)):0 < d33 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d33]
 have hy:0<(11/26)-x:=by linarith
 rw[show d33 x=((17576:ℝ)/(1331:ℝ))*((11/26)-x)^3+((37856:ℝ)/(1331:ℝ))*(x-0)*((11/26)-x)^2+((41860:ℝ)/(1331:ℝ))*(x-0)^2*((11/26)-x)+((17587:ℝ)/(1331:ℝ))*(x-0)^3 by unfold d33;ring]
 positivity
lemma e186{x:ℝ}(h0:(5/19:ℝ)≤x)(h1:x≤(10/21:ℝ)):0 < d58 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d58]
 have hx:0<x-(5/19):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d58]
 have hy:0<(10/21)-x:=by linarith
 rw[show d58 x=((833597686908:ℝ)/(5^4*17^5:ℝ))*((10/21)-x)^5+((4363641377046:ℝ)/(5^4*17^5:ℝ))*(x-(5/19))*((10/21)-x)^4+((8620759462959:ℝ)/(5^4*17^5:ℝ))*(x-(5/19))^2*((10/21)-x)^3+((7740811278081:ℝ)/(5^4*17^5:ℝ))*(x-(5/19))^3*((10/21)-x)^2+((2749382006679:ℝ)/(5^4*17^5:ℝ))*(x-(5/19))^4*((10/21)-x)+((94849448294:ℝ)/(5^4*17^5:ℝ))*(x-(5/19))^5 by unfold d58;ring]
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
lemma e189{x:ℝ}(h0:(29/62:ℝ)≤x)(h1:x≤(10/21:ℝ)):1 < d192 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d192]
 have hx:0<x-(29/62):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d192]
 have hy:0<(10/21)-x:=by linarith
 have hP:0<d192 x - 1:=by
  rw[show d192 x - 1=((8803334154734532:ℝ)/(11^6:ℝ))*((10/21)-x)^6+((322534936991122254:ℝ)/(11^6:ℝ))*(x-(29/62))*((10/21)-x)^5+((1491860142098542944:ℝ)/(11^6:ℝ))*(x-(29/62))^2*((10/21)-x)^4+((2918423522847441168:ℝ)/(11^6:ℝ))*(x-(29/62))^3*((10/21)-x)^3+((2897412193512836496:ℝ)/(11^6:ℝ))*(x-(29/62))^4*((10/21)-x)^2+((1447139724010945440:ℝ)/(11^6:ℝ))*(x-(29/62))^5*((10/21)-x)+((290022514094024256:ℝ)/(11^6:ℝ))*(x-(29/62))^6 by unfold d192;ring]
  positivity
 linarith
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
lemma e193{x:ℝ}(h0:(4/15:ℝ)≤x)(h1:x≤(7/26:ℝ)):1 < d224 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d224]
 have hx:0<x-(4/15):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d224]
 have hy:0<(7/26)-x:=by linarith
 have hP:0<d224 x - 1:=by
  rw[show d224 x - 1=2^19*7*13^19*79281805914020664847*((7/26)-x)^19+2^20*3*5*13^18*2772316699*1757784009497*(x-(4/15))*((7/26)-x)^18+2^19*3^2*5^2*13^17*43*1721*6509681*167671298623*(x-(4/15))^2*((7/26)-x)^17+2^16*3^5*5^3*13^16*23*10139*1601263852559799811*(x-(4/15))^3*((7/26)-x)^16+2^15*3^5*5^4*13^15*47*58417*33457933*89271568709*(x-(4/15))^4*((7/26)-x)^15+2^20*3^6*5^7*13^14*17^2*83*1170028447761141373*(x-(4/15))^5*((7/26)-x)^14+2^14*3^7*5^7*13^13*19078385641474190331994069*(x-(4/15))^6*((7/26)-x)^13+31488106533997028574888077503126010292635993280000000*(x-(4/15))^7*((7/26)-x)^12+2^13*3^8*5^8*13^11*43*5464613934289*5588311061741*(x-(4/15))^8*((7/26)-x)^11+2^10*3^9*5^9*13^10*77557*149813392992862473467777*(x-(4/15))^9*((7/26)-x)^10+2^11*3^11*5^10*13^9*257*122540055619*55551984347053*(x-(4/15))^10*((7/26)-x)^9+2^11*3^11*5^11*13^8*3873435655580857681728624571*(x-(4/15))^11*((7/26)-x)^8+2^7*3^12*5^12*13^7*97*378269*1014241903150503819629*(x-(4/15))^12*((7/26)-x)^7+2^6*3^13*5^13*11*13^6*666448576217*4917538393838491*(x-(4/15))^13*((7/26)-x)^6+9628811888307656139930571258722045473237695312500000*(x-(4/15))^14*((7/26)-x)^5+3323251958144178719662794521888820871653808593750000*(x-(4/15))^15*((7/26)-x)^4+2^3*3^20*5^17*13^3*413233*44474744460195657697*(x-(4/15))^16*((7/26)-x)^3+156680365416897412151585969891337286825561523437500*(x-(4/15))^17*((7/26)-x)^2+2*3^19*5^18*13*269*571*1014915939189137493569*(x-(4/15))^18*((7/26)-x)+3^19*5^19*44000891372069332617915329*(x-(4/15))^19 by unfold d224;ring]
  positivity
 linarith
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
lemma e198{x:ℝ}(h0:(1/4:ℝ)≤x)(h1:x≤(14/37:ℝ)):0 < d149 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d149]
 have hx:0<x-(1/4):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d149]
 have hy:0<(14/37)-x:=by linarith
 rw[show d149 x=((41259654415:ℝ)/(19^5:ℝ))*((14/37)-x)^5+((223782320044:ℝ)/(19^5:ℝ))*(x-(1/4))*((14/37)-x)^4+((481911021104:ℝ)/(19^5:ℝ))*(x-(1/4))^2*((14/37)-x)^3+((516443224704:ℝ)/(19^5:ℝ))*(x-(1/4))^3*((14/37)-x)^2+((276133872384:ℝ)/(19^5:ℝ))*(x-(1/4))^4*((14/37)-x)+((59116144640:ℝ)/(19^5:ℝ))*(x-(1/4))^5 by unfold d149;ring]
 positivity
lemma e199{x:ℝ}(h0:(5/19:ℝ)≤x)(h1:x≤(9/19:ℝ)):0 < d80 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d80]
 have hx:0<x-(5/19):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d80]
 have hy:0<(9/19)-x:=by linarith
 rw[show d80 x=((4504227459541:ℝ)/(2^20:ℝ))*((9/19)-x)^10+((22278163166721:ℝ)/(2^19:ℝ))*(x-(5/19))*((9/19)-x)^9+((197367347654065:ℝ)/(2^20:ℝ))*(x-(5/19))^2*((9/19)-x)^8+((64247541864363:ℝ)/(2^17:ℝ))*(x-(5/19))^3*((9/19)-x)^7+((434147912346365:ℝ)/(2^19:ℝ))*(x-(5/19))^4*((9/19)-x)^6+((247431985734083:ℝ)/(2^18:ℝ))*(x-(5/19))^5*((9/19)-x)^5+((383004388021053:ℝ)/(2^19:ℝ))*(x-(5/19))^6*((9/19)-x)^4+((49213463575099:ℝ)/(2^17:ℝ))*(x-(5/19))^7*((9/19)-x)^3+((126551298392625:ℝ)/(2^20:ℝ))*(x-(5/19))^8*((9/19)-x)^2+((11130787461089:ℝ)/(2^19:ℝ))*(x-(5/19))^9*((9/19)-x)+((1506412418005:ℝ)/(2^20:ℝ))*(x-(5/19))^10 by unfold d80;ring]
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
lemma e204{x:ℝ}(h0:(5/19:ℝ)≤x)(h1:x≤(9/19:ℝ)):0 < d240 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d240]
 have hx:0<x-(5/19):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d240]
 have hy:0<(9/19)-x:=by linarith
 rw[show d240 x=((164305601:ℝ)/(4096:ℝ))*((9/19)-x)^7+((1134436535:ℝ)/(4096:ℝ))*(x-(5/19))*((9/19)-x)^6+((3379997185:ℝ)/(4096:ℝ))*(x-(5/19))^2*((9/19)-x)^5+((5644094287:ℝ)/(4096:ℝ))*(x-(5/19))^3*((9/19)-x)^4+((5727231387:ℝ)/(4096:ℝ))*(x-(5/19))^4*((9/19)-x)^3+((3555433245:ℝ)/(4096:ℝ))*(x-(5/19))^5*((9/19)-x)^2+((1263149475:ℝ)/(4096:ℝ))*(x-(5/19))^6*((9/19)-x)+((200723677:ℝ)/(4096:ℝ))*(x-(5/19))^7 by unfold d240;ring]
 positivity
lemma e205{x:ℝ}(h0:(2/5:ℝ)≤x)(h1:x≤(22/51:ℝ)):1 < d203 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d203]
 have hx:0<x-(2/5):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d203]
 have hy:0<(22/51)-x:=by linarith
 have hP:0<d203 x - 1:=by
  rw[show d203 x - 1=((3^8*7*17^8*149:ℝ)/(2^24:ℝ))*((22/51)-x)^8+((3^7*5*7^3*11*17^8:ℝ)/(2^21:ℝ))*(x-(2/5))*((22/51)-x)^7+((3765572596374373125:ℝ)/(2^22:ℝ))*(x-(2/5))^2*((22/51)-x)^6+((5592713502413296125:ℝ)/(2^21:ℝ))*(x-(2/5))^3*((22/51)-x)^5+((37510983164906285625:ℝ)/(2^23:ℝ))*(x-(2/5))^4*((22/51)-x)^4+((9500612656443328125:ℝ)/(2^21:ℝ))*(x-(2/5))^5*((22/51)-x)^3+((11595029568028453125:ℝ)/(2^22:ℝ))*(x-(2/5))^6*((22/51)-x)^2+((1970432382048046875:ℝ)/(2^21:ℝ))*(x-(2/5))^7*((22/51)-x)+((2300390105282421875:ℝ)/(2^24:ℝ))*(x-(2/5))^8 by unfold d203;ring]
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
lemma e208{x:ℝ}(h0:(5/19:ℝ)≤x)(h1:x≤(7/15:ℝ)):0 < d42 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d42]
 have hx:0<x-(5/19):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d42]
 have hy:0<(7/15)-x:=by linarith
 rw[show d42 x=((3^8*5^8*16855427581:ℝ)/(2^8*29^8:ℝ))*((7/15)-x)^8+((20588878566651796875:ℝ)/(2^4*29^8:ℝ))*(x-(5/19))*((7/15)-x)^7+((135634632516110109375:ℝ)/(2^5*29^8:ℝ))*(x-(5/19))^2*((7/15)-x)^6+((251502186970465565625:ℝ)/(2^5*29^8:ℝ))*(x-(5/19))^3*((7/15)-x)^5+((1144661695964015810625:ℝ)/(2^7*29^8:ℝ))*(x-(5/19))^4*((7/15)-x)^4+((12717252095646630375:ℝ)/(2*29^8:ℝ))*(x-(5/19))^5*((7/15)-x)^3+((10932605165029750425:ℝ)/(2^2*29^8:ℝ))*(x-(5/19))^6*((7/15)-x)^2+((3*5*19^8*3457*23167:ℝ)/(2^5*29^8:ℝ))*(x-(5/19))^7*((7/15)-x)+((3*19^8*8669*34367:ℝ)/(2^8*29^8:ℝ))*(x-(5/19))^8 by unfold d42;ring]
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
lemma e211{x:ℝ}(h0:(5/19:ℝ)≤x)(h1:x≤(22/51:ℝ)):0 < d128 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d128]
 have hx:0<x-(5/19):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d128]
 have hy:0<(22/51)-x:=by linarith
 rw[show d128 x=((3^9*17^8*37*59*83*14593:ℝ)/(163^8:ℝ))*((22/51)-x)^8+((2711259644468313355208307:ℝ)/(163^8:ℝ))*(x-(5/19))*((22/51)-x)^7+((8828337595308511350043395:ℝ)/(163^8:ℝ))*(x-(5/19))^2*((22/51)-x)^6+((16338713016885299805122505:ℝ)/(163^8:ℝ))*(x-(5/19))^3*((22/51)-x)^5+((18738625762474154746364844:ℝ)/(163^8:ℝ))*(x-(5/19))^4*((22/51)-x)^4+((13563809701814746517996592:ℝ)/(163^8:ℝ))*(x-(5/19))^5*((22/51)-x)^3+((5991330884985640224731799:ℝ)/(163^8:ℝ))*(x-(5/19))^6*((22/51)-x)^2+((1447477311052237331090853:ℝ)/(163^8:ℝ))*(x-(5/19))^7*((22/51)-x)+((19^8*67*151*814334111:ℝ)/(163^8:ℝ))*(x-(5/19))^8 by unfold d128;ring]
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
lemma e220{x:ℝ}(h0:(1/4:ℝ)≤x)(h1:x≤(7/27:ℝ)):0 < d96 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d96]
 have hx:0<x-(1/4):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d96]
 have hy:0<(7/27)-x:=by linarith
 rw[show d96 x=3^60*1753*157825771*((7/27)-x)^20+2^2*3^57*4454887*8275213*(x-(1/4))*((7/27)-x)^19+2^7*3^54*5^2*107*108993825953*(x-(1/4))^2*((7/27)-x)^18+2^7*3^52*4423*3510906413633*(x-(1/4))^3*((7/27)-x)^17+2^8*3^49*5*23*1123*427369*15915973*(x-(1/4))^4*((7/27)-x)^16+2^10*3^46*95393*196036799481737*(x-(1/4))^5*((7/27)-x)^15+2^13*3^42*127*396549653*9259746889*(x-(1/4))^6*((7/27)-x)^14+2^14*3^39*17*23*109*29683*195427*50153029*(x-(1/4))^7*((7/27)-x)^13+2^19*3^38*1859326000633655577967*(x-(1/4))^8*((7/27)-x)^12+2^18*3^33*11*137683789*782698228526623*(x-(1/4))^9*((7/27)-x)^11+2^21*3^31*1442602337966909069721373*(x-(1/4))^10*((7/27)-x)^10+2^28*3^27*815724221525399657674519*(x-(1/4))^11*((7/27)-x)^9+2^24*3^24*5*17*130267*23448875292750667841*(x-(1/4))^12*((7/27)-x)^8+2^27*3^23*7^2*1200620909508691172475047*(x-(1/4))^13*((7/27)-x)^7+2^28*3^18*13110850871*267495312002026793*(x-(1/4))^14*((7/27)-x)^6+2^33*3^15*211*842106547049*6532924346167*(x-(1/4))^15*((7/27)-x)^5+2^32*3^12*7113437*2698868433400193515919*(x-(1/4))^16*((7/27)-x)^4+10098500734479293685641866195251009580695552*(x-(1/4))^17*((7/27)-x)^3+1647286046585445514762655704867807319556096*(x-(1/4))^18*((7/27)-x)^2+169584194764006214173442772679445012545536*(x-(1/4))^19*((7/27)-x)+8286161626356957256624175882524436725760*(x-(1/4))^20 by unfold d96;ring]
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
lemma e223{x:ℝ}(h0:(11/38:ℝ)≤x)(h1:x≤(11/34:ℝ)):1 < d200 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d200]
 have hx:0<x-(11/38):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d200]
 have hy:0<(11/34)-x:=by linarith
 have hP:0<d200 x - 1:=by
  rw[show d200 x - 1=((5*7*17^11*280963*4004867:ℝ)/(2^11*11^10:ℝ))*((11/34)-x)^11+((17^10*19*97*23813*1990062181:ℝ)/(2^11*11^10:ℝ))*(x-(11/38))*((11/34)-x)^10+((1724928611779215493382192405733:ℝ)/(2^11*11^10:ℝ))*(x-(11/38))^2*((11/34)-x)^9+((7827498715242715307859112713213:ℝ)/(2^11*11^10:ℝ))*(x-(11/38))^3*((11/34)-x)^8+((17^7*19^4*5340239*37129196297:ℝ)/(2^10*11^10:ℝ))*(x-(11/38))^4*((11/34)-x)^7+((17^6*19^5*28571*11072696435447:ℝ)/(2^10*11^10:ℝ))*(x-(11/38))^5*((11/34)-x)^6+((3*13*17^5*19^6*8887979148310043:ℝ)/(2^10*11^10:ℝ))*(x-(11/38))^6*((11/34)-x)^5+((17^4*19^7*107*5261*468922942681:ℝ)/(2^10*11^10:ℝ))*(x-(11/38))^7*((11/34)-x)^4+((17^3*19^8*3289123*83858951629:ℝ)/(2^11*11^10:ℝ))*(x-(11/38))^8*((11/34)-x)^3+((8821899444487999400944394142791:ℝ)/(2^11*11^10:ℝ))*(x-(11/38))^9*((11/34)-x)^2+((2004306126637901821554465482625:ℝ)/(2^11*11^10:ℝ))*(x-(11/38))^10*((11/34)-x)+((19^11*4447*5101*77557577:ℝ)/(2^11*11^10:ℝ))*(x-(11/38))^11 by unfold d200;ring]
  positivity
 linarith
lemma e224{x:ℝ}(h0:(1/4:ℝ)≤x)(h1:x≤(2/7:ℝ)):0 < d210 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d210]
 have hx:0<x-(1/4):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d210]
 have hy:0<(2/7)-x:=by linarith
 rw[show d210 x=4577336044890816816*((2/7)-x)^13+59902927280547590876*(x-(1/4))*((2/7)-x)^12+362012725291840153552*(x-(1/4))^2*((2/7)-x)^11+1337706939687559668864*(x-(1/4))^3*((2/7)-x)^10+3372224028844827566592*(x-(1/4))^4*((2/7)-x)^9+6124386532091728438272*(x-(1/4))^5*((2/7)-x)^8+8244070401774095314944*(x-(1/4))^6*((2/7)-x)^7+8328313933073415536640*(x-(1/4))^7*((2/7)-x)^6+6314179956727874846720*(x-(1/4))^8*((2/7)-x)^5+3548413517804431474688*(x-(1/4))^9*((2/7)-x)^4+1436755459720465088512*(x-(1/4))^10*((2/7)-x)^3+396923036710085853184*(x-(1/4))^11*((2/7)-x)^2+2^27*7*71376500851*(x-(1/4))^12*((2/7)-x)+5232964193904230400*(x-(1/4))^13 by unfold d210;ring]
 positivity
lemma e225{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(13/40:ℝ)):0 < d169 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d169]
 have hy:0<(13/40)-x:=by linarith
 rw[show d169 x=((2^19*5^6:ℝ)/(13^6:ℝ))*(x-0)*((13/40)-x)^6+((43827200000:ℝ)/(13^6:ℝ))*(x-0)^2*((13/40)-x)^5+((99284480000:ℝ)/(13^6:ℝ))*(x-0)^3*((13/40)-x)^4+((121159232000:ℝ)/(13^6:ℝ))*(x-0)^4*((13/40)-x)^3+((83893977600:ℝ)/(13^6:ℝ))*(x-0)^5*((13/40)-x)^2+((31137441360:ℝ)/(13^6:ℝ))*(x-0)^6*((13/40)-x)+((4893393221:ℝ)/(13^6:ℝ))*(x-0)^7 by unfold d169;ring]
 positivity
lemma e226{x:ℝ}(h0:(5/19:ℝ)≤x)(h1:x≤(3/7:ℝ)):0 < d6 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d6]
 have hx:0<x-(5/19):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d6]
 have hy:0<(3/7)-x:=by linarith
 rw[show d6 x=((119568674741858566664685:ℝ)/(2^11*11^11:ℝ))*((3/7)-x)^11+((121879262195311216637307:ℝ)/(2^11*11^10:ℝ))*(x-(5/19))*((3/7)-x)^10+((616109023120304443660133:ℝ)/(2^11*11^10:ℝ))*(x-(5/19))^2*((3/7)-x)^9+((7^9*19^3*997*609520867:ℝ)/(2^11*11^9:ℝ))*(x-(5/19))^3*((3/7)-x)^8+((7^7*19^4*17043777149573:ℝ)/(2^10*11^10:ℝ))*(x-(5/19))^4*((3/7)-x)^7+((2491854526019904204777191:ℝ)/(2^10*11^10:ℝ))*(x-(5/19))^5*((3/7)-x)^6+((7^5*19^7*2659*59432291:ℝ)/(2^10*11^10:ℝ))*(x-(5/19))^6*((3/7)-x)^5+((7^4*19^7*3671*5849*34061:ℝ)/(2^10*11^10:ℝ))*(x-(5/19))^7*((3/7)-x)^4+((7^3*19^8*181*733*1802261:ℝ)/(2^11*11^10:ℝ))*(x-(5/19))^8*((3/7)-x)^3+((385443599560445661607463:ℝ)/(2^11*11^10:ℝ))*(x-(5/19))^9*((3/7)-x)^2+((7*17*19^10*257*301999:ℝ)/(2^11*11^10:ℝ))*(x-(5/19))^10*((3/7)-x)+((3*19^11*167*526073:ℝ)/(2^11*11^11:ℝ))*(x-(5/19))^11 by unfold d6;ring]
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
lemma e232{x:ℝ}(h0:(8/19:ℝ)≤x)(h1:x≤(11/26:ℝ)):1 < d259 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d259]
 have hx:0<x-(8/19):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d259]
 have hy:0<(11/26)-x:=by linarith
 have hP:0<d259 x - 1:=by
  rw[show d259 x - 1=298640602027356642054144*((11/26)-x)^9+2695308556117525684407552*(x-(8/19))*((11/26)-x)^8+10811407129404714946680320*(x-(8/19))^2*((11/26)-x)^7+25297020765651780163475392*(x-(8/19))^3*((11/26)-x)^6+38051138163561641751463584*(x-(8/19))^4*((11/26)-x)^5+38156745789416786146766320*(x-(8/19))^5*((11/26)-x)^4+25508235878204787994644488*(x-(8/19))^6*((11/26)-x)^3+10962274868146495997644476*(x-(8/19))^7*((11/26)-x)^2+2748112160309235891967458*(x-(8/19))^8*((11/26)-x)+306183954175149234516255*(x-(8/19))^9 by unfold d259;ring]
  positivity
 linarith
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
lemma e239{x:ℝ}(h0:(13/30:ℝ)≤x)(h1:x≤(10/23:ℝ)):1 < d215 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d215]
 have hx:0<x-(13/30):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d215]
 have hy:0<(10/23)-x:=by linarith
 have hP:0<d215 x - 1:=by
  rw[show d215 x - 1=13*23^11*101*211*50221*139589*((10/23)-x)^11+20484283966438356933209505733410*(x-(13/30))*((10/23)-x)^10+103066000580205957257490963366900*(x-(13/30))^2*((10/23)-x)^9+311134320033525723130746054021000*(x-(13/30))^3*((10/23)-x)^8+626146433793974917129349251890000*(x-(13/30))^4*((10/23)-x)^7+882041145592354198126962110100000*(x-(13/30))^5*((10/23)-x)^6+887484518006603340554887689000000*(x-(13/30))^6*((10/23)-x)^5+2^7*3^7*5^8*23^5*906220551588731*(x-(13/30))^7*((10/23)-x)^4+320854640550365896625745000000000*(x-(13/30))^8*((10/23)-x)^3+107602156050715912188348000000000*(x-(13/30))^9*((10/23)-x)^2+21650725966049933476230000000000*(x-(13/30))^10*((10/23)-x)+2^12*3^11*5^12*99017*112887389*(x-(13/30))^11 by unfold d215;ring]
  positivity
 linarith
lemma e240{x:ℝ}(h0:(1/4:ℝ)≤x)(h1:x≤(7/27:ℝ)):0 < d150 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d150]
 have hx:0<x-(1/4):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d150]
 have hy:0<(7/27)-x:=by linarith
 rw[show d150 x=2*3^51*2459*1831673*((7/27)-x)^17+2^2*3^48*13*1801*44415199*(x-(1/4))*((7/27)-x)^16+2^4*3^45*56492936682529*(x-(1/4))^2*((7/27)-x)^15+2^6*3^42*2731*3833*183244601*(x-(1/4))^3*((7/27)-x)^14+2^8*3^43*562877921204341*(x-(1/4))^4*((7/27)-x)^13+2^11*3^36*5^2*821*33863*579142271*(x-(1/4))^5*((7/27)-x)^12+2^14*3^35*5*23*3215081*821532083*(x-(1/4))^6*((7/27)-x)^11+2^15*3^31*67*751*386562662694991*(x-(1/4))^7*((7/27)-x)^10+2^17*3^28*23*120027241*59816754733*(x-(1/4))^8*((7/27)-x)^9+2^18*3^24*137*374440799*131182266619*(x-(1/4))^9*((7/27)-x)^8+2^22*3^21*17*109*1163*4241914838249591*(x-(1/4))^10*((7/27)-x)^7+256829035740996976436281155280076537856*(x-(1/4))^11*((7/27)-x)^6+2^26*3^16*44732219210816670465461*(x-(1/4))^12*((7/27)-x)^5+2^26*3^13*307*1892842591*804442451479*(x-(1/4))^13*((7/27)-x)^4+2^29*3^9*41*33192392719568536702243*(x-(1/4))^14*((7/27)-x)^3+2^30*3^8*7*983*8597*6945495027503843*(x-(1/4))^15*((7/27)-x)^2+364124530127123528325312632479285248*(x-(1/4))^16*((7/27)-x)+21556563045517228477215636465909760*(x-(1/4))^17 by unfold d150;ring]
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
lemma e243{x:ℝ}(h0:(1/4:ℝ)≤x)(h1:x≤(13/28:ℝ)):0 < d76 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d76]
 have hx:0<x-(1/4):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d76]
 have hy:0<(13/28)-x:=by linarith
 rw[show d76 x=((7^9*171047:ℝ)/(2^9*3^9:ℝ))*((13/28)-x)^9+((7183374406075:ℝ)/(1119744:ℝ))*(x-(1/4))*((13/28)-x)^8+((7379537407417:ℝ)/(279936:ℝ))*(x-(1/4))^2*((13/28)-x)^7+((52427691042629:ℝ)/(839808:ℝ))*(x-(1/4))^3*((13/28)-x)^6+((52588909400167:ℝ)/(559872:ℝ))*(x-(1/4))^4*((13/28)-x)^5+((52132999851373:ℝ)/(559872:ℝ))*(x-(1/4))^5*((13/28)-x)^4+((51051585587135:ℝ)/(839808:ℝ))*(x-(1/4))^6*((13/28)-x)^3+((7047637366147:ℝ)/(279936:ℝ))*(x-(1/4))^7*((13/28)-x)^2+((6708710143345:ℝ)/(1119744:ℝ))*(x-(1/4))^8*((13/28)-x)+((6271802250779:ℝ)/(2^9*3^9:ℝ))*(x-(1/4))^9 by unfold d76;ring]
 positivity
lemma e244{x:ℝ}(h0:(6/13:ℝ)≤x)(h1:x≤(7/15:ℝ)):1 < d202 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d202]
 have hx:0<x-(6/13):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d202]
 have hy:0<(7/15)-x:=by linarith
 have hP:0<d202 x - 1:=by
  rw[show d202 x - 1=2564409375*((7/15)-x)^5+22282796250*(x-(6/13))*((7/15)-x)^4+63720583875*(x-(6/13))^2*((7/15)-x)^3+83112345225*(x-(6/13))^3*((7/15)-x)^2+51372099480*(x-(6/13))^4*((7/15)-x)+12261951325*(x-(6/13))^5 by unfold d202;ring]
  positivity
 linarith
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
lemma e253{x:ℝ}(h0:(1/4:ℝ)≤x)(h1:x≤(2/7:ℝ)):0 < d91 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d91]
 have hx:0<x-(1/4):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d91]
 have hy:0<(2/7)-x:=by linarith
 rw[show d91 x=7^16*17*751*225581*((2/7)-x)^16+2^2*7^15*80244525623*(x-(1/4))*((2/7)-x)^15+2^4*7^14*19*79*89*7842697*(x-(1/4))^2*((2/7)-x)^14+52760542726260457594662464*(x-(1/4))^3*((2/7)-x)^13+170457278355792181704930560*(x-(1/4))^4*((2/7)-x)^12+2^10*7^11*200778394736743*(x-(1/4))^5*((2/7)-x)^11+740367398510458371646214144*(x-(1/4))^6*((2/7)-x)^10+2^14*7^9*479*62303*53229307*(x-(1/4))^7*((2/7)-x)^9+2^17*7^8*17599*88196170753*(x-(1/4))^8*((2/7)-x)^8+2^18*7^7*127*37727692548023*(x-(1/4))^9*((2/7)-x)^7+718162591652240353489059840*(x-(1/4))^10*((2/7)-x)^6+388359896095107332129685504*(x-(1/4))^11*((2/7)-x)^5+160357333414178296587878400*(x-(1/4))^12*((2/7)-x)^4+48873964836391500958924800*(x-(1/4))^13*((2/7)-x)^3+2^30*7^2*197081853753443*(x-(1/4))^14*((2/7)-x)^2+2^31*3*7*30338660491123*(x-(1/4))^15*((2/7)-x)+2^34*137*35936354089*(x-(1/4))^16 by unfold d91;ring]
 positivity
lemma e254{x:ℝ}(h0:(0:ℝ)<x)(h1:x≤(13/40:ℝ)):0 < d83 x:=by
 have hx:0<x-0:=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d83]
 have hy:0<(13/40)-x:=by linarith
 rw[show d83 x=((2^30*5^10:ℝ)/(13^10:ℝ))*((13/40)-x)^10+((2^27*5^9*19^2:ℝ)/(13^10:ℝ))*(x-0)*((13/40)-x)^9+((2^26*3*5^8*4999:ℝ)/(13^10:ℝ))*(x-0)^2*((13/40)-x)^8+((2^22*3*5^9*40111:ℝ)/(13^10:ℝ))*(x-0)^3*((13/40)-x)^7+((1639657631744000000:ℝ)/(13^10:ℝ))*(x-0)^4*((13/40)-x)^6+((1871078671667200000:ℝ)/(13^10:ℝ))*(x-0)^5*((13/40)-x)^5+((1464651693544960000:ℝ)/(13^10:ℝ))*(x-0)^6*((13/40)-x)^4+((763827473092928000:ℝ)/(13^10:ℝ))*(x-0)^7*((13/40)-x)^3+((247738082951870400:ℝ)/(13^10:ℝ))*(x-0)^8*((13/40)-x)^2+((43028423512771720:ℝ)/(13^10:ℝ))*(x-0)^9*((13/40)-x)+((2665825373577471:ℝ)/(13^10:ℝ))*(x-0)^10 by unfold d83;ring]
 positivity
lemma e255{x:ℝ}(h0:(7/15:ℝ)≤x)(h1:x<(1/2:ℝ)):1 < d161 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d161]
 have hx:0<x-(7/15):=by linarith
 have hy:0<(1/2)-x:=by linarith
 have hP:0<d161 x - 1:=by
  rw[show d161 x - 1=560*((1/2)-x)^4+89640*(x-(7/15))*((1/2)-x)^3+278100*(x-(7/15))^2*((1/2)-x)^2+290250*(x-(7/15))^3*((1/2)-x)+101250*(x-(7/15))^4 by unfold d161;ring]
  positivity
 linarith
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
lemma e260{x:ℝ}(h0:(7/18:ℝ)≤x)(h1:x<(1/2:ℝ)):1 < d56 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d56]
 have hx:0<x-(7/18):=by linarith
 have hy:0<(1/2)-x:=by linarith
 have hP:0<d56 x - 1:=by
  rw[show d56 x - 1=((385:ℝ)/(32:ℝ))*((1/2)-x)^5+((353547:ℝ)/(32:ℝ))*(x-(7/18))*((1/2)-x)^4+((742365:ℝ)/(16:ℝ))*(x-(7/18))^2*((1/2)-x)^3+((1162755:ℝ)/(16:ℝ))*(x-(7/18))^3*((1/2)-x)^2+((1607445:ℝ)/(32:ℝ))*(x-(7/18))^4*((1/2)-x)+((413343:ℝ)/(32:ℝ))*(x-(7/18))^5 by unfold d56;ring]
  positivity
 linarith
lemma e261{x:ℝ}(h0:(0:ℝ)<x)(h1:x<(1/2:ℝ)):0 < d32 x:=by
 have hx:0<x-0:=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d32 x=8*((1/2)-x)^3+20*(x-0)*((1/2)-x)^2+20*(x-0)^2*((1/2)-x)+5*(x-0)^3 by unfold d32;ring]
 positivity
lemma e262{x:ℝ}(h0:(1/4:ℝ)≤x)(h1:x≤(4/15:ℝ)):0 < d20 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d20]
 have hx:0<x-(1/4):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d20]
 have hy:0<(4/15)-x:=by linarith
 rw[show d20 x=3^17*5^17*8722576831*((4/15)-x)^17+2^4*3^16*5^16*13*79*6871*19501*(x-(1/4))*((4/15)-x)^16+2^4*3^15*5^15*167*467*209532677*(x-(1/4))^2*((4/15)-x)^15+2^7*3^14*5^14*647*85999*2723863*(x-(1/4))^3*((4/15)-x)^14+1960335966150817716332812500000000*(x-(1/4))^4*((4/15)-x)^13+2^13*3^12*5^12*215063*22044769837*(x-(1/4))^5*((4/15)-x)^12+9960800153838035810585400000000000*(x-(1/4))^6*((4/15)-x)^11+2^15*3^11*5^11*223*244674214855957*(x-(1/4))^7*((4/15)-x)^10+2^18*3^10*5^9*207679*3040773969787*(x-(1/4))^8*((4/15)-x)^9+18849506207134984784779161600000000*(x-(1/4))^9*((4/15)-x)^8+14882048958890456654467645440000000*(x-(1/4))^10*((4/15)-x)^7+9342564853741796643028992000000000*(x-(1/4))^11*((4/15)-x)^6+2^28*3^5*5^5*22597276721363655749*(x-(1/4))^12*((4/15)-x)^5+1746246662188081238844490383360000*(x-(1/4))^13*((4/15)-x)^4+491548771879951408308991033344000*(x-(1/4))^14*((4/15)-x)^3+96809832095950684034132292403200*(x-(1/4))^15*((4/15)-x)^2+11910689847123916989284116070400*(x-(1/4))^16*((4/15)-x)+2^34*42179*8235209*115499317*(x-(1/4))^17 by unfold d20;ring]
 positivity
lemma e263{x:ℝ}(h0:(1/4:ℝ)≤x)(h1:x<(1/2:ℝ)):0 < d34 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d34]
 have hx:0<x-(1/4):=by linarith
 have hy:0<(1/2)-x:=by linarith
 rw[show d34 x=33*((1/2)-x)^3+114*(x-(1/4))*((1/2)-x)^2+108*(x-(1/4))^2*((1/2)-x)+24*(x-(1/4))^3 by unfold d34;ring]
 positivity
lemma e264{x:ℝ}(h0:(1/4:ℝ)≤x)(h1:x≤(2/7:ℝ)):0 < d18 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d18]
 have hx:0<x-(1/4):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d18]
 have hy:0<(2/7)-x:=by linarith
 rw[show d18 x=5*7^15*11*17*1094911*((2/7)-x)^15+2^5*3*7^14*223*5001701*(x-(1/4))*((2/7)-x)^14+506330177355617698897296*(x-(1/4))^2*((2/7)-x)^13+2185135246859431428458624*(x-(1/4))^3*((2/7)-x)^12+6527885847690699836461824*(x-(1/4))^4*((2/7)-x)^11+2^12*7^10*880259*14039941*(x-(1/4))^5*((2/7)-x)^10+23726339806679438412173312*(x-(1/4))^6*((2/7)-x)^9+30365680113035467936038912*(x-(1/4))^7*((2/7)-x)^8+30222428028781372068134912*(x-(1/4))^8*((2/7)-x)^7+23391934054711986419138560*(x-(1/4))^9*((2/7)-x)^6+13964635835693362034245632*(x-(1/4))^10*((2/7)-x)^5+6314601024874127546122240*(x-(1/4))^11*((2/7)-x)^4+2^25*7^3*181903813829561*(x-(1/4))^12*((2/7)-x)^3+480443263138947863150592*(x-(1/4))^13*((2/7)-x)^2+68239267692449057734656*(x-(1/4))^14*((2/7)-x)+2^30*4211527667563*(x-(1/4))^15 by unfold d18;ring]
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
lemma e270{x:ℝ}(h0:(1/4:ℝ)≤x)(h1:x≤(2/7:ℝ)):0 < d172 x:=by
 rcases eq_or_lt_of_le h0 with h|h
 · subst x;norm_num[d172]
 have hx:0<x-(1/4):=by linarith
 rcases eq_or_lt_of_le h1 with h|h
 · subst x;norm_num[d172]
 have hy:0<(2/7)-x:=by linarith
 rw[show d172 x=2^2*7^12*2852077*((2/7)-x)^12+1937300785497892220*(x-(1/4))*((2/7)-x)^11+10900948135068023872*(x-(1/4))^2*((2/7)-x)^10+37199588875328080768*(x-(1/4))^3*((2/7)-x)^9+85745172148568948736*(x-(1/4))^4*((2/7)-x)^8+140641992863630275584*(x-(1/4))^5*((2/7)-x)^7+168323613191979614208*(x-(1/4))^6*((2/7)-x)^6+148108526847549456384*(x-(1/4))^7*((2/7)-x)^5+95091179911650148352*(x-(1/4))^8*((2/7)-x)^4+43444533028168925184*(x-(1/4))^9*((2/7)-x)^3+13406922767485370368*(x-(1/4))^10*((2/7)-x)^2+2509178996650934272*(x-(1/4))^11*((2/7)-x)+215379574567993344*(x-(1/4))^12 by unfold d172;ring]
 positivity
theorem no_k5_upper (Q : Polynomial ℝ) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hQ0 : Q.coeff 0 = 1) (t : ℝ) (hth0 : (1 / 4 : ℝ) ≤ t) (hth1 : t < (1 / 2 : ℝ))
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
  have ha : (1 / 4 : ℝ) ≤ t := hth0
  have hb : t < (1 / 2 : ℝ) := hth1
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
       sp 7 d129 e218 i2 hq7p hq20 hq0
       fr 8 i0 hq30 hq10 hq80 hq81
       ·
        fr 9 i0 hq40 hq20 hq90 hq91
        ·
         sp 10 d94 e228 i3 hq10p hq5p hq30
         fr 11 i0 hq60 hq40 hq110 hq111
         ·
          sp 12 d131 e147 i4 hq12p hq7p hq5p
          fr 13 i0 hq80 hq60 hq130 hq131
          ·
           fr 14 i5 hq90 hq7p hq140 hq141
           ·
            sp 15 d229 e61 i6 hq15p hq10p hq80
            fr 16 i0 hq110 hq90 hq160 hq161
            ·
             sp 17 d159 e17 i7 hq17p hq12p hq10p
             fr 18 i0 hq130 hq110 hq180 hq181
             ·
              sp 19 d211 e217 i8 hq19p hq140 hq12p
              sp 20 d102 e249 i9 hq20p hq15p hq130
              fr 21 i0 hq160 hq140 hq210 hq211
              ·
               sp 22 d32 e261 i10 hq22p hq17p hq15p
               fr 23 i0 hq180 hq160 hq230 hq231
               ·
                sp 24 d28 e252 i11 hq24p hq19p hq17p
                sp 25 d238 e248 i12 hq25p hq20p hq180
                sp 26 d131 e147 i13 hq26p hq210 hq19p
                sp 27 d178 e59 i14 hq27p hq22p hq20p
                fr 28 i0 hq230 hq210 hq280 hq281
                ·
                 sp 29 d189 e162 i15 hq29p hq24p hq22p
                 sp 30 d112 e180 i16 hq30p hq25p hq230
                 sp 31 d173 e85 i17 hq31p hq26p hq24p
                 sp 32 d55 e149 i18 hq32p hq27p hq25p
                 sp 33 d211 e217 i8 hq33p hq280 hq26p
                 sp 34 d2 e174 i19 hq34p hq29p hq27p
                 sp 35 d250 e136 i20 hq35p hq30p hq280
                 sp 36 d0 e209 i21 hq36p hq31p hq29p
                 sp 37 d195 e107 i22 hq37p hq32p hq30p
                 sp 38 d50 e124 i23 hq38p hq33p hq31p
                 sp 39 d148 e195 i24 hq39p hq34p hq32p
                 sp 40 d123 e43 i25 hq40p hq35p hq33p
                 rcases le_total t (13/28) with a1|b2
                 ·
                   have hb : t ≤ (13/28) := a1
                   sp 41 d161 e21 i26 hq41p hq36p hq34p
                   sp 42 d66 e93 i27 hq42p hq37p hq35p
                   sp 43 d147 e79 i28 hq43p hq38p hq36p
                   sp 44 d23 e36 i29 hq44p hq39p hq37p
                   sp 45 d257 e1 i30 hq45p hq40p hq38p
                   sp 46 d39 e192 i31 hq46p hq41p hq39p
                   sp 47 d204 e216 i32 hq47p hq42p hq40p
                   sp 48 d38 e140 i33 hq48p hq43p hq41p
                   sp 49 d167 e11 i34 hq49p hq44p hq42p
                   sp 50 d82 e169 i35 hq50p hq45p hq43p
                   sp 51 d186 e84 i36 hq51p hq46p hq44p
                   sp 52 d76 e243 i37 hq52p hq47p hq45p
                   rcases le_total t (11/24) with a3|b4
                   ·
                     have hb : t ≤ (11/24) := a3
                     sp 53 d202 e46 i38 hq53p hq48p hq46p
                     rcases le_total t (10/23) with a5|b6
                     ·
                       have hb : t ≤ (10/23) := a5
                       km 54 d41 e266 i39 hq49p hq47p
                     ·
                       have ha : (10/23) ≤ t := b6
                       rcases le_total t (7/16) with a7|b8
                       ·
                         have hb : t ≤ (7/16) := a7
                         have hS : t * prev q 5 54 + prev q 7 54 = d41 t := by rw [show prev q 5 54 = q 49 from rfl, hq49p, show prev q 7 54 = q 47 from rfl, hq47p]; exact i39 t
                         have r9 : 0 < d41 t := e50 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                         by_cases g10 : 1 < d41 t
                         · exact step_kill (hqnn 54) (hrec 54) hS g10
                         · have hq54p : q 54 = 1 - d41 t := step_pos (hqnn 54) (hrec 54) hS r9
                           km 55 d216 e51 i40 hq50p hq48p
                       ·
                         have ha : (7/16) ≤ t := b8
                         km 55 d216 e51 i40 hq50p hq48p
                   ·
                     have ha : (11/24) ≤ t := b4
                     rcases le_total t (6/13) with a11|b12
                     ·
                       have hb : t ≤ (6/13) := a11
                       have hS : t * prev q 5 53 + prev q 7 53 = d202 t := by rw [show prev q 5 53 = q 48 from rfl, hq48p, show prev q 7 53 = q 46 from rfl, hq46p]; exact i38 t
                       have r13 : 0 < d202 t := e46 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                       by_cases g14 : 1 < d202 t
                       · exact step_kill (hqnn 53) (hrec 53) hS g14
                       · have hq53p : q 53 = 1 - d202 t := step_pos (hqnn 53) (hrec 53) hS r13
                         km 55 d216 e51 i40 hq50p hq48p
                     ·
                       have ha : (6/13) ≤ t := b12
                       km 53 d202 e244 i38 hq48p hq46p
                 ·
                   have ha : (13/28) ≤ t := b2
                   rcases le_total t (7/15) with a15|b16
                   ·
                     have hb : t ≤ (7/15) := a15
                     have hS : t * prev q 5 41 + prev q 7 41 = d161 t := by rw [show prev q 5 41 = q 36 from rfl, hq36p, show prev q 7 41 = q 34 from rfl, hq34p]; exact i26 t
                     have r17 : 0 < d161 t := e21 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                     by_cases g18 : 1 < d161 t
                     · exact step_kill (hqnn 41) (hrec 41) hS g18
                     · have hq41p : q 41 = 1 - d161 t := step_pos (hqnn 41) (hrec 41) hS r17
                       sp 42 d66 e93 i27 hq42p hq37p hq35p
                       sp 43 d147 e79 i28 hq43p hq38p hq36p
                       sp 44 d23 e36 i29 hq44p hq39p hq37p
                       sp 45 d257 e1 i30 hq45p hq40p hq38p
                       sp 46 d39 e192 i31 hq46p hq41p hq39p
                       sp 47 d204 e216 i32 hq47p hq42p hq40p
                       sp 48 d38 e140 i33 hq48p hq43p hq41p
                       km 53 d202 e244 i38 hq48p hq46p
                   ·
                     have ha : (7/15) ≤ t := b16
                     km 41 d161 e255 i26 hq36p hq34p
                ·
                 sp 29 d189 e162 i15 hq29p hq24p hq22p
                 sp 30 d112 e180 i16 hq30p hq25p hq230
                 km 35 d251 e229 i41 hq30p hq281
               ·
                sp 24 d28 e252 i11 hq24p hq19p hq17p
                sp 25 d238 e248 i12 hq25p hq20p hq180
                km 30 d113 e24 i42 hq25p hq231
              ·
               sp 22 d32 e261 i10 hq22p hq17p hq15p
               fr 23 i0 hq180 hq160 hq230 hq231
               ·
                sp 24 d28 e252 i11 hq24p hq19p hq17p
                sp 25 d238 e248 i12 hq25p hq20p hq180
                sp 26 d129 e218 i43 hq26p hq211 hq19p
                sp 27 d178 e59 i14 hq27p hq22p hq20p
                sp 28 d129 e218 i2 hq28p hq230 hq211
                sp 29 d189 e162 i15 hq29p hq24p hq22p
                sp 30 d112 e180 i16 hq30p hq25p hq230
                sp 31 d170 e227 i44 hq31p hq26p hq24p
                sp 32 d55 e149 i18 hq32p hq27p hq25p
                fr 33 i45 hq28p hq26p hq330 hq331
                ·
                 sp 34 d2 e174 i19 hq34p hq29p hq27p
                 sp 35 d250 e136 i46 hq35p hq30p hq28p
                 sp 36 d73 e236 i47 hq36p hq31p hq29p
                 sp 37 d195 e107 i22 hq37p hq32p hq30p
                 sp 38 d28 e252 i48 hq38p hq330 hq31p
                 sp 39 d148 e195 i24 hq39p hq34p hq32p
                 sp 40 d124 e237 i49 hq40p hq35p hq330
                 rcases le_total t (13/27) with a19|b20
                 ·
                   have hb : t ≤ (13/27) := a19
                   sp 41 d154 e196 i50 hq41p hq36p hq34p
                   sp 42 d66 e93 i27 hq42p hq37p hq35p
                   sp 43 d142 e191 i51 hq43p hq38p hq36p
                   sp 44 d23 e36 i29 hq44p hq39p hq37p
                   rcases le_total t (13/30) with a21|b22
                   ·
                     have hb : t ≤ (13/30) := a21
                     sp 45 d256 e187 i52 hq45p hq40p hq38p
                     sp 46 d37 e64 i53 hq46p hq41p hq39p
                     sp 47 d206 e181 i54 hq47p hq42p hq40p
                     sp 48 d35 e103 i55 hq48p hq43p hq41p
                     sp 49 d167 e11 i34 hq49p hq44p hq42p
                     sp 50 d81 e47 i56 hq50p hq45p hq43p
                     sp 51 d185 e242 i57 hq51p hq46p hq44p
                     sp 52 d77 e250 i58 hq52p hq47p hq45p
                     sp 53 d198 e265 i59 hq53p hq48p hq46p
                     sp 54 d40 e202 i60 hq54p hq49p hq47p
                     km 59 d181 e88 i61 hq54p hq52p
                   ·
                     have ha : (13/30) ≤ t := b22
                     rcases le_total t (10/23) with a23|b24
                     ·
                       have hb : t ≤ (10/23) := a23
                       have hS : t * prev q 5 45 + prev q 7 45 = d256 t := by rw [show prev q 5 45 = q 40 from rfl, hq40p, show prev q 7 45 = q 38 from rfl, hq38p]; exact i52 t
                       have r25 : 0 < d256 t := e187 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                       by_cases g26 : 1 < d256 t
                       · exact step_kill (hqnn 45) (hrec 45) hS g26
                       · have hq45p : q 45 = 1 - d256 t := step_pos (hqnn 45) (hrec 45) hS r25
                         sp 46 d37 e64 i53 hq46p hq41p hq39p
                         sp 47 d206 e181 i54 hq47p hq42p hq40p
                         sp 48 d35 e103 i55 hq48p hq43p hq41p
                         sp 49 d167 e11 i34 hq49p hq44p hq42p
                         sp 50 d81 e47 i56 hq50p hq45p hq43p
                         km 55 d215 e239 i62 hq50p hq48p
                     ·
                       have ha : (10/23) ≤ t := b24
                       km 45 d256 e132 i52 hq40p hq38p
                 ·
                   have ha : (13/27) ≤ t := b20
                   rcases le_total t (14/29) with a27|b28
                   ·
                     have hb : t ≤ (14/29) := a27
                     have hS : t * prev q 5 41 + prev q 7 41 = d154 t := by rw [show prev q 5 41 = q 36 from rfl, hq36p, show prev q 7 41 = q 34 from rfl, hq34p]; exact i50 t
                     have r29 : 0 < d154 t := e196 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                     by_cases g30 : 1 < d154 t
                     · exact step_kill (hqnn 41) (hrec 41) hS g30
                     · have hq41p : q 41 = 1 - d154 t := step_pos (hqnn 41) (hrec 41) hS r29
                       km 45 d256 e132 i52 hq40p hq38p
                   ·
                     have ha : (14/29) ≤ t := b28
                     km 41 d154 e157 i50 hq36p hq34p
                ·
                 sp 34 d2 e174 i19 hq34p hq29p hq27p
                 sp 35 d250 e136 i46 hq35p hq30p hq28p
                 km 40 d125 e213 i63 hq35p hq331
               ·
                km 28 d212 e247 i64 hq231 hq211
             ·
              sp 19 d211 e217 i8 hq19p hq140 hq12p
              sp 20 d102 e249 i9 hq20p hq15p hq130
              km 25 d239 e234 i65 hq20p hq181
            ·
             sp 17 d159 e17 i7 hq17p hq12p hq10p
             fr 18 i0 hq130 hq110 hq180 hq181
             ·
              sp 19 d211 e217 i8 hq19p hq140 hq12p
              sp 20 d102 e249 i9 hq20p hq15p hq130
              sp 21 d211 e217 i1 hq21p hq161 hq140
              sp 22 d32 e261 i10 hq22p hq17p hq15p
              sp 23 d129 e218 i2 hq23p hq180 hq161
              sp 24 d28 e252 i11 hq24p hq19p hq17p
              sp 25 d238 e248 i12 hq25p hq20p hq180
              sp 26 d132 e200 i66 hq26p hq21p hq19p
              sp 27 d178 e59 i14 hq27p hq22p hq20p
              sp 28 d131 e147 i4 hq28p hq23p hq21p
              sp 29 d189 e162 i15 hq29p hq24p hq22p
              sp 30 d112 e180 i67 hq30p hq25p hq23p
              sp 31 d225 e5 i68 hq31p hq26p hq24p
              sp 32 d55 e149 i18 hq32p hq27p hq25p
              sp 33 d157 e78 i69 hq33p hq28p hq26p
              sp 34 d2 e174 i19 hq34p hq29p hq27p
              sp 35 d249 e97 i70 hq35p hq30p hq28p
              sp 36 d104 e25 i71 hq36p hq31p hq29p
              sp 37 d195 e107 i22 hq37p hq32p hq30p
              sp 38 d34 e263 i72 hq38p hq33p hq31p
              sp 39 d148 e195 i24 hq39p hq34p hq32p
              rcases le_total t (5/19) with a31|b32
              ·
                have hb : t ≤ (5/19) := a31
                km 40 d122 e256 i73 hq35p hq33p
              ·
                have ha : (5/19) ≤ t := b32
                rcases le_total t (4/15) with a33|b34
                ·
                  have hb : t ≤ (4/15) := a33
                  have hS : t * prev q 5 40 + prev q 7 40 = d122 t := by rw [show prev q 5 40 = q 35 from rfl, hq35p, show prev q 7 40 = q 33 from rfl, hq33p]; exact i73 t
                  have r35 : 0 < d122 t := e98 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                  by_cases g36 : 1 < d122 t
                  · exact step_kill (hqnn 40) (hrec 40) hS g36
                  · have hq40p : q 40 = 1 - d122 t := step_pos (hqnn 40) (hrec 40) hS r35
                    sp 41 d231 e37 i74 hq41p hq36p hq34p
                    sp 42 d65 e0 i75 hq42p hq37p hq35p
                    sp 43 d174 e81 i76 hq43p hq38p hq36p
                    sp 44 d23 e36 i29 hq44p hq39p hq37p
                    sp 45 d255 e154 i77 hq45p hq40p hq38p
                    sp 46 d115 e48 i78 hq46p hq41p hq39p
                    sp 47 d207 e53 i79 hq47p hq42p hq40p
                    sp 48 d58 e186 i80 hq48p hq43p hq41p
                    sp 49 d168 e106 i81 hq49p hq44p hq42p
                    sp 50 d80 e199 i82 hq50p hq45p hq43p
                    sp 51 d240 e204 i83 hq51p hq46p hq44p
                    sp 52 d74 e75 i84 hq52p hq47p hq45p
                    sp 53 d192 e31 i85 hq53p hq48p hq46p
                    sp 54 d42 e208 i86 hq54p hq49p hq47p
                    sp 55 d214 e111 i87 hq55p hq50p hq48p
                    sp 56 d128 e211 i88 hq56p hq51p hq49p
                    sp 57 d134 e55 i89 hq57p hq52p hq50p
                    sp 58 d67 e76 i90 hq58p hq53p hq51p
                    sp 59 d180 e148 i91 hq59p hq54p hq52p
                    sp 60 d85 e113 i92 hq60p hq55p hq53p
                    sp 61 d252 e116 i93 hq61p hq56p hq54p
                    sp 62 d6 e226 i94 hq62p hq57p hq55p
                    sp 63 d203 e101 i95 hq63p hq58p hq56p
                    sp 64 d60 e2 i96 hq64p hq59p hq57p
                    sp 65 d218 e10 i97 hq65p hq60p hq58p
                    sp 66 d84 e96 i98 hq66p hq61p hq59p
                    sp 67 d141 e153 i99 hq67p hq62p hq60p
                    sp 68 d78 e143 i100 hq68p hq63p hq61p
                    sp 69 d199 e176 i101 hq69p hq64p hq62p
                    sp 70 d89 e119 i102 hq70p hq65p hq63p
                    sp 71 d213 e123 i103 hq71p hq66p hq64p
                    sp 72 d13 e83 i104 hq72p hq67p hq65p
                    sp 73 d133 e62 i105 hq73p hq68p hq66p
                    km 78 d9 e18 i106 hq73p hq71p
                ·
                  have ha : (4/15) ≤ t := b34
                  sp 40 d122 e98 i73 hq40p hq35p hq33p
                  rcases le_total t (9/19) with a37|b38
                  ·
                    have hb : t ≤ (9/19) := a37
                    sp 41 d231 e37 i74 hq41p hq36p hq34p
                    sp 42 d65 e0 i75 hq42p hq37p hq35p
                    sp 43 d174 e81 i76 hq43p hq38p hq36p
                    sp 44 d23 e36 i29 hq44p hq39p hq37p
                    sp 45 d255 e154 i77 hq45p hq40p hq38p
                    sp 46 d115 e48 i78 hq46p hq41p hq39p
                    sp 47 d207 e53 i79 hq47p hq42p hq40p
                    sp 48 d58 e186 i80 hq48p hq43p hq41p
                    sp 49 d168 e106 i81 hq49p hq44p hq42p
                    sp 50 d80 e199 i82 hq50p hq45p hq43p
                    sp 51 d240 e204 i83 hq51p hq46p hq44p
                    sp 52 d74 e75 i84 hq52p hq47p hq45p
                    rcases le_total t (7/15) with a39|b40
                    ·
                      have hb : t ≤ (7/15) := a39
                      sp 53 d192 e31 i85 hq53p hq48p hq46p
                      sp 54 d42 e208 i86 hq54p hq49p hq47p
                      rcases le_total t (3/7) with a41|b42
                      ·
                        have hb : t ≤ (3/7) := a41
                        sp 55 d214 e111 i87 hq55p hq50p hq48p
                        sp 56 d128 e211 i88 hq56p hq51p hq49p
                        sp 57 d134 e55 i89 hq57p hq52p hq50p
                        sp 58 d67 e76 i90 hq58p hq53p hq51p
                        sp 59 d180 e148 i91 hq59p hq54p hq52p
                        sp 60 d85 e113 i92 hq60p hq55p hq53p
                        sp 61 d252 e116 i93 hq61p hq56p hq54p
                        sp 62 d6 e226 i94 hq62p hq57p hq55p
                        rcases le_total t (21/53) with a43|b44
                        ·
                          have hb : t ≤ (21/53) := a43
                          sp 63 d203 e101 i95 hq63p hq58p hq56p
                          sp 64 d60 e2 i96 hq64p hq59p hq57p
                          sp 65 d218 e10 i97 hq65p hq60p hq58p
                          sp 66 d84 e96 i98 hq66p hq61p hq59p
                          sp 67 d141 e153 i99 hq67p hq62p hq60p
                          sp 68 d78 e143 i100 hq68p hq63p hq61p
                          sp 69 d199 e176 i101 hq69p hq64p hq62p
                          sp 70 d89 e119 i102 hq70p hq65p hq63p
                          sp 71 d213 e123 i103 hq71p hq66p hq64p
                          sp 72 d13 e83 i104 hq72p hq67p hq65p
                          sp 73 d133 e62 i105 hq73p hq68p hq66p
                          sp 74 d69 e178 i107 hq74p hq69p hq67p
                          rcases le_total t (11/28) with a45|b46
                          ·
                            have hb : t ≤ (11/28) := a45
                            sp 75 d221 e134 i108 hq75p hq70p hq68p
                            sp 76 d88 e158 i109 hq76p hq71p hq69p
                            rcases le_total t (6/17) with a47|b48
                            ·
                              have hb : t ≤ (6/17) := a47
                              km 78 d9 e18 i106 hq73p hq71p
                            ·
                              have ha : (6/17) ≤ t := b48
                              rcases le_total t (11/31) with a49|b50
                              ·
                                have hb : t ≤ (11/31) := a49
                                have hS : t * prev q 5 77 + prev q 7 77 = d145 t := by rw [show prev q 5 77 = q 72 from rfl, hq72p, show prev q 7 77 = q 70 from rfl, hq70p]; exact i110 t
                                have r51 : 0 < d145 t := e127 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                                by_cases g52 : 1 < d145 t
                                · exact step_kill (hqnn 77) (hrec 77) hS g52
                                · have hq77p : q 77 = 1 - d145 t := step_pos (hqnn 77) (hrec 77) hS r51
                                  km 78 d9 e18 i106 hq73p hq71p
                              ·
                                have ha : (11/31) ≤ t := b50
                                km 77 d145 e4 i110 hq72p hq70p
                          ·
                            have ha : (11/28) ≤ t := b46
                            rcases le_total t (13/33) with a53|b54
                            ·
                              have hb : t ≤ (13/33) := a53
                              have hS : t * prev q 5 75 + prev q 7 75 = d221 t := by rw [show prev q 5 75 = q 70 from rfl, hq70p, show prev q 7 75 = q 68 from rfl, hq68p]; exact i108 t
                              have r55 : 0 < d221 t := e134 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                              by_cases g56 : 1 < d221 t
                              · exact step_kill (hqnn 75) (hrec 75) hS g56
                              · have hq75p : q 75 = 1 - d221 t := step_pos (hqnn 75) (hrec 75) hS r55
                                km 77 d145 e4 i110 hq72p hq70p
                            ·
                              have ha : (13/33) ≤ t := b54
                              km 75 d221 e91 i108 hq70p hq68p
                        ·
                          have ha : (21/53) ≤ t := b44
                          rcases le_total t (2/5) with a57|b58
                          ·
                            have hb : t ≤ (2/5) := a57
                            have hS : t * prev q 5 63 + prev q 7 63 = d203 t := by rw [show prev q 5 63 = q 58 from rfl, hq58p, show prev q 7 63 = q 56 from rfl, hq56p]; exact i95 t
                            have r59 : 0 < d203 t := e101 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                            by_cases g60 : 1 < d203 t
                            · exact step_kill (hqnn 63) (hrec 63) hS g60
                            · have hq63p : q 63 = 1 - d203 t := step_pos (hqnn 63) (hrec 63) hS r59
                              sp 64 d60 e2 i96 hq64p hq59p hq57p
                              sp 65 d218 e10 i97 hq65p hq60p hq58p
                              sp 66 d84 e96 i98 hq66p hq61p hq59p
                              sp 67 d141 e153 i99 hq67p hq62p hq60p
                              sp 68 d78 e143 i100 hq68p hq63p hq61p
                              sp 69 d199 e176 i101 hq69p hq64p hq62p
                              sp 70 d89 e119 i102 hq70p hq65p hq63p
                              km 75 d221 e91 i108 hq70p hq68p
                          ·
                            have ha : (2/5) ≤ t := b58
                            km 63 d203 e205 i95 hq58p hq56p
                      ·
                        have ha : (3/7) ≤ t := b42
                        rcases le_total t (22/51) with a61|b62
                        ·
                          have hb : t ≤ (22/51) := a61
                          have hS : t * prev q 5 55 + prev q 7 55 = d214 t := by rw [show prev q 5 55 = q 50 from rfl, hq50p, show prev q 7 55 = q 48 from rfl, hq48p]; exact i87 t
                          have r63 : 0 < d214 t := e111 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                          by_cases g64 : 1 < d214 t
                          · exact step_kill (hqnn 55) (hrec 55) hS g64
                          · have hq55p : q 55 = 1 - d214 t := step_pos (hqnn 55) (hrec 55) hS r63
                            sp 56 d128 e211 i88 hq56p hq51p hq49p
                            sp 57 d134 e55 i89 hq57p hq52p hq50p
                            sp 58 d67 e76 i90 hq58p hq53p hq51p
                            km 63 d203 e205 i95 hq58p hq56p
                        ·
                          have ha : (22/51) ≤ t := b62
                          km 55 d214 e8 i87 hq50p hq48p
                    ·
                      have ha : (7/15) ≤ t := b40
                      rcases le_total t (29/62) with a65|b66
                      ·
                        have hb : t ≤ (29/62) := a65
                        have hS : t * prev q 5 53 + prev q 7 53 = d192 t := by rw [show prev q 5 53 = q 48 from rfl, hq48p, show prev q 7 53 = q 46 from rfl, hq46p]; exact i85 t
                        have r67 : 0 < d192 t := e31 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                        by_cases g68 : 1 < d192 t
                        · exact step_kill (hqnn 53) (hrec 53) hS g68
                        · have hq53p : q 53 = 1 - d192 t := step_pos (hqnn 53) (hrec 53) hS r67
                          km 55 d214 e8 i87 hq50p hq48p
                      ·
                        have ha : (29/62) ≤ t := b66
                        km 53 d192 e189 i85 hq48p hq46p
                  ·
                    have ha : (9/19) ≤ t := b38
                    rcases le_total t (10/21) with a69|b70
                    ·
                      have hb : t ≤ (10/21) := a69
                      have hS : t * prev q 5 41 + prev q 7 41 = d231 t := by rw [show prev q 5 41 = q 36 from rfl, hq36p, show prev q 7 41 = q 34 from rfl, hq34p]; exact i74 t
                      have r71 : 0 < d231 t := e37 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                      by_cases g72 : 1 < d231 t
                      · exact step_kill (hqnn 41) (hrec 41) hS g72
                      · have hq41p : q 41 = 1 - d231 t := step_pos (hqnn 41) (hrec 41) hS r71
                        sp 42 d65 e0 i75 hq42p hq37p hq35p
                        sp 43 d174 e81 i76 hq43p hq38p hq36p
                        sp 44 d23 e36 i29 hq44p hq39p hq37p
                        sp 45 d255 e154 i77 hq45p hq40p hq38p
                        sp 46 d115 e48 i78 hq46p hq41p hq39p
                        sp 47 d207 e53 i79 hq47p hq42p hq40p
                        sp 48 d58 e186 i80 hq48p hq43p hq41p
                        km 53 d192 e189 i85 hq48p hq46p
                    ·
                      have ha : (10/21) ≤ t := b70
                      km 41 d231 e129 i74 hq36p hq34p
             ·
              km 23 d212 e247 i64 hq181 hq161
           ·
            sp 15 d229 e61 i6 hq15p hq10p hq80
            fr 16 i0 hq110 hq90 hq160 hq161
            ·
             sp 17 d159 e17 i7 hq17p hq12p hq10p
             fr 18 i0 hq130 hq110 hq180 hq181
             ·
              sp 19 d156 e14 i111 hq19p hq141 hq12p
              sp 20 d102 e249 i9 hq20p hq15p hq130
              sp 21 d129 e218 i2 hq21p hq160 hq141
              sp 22 d32 e261 i10 hq22p hq17p hq15p
              fr 23 i0 hq180 hq160 hq230 hq231
              ·
               sp 24 d45 e122 i112 hq24p hq19p hq17p
               sp 25 d238 e248 i12 hq25p hq20p hq180
               sp 26 d130 e268 i113 hq26p hq21p hq19p
               sp 27 d178 e59 i14 hq27p hq22p hq20p
               fr 28 i5 hq230 hq21p hq280 hq281
               ·
                sp 29 d201 e235 i114 hq29p hq24p hq22p
                sp 30 d112 e180 i16 hq30p hq25p hq230
                rcases le_total t (3997/12000) with a73|b74
                ·
                  have hb : t ≤ (3997/12000) := a73
                  sp 31 d188 e161 i115 hq31p hq26p hq24p
                  sp 32 d55 e149 i18 hq32p hq27p hq25p
                  sp 33 d156 e14 i116 hq33p hq280 hq26p
                  sp 34 d10 e44 i117 hq34p hq29p hq27p
                  sp 35 d250 e136 i20 hq35p hq30p hq280
                  sp 36 d14 e214 i118 hq36p hq31p hq29p
                  sp 37 d195 e107 i22 hq37p hq32p hq30p
                  sp 38 d71 e33 i119 hq38p hq33p hq31p
                  sp 39 d152 e77 i120 hq39p hq34p hq32p
                  sp 40 d126 e166 i121 hq40p hq35p hq33p
                  sp 41 d166 e155 i122 hq41p hq36p hq34p
                  sp 42 d66 e93 i27 hq42p hq37p hq35p
                  sp 43 d163 e206 i123 hq43p hq38p hq36p
                  sp 44 d25 e267 i124 hq44p hq39p hq37p
                  rcases le_total t (12/37) with a75|b76
                  ·
                    have hb : t ≤ (12/37) := a75
                    sp 45 d258 e104 i125 hq45p hq40p hq38p
                    sp 46 d46 e40 i126 hq46p hq41p hq39p
                    sp 47 d205 e20 i127 hq47p hq42p hq40p
                    sp 48 d48 e16 i128 hq48p hq43p hq41p
                    sp 49 d169 e225 i129 hq49p hq44p hq42p
                    sp 50 d83 e254 i130 hq50p hq45p hq43p
                    sp 51 d197 e42 i131 hq51p hq46p hq44p
                    sp 52 d75 e68 i132 hq52p hq47p hq45p
                    sp 53 d209 e173 i133 hq53p hq48p hq46p
                    sp 54 d44 e269 i134 hq54p hq49p hq47p
                    sp 55 d217 e245 i135 hq55p hq50p hq48p
                    sp 56 d79 e246 i136 hq56p hq51p hq49p
                    rcases le_total t (10/31) with a77|b78
                    ·
                      have hb : t ≤ (10/31) := a77
                      sp 57 d136 e89 i137 hq57p hq52p hq50p
                      sp 58 d17 e221 i138 hq58p hq53p hq51p
                      sp 59 d182 e54 i139 hq59p hq54p hq52p
                      sp 60 d87 e231 i140 hq60p hq55p hq53p
                      sp 61 d144 e92 i141 hq61p hq56p hq54p
                      sp 62 d7 e146 i142 hq62p hq57p hq55p
                      sp 63 d165 e219 i143 hq63p hq58p hq56p
                      sp 64 d61 e60 i144 hq64p hq59p hq57p
                      sp 65 d220 e13 i145 hq65p hq60p hq58p
                      sp 66 d21 e168 i146 hq66p hq61p hq59p
                      sp 67 d140 e251 i147 hq67p hq62p hq60p
                      sp 68 d43 e163 i148 hq68p hq63p hq61p
                      rcases le_total t (2/7) with a79|b80
                      ·
                        have hb : t ≤ (2/7) := a79
                        sp 69 d200 e52 i149 hq69p hq64p hq62p
                        sp 70 d90 e164 i150 hq70p hq65p hq63p
                        sp 71 d164 e15 i151 hq71p hq66p hq64p
                        sp 72 d12 e159 i152 hq72p hq67p hq65p
                        sp 73 d184 e3 i153 hq73p hq68p hq66p
                        sp 74 d70 e9 i154 hq74p hq69p hq67p
                        sp 75 d222 e215 i155 hq75p hq70p hq68p
                        sp 76 d27 e65 i156 hq76p hq71p hq69p
                        sp 77 d146 e197 i157 hq77p hq72p hq70p
                        sp 78 d68 e99 i158 hq78p hq73p hq71p
                        sp 79 d210 e224 i159 hq79p hq74p hq72p
                        sp 80 d91 e253 i160 hq80p hq75p hq73p
                        sp 81 d172 e270 i161 hq81p hq76p hq74p
                        sp 82 d18 e264 i162 hq82p hq77p hq75p
                        rcases le_total t (4/15) with a81|b82
                        ·
                          have hb : t ≤ (4/15) := a81
                          sp 83 d137 e126 i163 hq83p hq78p hq76p
                          sp 84 d5 e22 i164 hq84p hq79p hq77p
                          sp 85 d223 e117 i165 hq85p hq80p hq78p
                          sp 86 d49 e57 i166 hq86p hq81p hq79p
                          sp 87 d151 e12 i167 hq87p hq82p hq80p
                          sp 88 d16 e135 i168 hq88p hq83p hq81p
                          sp 89 d143 e138 i169 hq89p hq84p hq82p
                          sp 90 d92 e150 i170 hq90p hq85p hq83p
                          sp 91 d187 e73 i171 hq91p hq86p hq84p
                          sp 92 d20 e262 i172 hq92p hq87p hq85p
                          sp 93 d155 e125 i173 hq93p hq88p hq86p
                          sp 94 d15 e95 i174 hq94p hq89p hq87p
                          rcases le_total t (5/19) with a83|b84
                          ·
                            have hb : t ≤ (5/19) := a83
                            sp 95 d224 e86 i175 hq95p hq90p hq88p
                            sp 96 d62 e151 i176 hq96p hq91p hq89p
                            rcases le_total t (8/31) with a85|b86
                            ·
                              have hb : t ≤ (8/31) := a85
                              sp 97 d153 e184 i177 hq97p hq92p hq90p
                              sp 98 d26 e172 i178 hq98p hq93p hq91p
                              sp 99 d150 e240 i179 hq99p hq94p hq92p
                              sp 100 d96 e220 i180 hq100p hq95p hq93p
                              sp 101 d208 e41 i181 hq101p hq96p hq94p
                              sp 102 d22 e63 i182 hq102p hq97p hq95p
                              sp 103 d171 e128 i183 hq103p hq98p hq96p
                              km 108 d47 e152 i184 hq103p hq101p
                            ·
                              have ha : (8/31) ≤ t := b86
                              rcases le_total t (7/27) with a87|b88
                              ·
                                have hb : t ≤ (7/27) := a87
                                have hS : t * prev q 5 97 + prev q 7 97 = d153 t := by rw [show prev q 5 97 = q 92 from rfl, hq92p, show prev q 7 97 = q 90 from rfl, hq90p]; exact i177 t
                                have r89 : 0 < d153 t := e184 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                                by_cases g90 : 1 < d153 t
                                · exact step_kill (hqnn 97) (hrec 97) hS g90
                                · have hq97p : q 97 = 1 - d153 t := step_pos (hqnn 97) (hrec 97) hS r89
                                  sp 98 d26 e172 i178 hq98p hq93p hq91p
                                  sp 99 d150 e240 i179 hq99p hq94p hq92p
                                  sp 100 d96 e220 i180 hq100p hq95p hq93p
                                  sp 101 d208 e41 i181 hq101p hq96p hq94p
                                  sp 102 d22 e63 i182 hq102p hq97p hq95p
                                  km 107 d160 e70 i185 hq102p hq100p
                              ·
                                have ha : (7/27) ≤ t := b88
                                km 97 d153 e19 i177 hq92p hq90p
                          ·
                            have ha : (5/19) ≤ t := b84
                            have hS : t * prev q 5 95 + prev q 7 95 = d224 t := by rw [show prev q 5 95 = q 90 from rfl, hq90p, show prev q 7 95 = q 88 from rfl, hq88p]; exact i175 t
                            have r91 : 0 < d224 t := e86 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                            by_cases g92 : 1 < d224 t
                            · exact step_kill (hqnn 95) (hrec 95) hS g92
                            · have hq95p : q 95 = 1 - d224 t := step_pos (hqnn 95) (hrec 95) hS r91
                              km 97 d153 e19 i177 hq92p hq90p
                        ·
                          have ha : (4/15) ≤ t := b82
                          rcases le_total t (7/26) with a93|b94
                          ·
                            have hb : t ≤ (7/26) := a93
                            have hS : t * prev q 5 83 + prev q 7 83 = d137 t := by rw [show prev q 5 83 = q 78 from rfl, hq78p, show prev q 7 83 = q 76 from rfl, hq76p]; exact i163 t
                            have r95 : 0 < d137 t := e126 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                            by_cases g96 : 1 < d137 t
                            · exact step_kill (hqnn 83) (hrec 83) hS g96
                            · have hq83p : q 83 = 1 - d137 t := step_pos (hqnn 83) (hrec 83) hS r95
                              sp 84 d5 e22 i164 hq84p hq79p hq77p
                              sp 85 d223 e117 i165 hq85p hq80p hq78p
                              sp 86 d49 e57 i166 hq86p hq81p hq79p
                              sp 87 d151 e12 i167 hq87p hq82p hq80p
                              sp 88 d16 e135 i168 hq88p hq83p hq81p
                              sp 89 d143 e138 i169 hq89p hq84p hq82p
                              sp 90 d92 e150 i170 hq90p hq85p hq83p
                              km 95 d224 e193 i175 hq90p hq88p
                          ·
                            have ha : (7/26) ≤ t := b94
                            km 83 d137 e39 i163 hq78p hq76p
                      ·
                        have ha : (2/7) ≤ t := b80
                        rcases le_total t (11/38) with a97|b98
                        ·
                          have hb : t ≤ (11/38) := a97
                          have hS : t * prev q 5 69 + prev q 7 69 = d200 t := by rw [show prev q 5 69 = q 64 from rfl, hq64p, show prev q 7 69 = q 62 from rfl, hq62p]; exact i149 t
                          have r99 : 0 < d200 t := e52 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                          by_cases g100 : 1 < d200 t
                          · exact step_kill (hqnn 69) (hrec 69) hS g100
                          · have hq69p : q 69 = 1 - d200 t := step_pos (hqnn 69) (hrec 69) hS r99
                            sp 70 d90 e164 i150 hq70p hq65p hq63p
                            sp 71 d164 e15 i151 hq71p hq66p hq64p
                            sp 72 d12 e159 i152 hq72p hq67p hq65p
                            sp 73 d184 e3 i153 hq73p hq68p hq66p
                            sp 74 d70 e9 i154 hq74p hq69p hq67p
                            sp 75 d222 e215 i155 hq75p hq70p hq68p
                            sp 76 d27 e65 i156 hq76p hq71p hq69p
                            sp 77 d146 e197 i157 hq77p hq72p hq70p
                            sp 78 d68 e99 i158 hq78p hq73p hq71p
                            km 83 d137 e39 i163 hq78p hq76p
                        ·
                          have ha : (11/38) ≤ t := b98
                          km 69 d200 e223 i149 hq64p hq62p
                    ·
                      have ha : (10/31) ≤ t := b78
                      rcases le_total t (11/34) with a101|b102
                      ·
                        have hb : t ≤ (11/34) := a101
                        have hS : t * prev q 5 57 + prev q 7 57 = d136 t := by rw [show prev q 5 57 = q 52 from rfl, hq52p, show prev q 7 57 = q 50 from rfl, hq50p]; exact i137 t
                        have r103 : 0 < d136 t := e89 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                        by_cases g104 : 1 < d136 t
                        · exact step_kill (hqnn 57) (hrec 57) hS g104
                        · have hq57p : q 57 = 1 - d136 t := step_pos (hqnn 57) (hrec 57) hS r103
                          sp 58 d17 e221 i138 hq58p hq53p hq51p
                          sp 59 d182 e54 i139 hq59p hq54p hq52p
                          sp 60 d87 e231 i140 hq60p hq55p hq53p
                          sp 61 d144 e92 i141 hq61p hq56p hq54p
                          sp 62 d7 e146 i142 hq62p hq57p hq55p
                          sp 63 d165 e219 i143 hq63p hq58p hq56p
                          sp 64 d61 e60 i144 hq64p hq59p hq57p
                          km 69 d200 e223 i149 hq64p hq62p
                      ·
                        have ha : (11/34) ≤ t := b102
                        km 57 d136 e175 i137 hq52p hq50p
                  ·
                    have ha : (12/37) ≤ t := b76
                    rcases le_total t (13/40) with a105|b106
                    ·
                      have hb : t ≤ (13/40) := a105
                      have hS : t * prev q 5 45 + prev q 7 45 = d258 t := by rw [show prev q 5 45 = q 40 from rfl, hq40p, show prev q 7 45 = q 38 from rfl, hq38p]; exact i125 t
                      have r107 : 0 < d258 t := e104 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                      by_cases g108 : 1 < d258 t
                      · exact step_kill (hqnn 45) (hrec 45) hS g108
                      · have hq45p : q 45 = 1 - d258 t := step_pos (hqnn 45) (hrec 45) hS r107
                        sp 46 d46 e40 i126 hq46p hq41p hq39p
                        sp 47 d205 e20 i127 hq47p hq42p hq40p
                        sp 48 d48 e16 i128 hq48p hq43p hq41p
                        sp 49 d169 e225 i129 hq49p hq44p hq42p
                        sp 50 d83 e254 i130 hq50p hq45p hq43p
                        sp 51 d197 e42 i131 hq51p hq46p hq44p
                        sp 52 d75 e68 i132 hq52p hq47p hq45p
                        km 57 d136 e175 i137 hq52p hq50p
                    ·
                      have ha : (13/40) ≤ t := b106
                      km 45 d258 e30 i125 hq40p hq38p
                ·
                  have ha : (3997/12000) ≤ t := b74
                  rcases le_total t (4003/12000) with a109|b110
                  ·
                    have hb : t ≤ (4003/12000) := a109
                    have hS : t * prev q 5 31 + prev q 7 31 = d188 t := by rw [show prev q 5 31 = q 26 from rfl, hq26p, show prev q 7 31 = q 24 from rfl, hq24p]; exact i115 t
                    have r111 : 0 < d188 t := e161 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                    by_cases g112 : 1 < d188 t
                    · exact step_kill (hqnn 31) (hrec 31) hS g112
                    · have hq31p : q 31 = 1 - d188 t := step_pos (hqnn 31) (hrec 31) hS r111
                      sp 32 d55 e149 i18 hq32p hq27p hq25p
                      sp 33 d156 e14 i116 hq33p hq280 hq26p
                      sp 34 d10 e44 i117 hq34p hq29p hq27p
                      sp 35 d250 e136 i20 hq35p hq30p hq280
                      sp 36 d14 e214 i118 hq36p hq31p hq29p
                      sp 37 d195 e107 i22 hq37p hq32p hq30p
                      sp 38 d71 e33 i119 hq38p hq33p hq31p
                      sp 39 d152 e77 i120 hq39p hq34p hq32p
                      sp 40 d126 e166 i121 hq40p hq35p hq33p
                      km 45 d258 e30 i125 hq40p hq38p
                  ·
                    have ha : (4003/12000) ≤ t := b110
                    km 31 d188 e38 i115 hq26p hq24p
               ·
                sp 29 d201 e235 i114 hq29p hq24p hq22p
                sp 30 d112 e180 i16 hq30p hq25p hq230
                km 35 d251 e229 i41 hq30p hq281
              ·
               sp 24 d45 e122 i112 hq24p hq19p hq17p
               sp 25 d238 e248 i12 hq25p hq20p hq180
               km 30 d113 e24 i42 hq25p hq231
             ·
              sp 19 d156 e14 i111 hq19p hq141 hq12p
              sp 20 d102 e249 i9 hq20p hq15p hq130
              km 25 d239 e234 i65 hq20p hq181
            ·
             km 21 d212 e247 i64 hq161 hq141
          ·
           fr 14 i5 hq90 hq7p hq140 hq141
           ·
            sp 15 d229 e61 i6 hq15p hq10p hq80
            km 20 d103 e45 i186 hq15p hq131
           ·
            sp 15 d229 e61 i6 hq15p hq10p hq80
            km 20 d103 e45 i186 hq15p hq131
         ·
          sp 12 d131 e147 i4 hq12p hq7p hq5p
          fr 13 i0 hq80 hq60 hq130 hq131
          ·
           fr 14 i5 hq90 hq7p hq140 hq141
           ·
            sp 15 d229 e61 i6 hq15p hq10p hq80
            sp 16 d211 e217 i1 hq16p hq111 hq90
            sp 17 d159 e17 i7 hq17p hq12p hq10p
            sp 18 d129 e218 i2 hq18p hq130 hq111
            sp 19 d211 e217 i8 hq19p hq140 hq12p
            sp 20 d102 e249 i9 hq20p hq15p hq130
            sp 21 d94 e228 i3 hq21p hq16p hq140
            sp 22 d32 e261 i10 hq22p hq17p hq15p
            sp 23 d131 e147 i4 hq23p hq18p hq16p
            sp 24 d28 e252 i11 hq24p hq19p hq17p
            sp 25 d238 e248 i187 hq25p hq20p hq18p
            sp 26 d227 e183 i188 hq26p hq21p hq19p
            sp 27 d178 e59 i14 hq27p hq22p hq20p
            sp 28 d159 e17 i7 hq28p hq23p hq21p
            sp 29 d189 e162 i15 hq29p hq24p hq22p
            sp 30 d111 e171 i189 hq30p hq25p hq23p
            sp 31 d98 e121 i190 hq31p hq26p hq24p
            sp 32 d55 e149 i18 hq32p hq27p hq25p
            sp 33 d30 e241 i191 hq33p hq28p hq26p
            sp 34 d2 e174 i19 hq34p hq29p hq27p
            sp 35 d247 e190 i192 hq35p hq30p hq28p
            km 40 d120 e258 i193 hq35p hq33p
           ·
            sp 15 d229 e61 i6 hq15p hq10p hq80
            sp 16 d211 e217 i1 hq16p hq111 hq90
            km 21 d95 e259 i194 hq16p hq141
          ·
           km 18 d212 e247 i64 hq131 hq111
        ·
         sp 10 d94 e228 i3 hq10p hq5p hq30
         fr 11 i0 hq60 hq40 hq110 hq111
         ·
          sp 12 d131 e147 i4 hq12p hq7p hq5p
          fr 13 i0 hq80 hq60 hq130 hq131
          ·
           sp 14 d211 e217 i195 hq14p hq91 hq7p
           sp 15 d229 e61 i6 hq15p hq10p hq80
           sp 16 d129 e218 i2 hq16p hq110 hq91
           sp 17 d159 e17 i7 hq17p hq12p hq10p
           fr 18 i0 hq130 hq110 hq180 hq181
           ·
            sp 19 d93 e94 i196 hq19p hq14p hq12p
            sp 20 d102 e249 i9 hq20p hq15p hq130
            sp 21 d131 e147 i4 hq21p hq16p hq14p
            sp 22 d32 e261 i10 hq22p hq17p hq15p
            fr 23 i5 hq180 hq16p hq230 hq231
            ·
             sp 24 d226 e108 i197 hq24p hq19p hq17p
             sp 25 d238 e248 i12 hq25p hq20p hq180
             sp 26 d158 e194 i198 hq26p hq21p hq19p
             sp 27 d178 e59 i14 hq27p hq22p hq20p
             sp 28 d211 e217 i8 hq28p hq230 hq21p
             sp 29 d97 e120 i199 hq29p hq24p hq22p
             sp 30 d112 e180 i16 hq30p hq25p hq230
             rcases le_total t (8/19) with a113|b114
             ·
               have hb : t ≤ (8/19) := a113
               sp 31 d33 e185 i200 hq31p hq26p hq24p
               sp 32 d55 e149 i18 hq32p hq27p hq25p
               sp 33 d29 e207 i201 hq33p hq28p hq26p
               sp 34 d232 e156 i202 hq34p hq29p hq27p
               sp 35 d248 e131 i203 hq35p hq30p hq28p
               sp 36 d175 e112 i204 hq36p hq31p hq29p
               sp 37 d195 e107 i22 hq37p hq32p hq30p
               sp 38 d191 e32 i205 hq38p hq33p hq31p
               sp 39 d105 e201 i206 hq39p hq34p hq32p
               sp 40 d121 e210 i207 hq40p hq35p hq33p
               sp 41 d51 e114 i208 hq41p hq36p hq34p
               sp 42 d64 e67 i209 hq42p hq37p hq35p
               sp 43 d1 e142 i210 hq43p hq38p hq36p
               sp 44 d241 e145 i211 hq44p hq39p hq37p
               km 49 d116 e233 i212 hq44p hq42p
             ·
               have ha : (8/19) ≤ t := b114
               rcases le_total t (11/26) with a115|b116
               ·
                 have hb : t ≤ (11/26) := a115
                 have hS : t * prev q 5 31 + prev q 7 31 = d33 t := by rw [show prev q 5 31 = q 26 from rfl, hq26p, show prev q 7 31 = q 24 from rfl, hq24p]; exact i200 t
                 have r117 : 0 < d33 t := e185 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                 by_cases g118 : 1 < d33 t
                 · exact step_kill (hqnn 31) (hrec 31) hS g118
                 · have hq31p : q 31 = 1 - d33 t := step_pos (hqnn 31) (hrec 31) hS r117
                   sp 32 d55 e149 i18 hq32p hq27p hq25p
                   sp 33 d29 e207 i201 hq33p hq28p hq26p
                   sp 34 d232 e156 i202 hq34p hq29p hq27p
                   sp 35 d248 e131 i203 hq35p hq30p hq28p
                   sp 36 d175 e112 i204 hq36p hq31p hq29p
                   sp 37 d195 e107 i22 hq37p hq32p hq30p
                   sp 38 d191 e32 i205 hq38p hq33p hq31p
                   sp 39 d105 e201 i206 hq39p hq34p hq32p
                   sp 40 d121 e210 i207 hq40p hq35p hq33p
                   km 45 d259 e232 i213 hq40p hq38p
               ·
                 have ha : (11/26) ≤ t := b116
                 km 31 d33 e82 i200 hq26p hq24p
            ·
             sp 24 d226 e108 i197 hq24p hq19p hq17p
             sp 25 d238 e248 i12 hq25p hq20p hq180
             km 30 d113 e24 i42 hq25p hq231
           ·
            sp 19 d93 e94 i196 hq19p hq14p hq12p
            sp 20 d102 e249 i9 hq20p hq15p hq130
            km 25 d239 e234 i65 hq20p hq181
          ·
           sp 14 d211 e217 i195 hq14p hq91 hq7p
           sp 15 d229 e61 i6 hq15p hq10p hq80
           km 20 d103 e45 i186 hq15p hq131
         ·
          km 16 d212 e247 i64 hq111 hq91
       ·
        fr 9 i0 hq40 hq20 hq90 hq91
        ·
         sp 10 d94 e228 i3 hq10p hq5p hq30
         km 15 d230 e6 i214 hq10p hq81
        ·
         sp 10 d94 e228 i3 hq10p hq5p hq30
         km 15 d230 e6 i214 hq10p hq81
      ·
       sp 7 d129 e218 i2 hq7p hq20 hq0
       fr 8 i0 hq30 hq10 hq80 hq81
       ·
        fr 9 i0 hq40 hq20 hq90 hq91
        ·
         sp 10 d94 e228 i3 hq10p hq5p hq30
         sp 11 d211 e217 i1 hq11p hq61 hq40
         sp 12 d131 e147 i4 hq12p hq7p hq5p
         sp 13 d129 e218 i2 hq13p hq80 hq61
         fr 14 i5 hq90 hq7p hq140 hq141
         ·
          sp 15 d229 e61 i6 hq15p hq10p hq80
          sp 16 d94 e228 i3 hq16p hq11p hq90
          sp 17 d159 e17 i7 hq17p hq12p hq10p
          sp 18 d131 e147 i4 hq18p hq13p hq11p
          sp 19 d211 e217 i8 hq19p hq140 hq12p
          sp 20 d102 e249 i215 hq20p hq15p hq13p
          sp 21 d229 e61 i6 hq21p hq16p hq140
          sp 22 d32 e261 i10 hq22p hq17p hq15p
          sp 23 d159 e17 i7 hq23p hq18p hq16p
          sp 24 d28 e252 i11 hq24p hq19p hq17p
          sp 25 d237 e257 i216 hq25p hq20p hq18p
          sp 26 d100 e109 i217 hq26p hq21p hq19p
          sp 27 d178 e59 i14 hq27p hq22p hq20p
          sp 28 d32 e261 i10 hq28p hq23p hq21p
          sp 29 d189 e162 i15 hq29p hq24p hq22p
          sp 30 d109 e7 i218 hq30p hq25p hq23p
          sp 31 d234 e179 i219 hq31p hq26p hq24p
          sp 32 d54 e188 i220 hq32p hq27p hq25p
          sp 33 d176 e35 i221 hq33p hq28p hq26p
          sp 34 d2 e174 i19 hq34p hq29p hq27p
          sp 35 d245 e170 i222 hq35p hq30p hq28p
          sp 36 d114 e87 i223 hq36p hq31p hq29p
          rcases le_total t (3/8) with a119|b120
          ·
            have hb : t ≤ (3/8) := a119
            sp 37 d196 e49 i224 hq37p hq32p hq30p
            sp 38 d57 e28 i225 hq38p hq33p hq31p
            sp 39 d149 e198 i226 hq39p hq34p hq32p
            rcases le_total t (8/23) with a121|b122
            ·
              have hb : t ≤ (8/23) := a121
              km 40 d119 e203 i227 hq35p hq33p
            ·
              have ha : (8/23) ≤ t := b122
              rcases le_total t (7/20) with a123|b124
              ·
                have hb : t ≤ (7/20) := a123
                have hS : t * prev q 5 40 + prev q 7 40 = d119 t := by rw [show prev q 5 40 = q 35 from rfl, hq35p, show prev q 7 40 = q 33 from rfl, hq33p]; exact i227 t
                have r125 : 0 < d119 t := e130 (by linarith only [ha, hb]) (by linarith only [ha, hb])
                by_cases g126 : 1 < d119 t
                · exact step_kill (hqnn 40) (hrec 40) hS g126
                · have hq40p : q 40 = 1 - d119 t := step_pos (hqnn 40) (hrec 40) hS r125
                  sp 41 d243 e34 i228 hq41p hq36p hq34p
                  sp 42 d63 e144 i229 hq42p hq37p hq35p
                  sp 43 d193 e72 i230 hq43p hq38p hq36p
                  sp 44 d24 e182 i231 hq44p hq39p hq37p
                  sp 45 d254 e23 i232 hq45p hq40p hq38p
                  sp 46 d127 e165 i233 hq46p hq41p hq39p
                  km 51 d253 e100 i234 hq46p hq44p
              ·
                have ha : (7/20) ≤ t := b124
                sp 40 d119 e130 i227 hq40p hq35p hq33p
                sp 41 d243 e34 i228 hq41p hq36p hq34p
                sp 42 d63 e144 i229 hq42p hq37p hq35p
                sp 43 d193 e72 i230 hq43p hq38p hq36p
                sp 44 d24 e182 i231 hq44p hq39p hq37p
                sp 45 d254 e23 i232 hq45p hq40p hq38p
                sp 46 d127 e165 i233 hq46p hq41p hq39p
                km 51 d253 e100 i234 hq46p hq44p
          ·
            have ha : (3/8) ≤ t := b120
            rcases le_total t (14/37) with a127|b128
            ·
              have hb : t ≤ (14/37) := a127
              have hS : t * prev q 5 37 + prev q 7 37 = d196 t := by rw [show prev q 5 37 = q 32 from rfl, hq32p, show prev q 7 37 = q 30 from rfl, hq30p]; exact i224 t
              have r129 : 0 < d196 t := e49 (by linarith only [ha, hb]) (by linarith only [ha, hb])
              by_cases g130 : 1 < d196 t
              · exact step_kill (hqnn 37) (hrec 37) hS g130
              · have hq37p : q 37 = 1 - d196 t := step_pos (hqnn 37) (hrec 37) hS r129
                sp 38 d57 e28 i225 hq38p hq33p hq31p
                sp 39 d149 e198 i226 hq39p hq34p hq32p
                sp 40 d119 e130 i227 hq40p hq35p hq33p
                sp 41 d243 e34 i228 hq41p hq36p hq34p
                sp 42 d63 e144 i229 hq42p hq37p hq35p
                sp 43 d193 e72 i230 hq43p hq38p hq36p
                sp 44 d24 e182 i231 hq44p hq39p hq37p
                sp 45 d254 e23 i232 hq45p hq40p hq38p
                sp 46 d127 e165 i233 hq46p hq41p hq39p
                km 51 d253 e100 i234 hq46p hq44p
            ·
              have ha : (14/37) ≤ t := b128
              km 37 d196 e102 i224 hq32p hq30p
         ·
          sp 15 d229 e61 i6 hq15p hq10p hq80
          sp 16 d94 e228 i3 hq16p hq11p hq90
          km 21 d230 e6 i214 hq16p hq141
        ·
         sp 10 d94 e228 i3 hq10p hq5p hq30
         sp 11 d211 e217 i1 hq11p hq61 hq40
         km 16 d95 e259 i194 hq11p hq91
       ·
        km 13 d212 e247 i64 hq81 hq61
     ·
      have hS : t * prev q 5 5 + prev q 7 5 = d211 t := by rw [show prev q 5 5 = q 0 from rfl, hq0, show prev q 7 5 = (0:ℝ) from rfl]; exact i1 t
      have he : 0 < d211 t := e217 (by linarith only [ha, hb]) (by linarith only [ha, hb])
      have hq5p : q 5 = 1 - d211 t := step_pos (hqnn 5) (hrec 5) hS he
      have hS : t * prev q 5 6 + prev q 7 6 = 0 := by rw [show prev q 5 6 = q 1 from rfl, hq10, show prev q 7 6 = (0:ℝ) from rfl]; exact i0 t
      rcases free_split (hrec 6) hS with hq60 | hq61
      ·
       sp 7 d129 e218 i2 hq7p hq20 hq0
       fr 8 i0 hq30 hq10 hq80 hq81
       ·
        sp 9 d211 e217 i1 hq9p hq41 hq20
        sp 10 d94 e228 i3 hq10p hq5p hq30
        sp 11 d129 e218 i2 hq11p hq60 hq41
        sp 12 d131 e147 i4 hq12p hq7p hq5p
        fr 13 i0 hq80 hq60 hq130 hq131
        ·
         sp 14 d94 e228 i235 hq14p hq9p hq7p
         sp 15 d229 e61 i6 hq15p hq10p hq80
         sp 16 d131 e147 i4 hq16p hq11p hq9p
         sp 17 d159 e17 i7 hq17p hq12p hq10p
         fr 18 i5 hq130 hq11p hq180 hq181
         ·
          sp 19 d228 e110 i236 hq19p hq14p hq12p
          sp 20 d102 e249 i9 hq20p hq15p hq130
          sp 21 d159 e17 i7 hq21p hq16p hq14p
          sp 22 d32 e261 i10 hq22p hq17p hq15p
          sp 23 d211 e217 i8 hq23p hq180 hq16p
          sp 24 d99 e90 i237 hq24p hq19p hq17p
          sp 25 d238 e248 i12 hq25p hq20p hq180
          sp 26 d31 e115 i238 hq26p hq21p hq19p
          sp 27 d178 e59 i14 hq27p hq22p hq20p
          sp 28 d28 e252 i11 hq28p hq23p hq21p
          sp 29 d233 e139 i239 hq29p hq24p hq22p
          sp 30 d110 e69 i240 hq30p hq25p hq23p
          rcases le_total t (11/30) with a131|b132
          ·
            have hb : t ≤ (11/30) := a131
            sp 31 d179 e105 i241 hq31p hq26p hq24p
            sp 32 d55 e149 i18 hq32p hq27p hq25p
            sp 33 d190 e118 i242 hq33p hq28p hq26p
            sp 34 d106 e26 i243 hq34p hq29p hq27p
            sp 35 d246 e177 i244 hq35p hq30p hq28p
            sp 36 d52 e133 i245 hq36p hq31p hq29p
            sp 37 d194 e230 i246 hq37p hq32p hq30p
            sp 38 d4 e137 i247 hq38p hq33p hq31p
            sp 39 d242 e66 i248 hq39p hq34p hq32p
            km 44 d117 e56 i249 hq39p hq37p
          ·
            have ha : (11/30) ≤ t := b132
            rcases le_total t (7/19) with a133|b134
            ·
              have hb : t ≤ (7/19) := a133
              have hS : t * prev q 5 31 + prev q 7 31 = d179 t := by rw [show prev q 5 31 = q 26 from rfl, hq26p, show prev q 7 31 = q 24 from rfl, hq24p]; exact i241 t
              have r135 : 0 < d179 t := e105 (by linarith only [ha, hb]) (by linarith only [ha, hb])
              by_cases g136 : 1 < d179 t
              · exact step_kill (hqnn 31) (hrec 31) hS g136
              · have hq31p : q 31 = 1 - d179 t := step_pos (hqnn 31) (hrec 31) hS r135
                sp 32 d55 e149 i18 hq32p hq27p hq25p
                sp 33 d190 e118 i242 hq33p hq28p hq26p
                sp 34 d106 e26 i243 hq34p hq29p hq27p
                sp 35 d246 e177 i244 hq35p hq30p hq28p
                sp 36 d52 e133 i245 hq36p hq31p hq29p
                sp 37 d194 e230 i246 hq37p hq32p hq30p
                sp 38 d4 e137 i247 hq38p hq33p hq31p
                sp 39 d242 e66 i248 hq39p hq34p hq32p
                km 44 d117 e56 i249 hq39p hq37p
            ·
              have ha : (7/19) ≤ t := b134
              km 31 d179 e167 i241 hq26p hq24p
         ·
          sp 19 d228 e110 i236 hq19p hq14p hq12p
          sp 20 d102 e249 i9 hq20p hq15p hq130
          km 25 d239 e234 i65 hq20p hq181
        ·
         sp 14 d94 e228 i235 hq14p hq9p hq7p
         sp 15 d229 e61 i6 hq15p hq10p hq80
         km 20 d103 e45 i186 hq15p hq131
       ·
        sp 9 d211 e217 i1 hq9p hq41 hq20
        sp 10 d94 e228 i3 hq10p hq5p hq30
        km 15 d230 e6 i214 hq10p hq81
      ·
       km 11 d212 e247 i64 hq61 hq41
    ·
     have hS : t * prev q 5 4 + prev q 7 4 = 0 := by rw [show prev q 5 4 = (0:ℝ) from rfl, show prev q 7 4 = (0:ℝ) from rfl]; exact i0 t
     rcases free_split (hrec 4) hS with hq40 | hq41
     ·
      have hS : t * prev q 5 5 + prev q 7 5 = d211 t := by rw [show prev q 5 5 = q 0 from rfl, hq0, show prev q 7 5 = (0:ℝ) from rfl]; exact i1 t
      have he : 0 < d211 t := e217 (by linarith only [ha, hb]) (by linarith only [ha, hb])
      have hq5p : q 5 = 1 - d211 t := step_pos (hqnn 5) (hrec 5) hS he
      km 10 d95 e259 i194 hq5p hq31
     ·
      have hS : t * prev q 5 5 + prev q 7 5 = d211 t := by rw [show prev q 5 5 = q 0 from rfl, hq0, show prev q 7 5 = (0:ℝ) from rfl]; exact i1 t
      have he : 0 < d211 t := e217 (by linarith only [ha, hb]) (by linarith only [ha, hb])
      have hq5p : q 5 = 1 - d211 t := step_pos (hqnn 5) (hrec 5) hS he
      km 10 d95 e259 i194 hq5p hq31
   ·
    km 7 d212 e247 i64 hq21 hq0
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
      sp 7 d129 e218 i2 hq7p hq20 hq0
      sp 8 d129 e218 i2 hq8p hq30 hq11
      fr 9 i0 hq40 hq20 hq90 hq91
      ·
       sp 10 d94 e228 i3 hq10p hq5p hq30
       sp 11 d94 e228 i3 hq11p hq6p hq40
       sp 12 d131 e147 i4 hq12p hq7p hq5p
       sp 13 d131 e147 i4 hq13p hq8p hq6p
       fr 14 i5 hq90 hq7p hq140 hq141
       ·
        sp 15 d229 e61 i250 hq15p hq10p hq8p
        sp 16 d229 e61 i6 hq16p hq11p hq90
        sp 17 d159 e17 i7 hq17p hq12p hq10p
        sp 18 d159 e17 i7 hq18p hq13p hq11p
        sp 19 d211 e217 i8 hq19p hq140 hq12p
        sp 20 d101 e58 i251 hq20p hq15p hq13p
        sp 21 d102 e249 i9 hq21p hq16p hq140
        sp 22 d32 e261 i10 hq22p hq17p hq15p
        sp 23 d32 e261 i10 hq23p hq18p hq16p
        sp 24 d28 e252 i11 hq24p hq19p hq17p
        sp 25 d235 e222 i252 hq25p hq20p hq18p
        sp 26 d236 e212 i253 hq26p hq21p hq19p
        sp 27 d177 e29 i254 hq27p hq22p hq20p
        sp 28 d178 e59 i14 hq28p hq23p hq21p
        sp 29 d189 e162 i15 hq29p hq24p hq22p
        sp 30 d107 e160 i255 hq30p hq25p hq23p
        sp 31 d108 e238 i256 hq31p hq26p hq24p
        rcases le_total t (12/31) with a137|b138
        ·
          have hb : t ≤ (12/31) := a137
          sp 32 d56 e80 i257 hq32p hq27p hq25p
          sp 33 d53 e27 i258 hq33p hq28p hq26p
          sp 34 d3 e141 i259 hq34p hq29p hq27p
          sp 35 d244 e71 i260 hq35p hq30p hq28p
          km 40 d118 e74 i261 hq35p hq33p
        ·
          have ha : (12/31) ≤ t := b138
          rcases le_total t (7/18) with a139|b140
          ·
            have hb : t ≤ (7/18) := a139
            have hS : t * prev q 5 32 + prev q 7 32 = d56 t := by rw [show prev q 5 32 = q 27 from rfl, hq27p, show prev q 7 32 = q 25 from rfl, hq25p]; exact i257 t
            have r141 : 0 < d56 t := e80 (by linarith only [ha, hb]) (by linarith only [ha, hb])
            by_cases g142 : 1 < d56 t
            · exact step_kill (hqnn 32) (hrec 32) hS g142
            · have hq32p : q 32 = 1 - d56 t := step_pos (hqnn 32) (hrec 32) hS r141
              sp 33 d53 e27 i258 hq33p hq28p hq26p
              sp 34 d3 e141 i259 hq34p hq29p hq27p
              sp 35 d244 e71 i260 hq35p hq30p hq28p
              km 40 d118 e74 i261 hq35p hq33p
          ·
            have ha : (7/18) ≤ t := b140
            km 32 d56 e260 i257 hq27p hq25p
       ·
        sp 15 d229 e61 i250 hq15p hq10p hq8p
        sp 16 d229 e61 i6 hq16p hq11p hq90
        km 21 d103 e45 i186 hq16p hq141
      ·
       sp 10 d94 e228 i3 hq10p hq5p hq30
       sp 11 d94 e228 i3 hq11p hq6p hq40
       km 16 d230 e6 i214 hq11p hq91
     ·
      have hS : t * prev q 5 5 + prev q 7 5 = d211 t := by rw [show prev q 5 5 = q 0 from rfl, hq0, show prev q 7 5 = (0:ℝ) from rfl]; exact i1 t
      have he : 0 < d211 t := e217 (by linarith only [ha, hb]) (by linarith only [ha, hb])
      have hq5p : q 5 = 1 - d211 t := step_pos (hqnn 5) (hrec 5) hS he
      have hS : t * prev q 5 6 + prev q 7 6 = d211 t := by rw [show prev q 5 6 = q 1 from rfl, hq11, show prev q 7 6 = (0:ℝ) from rfl]; exact i1 t
      have he : 0 < d211 t := e217 (by linarith only [ha, hb]) (by linarith only [ha, hb])
      have hq6p : q 6 = 1 - d211 t := step_pos (hqnn 6) (hrec 6) hS he
      km 11 d95 e259 i194 hq6p hq41
    ·
     km 8 d212 e247 i64 hq31 hq11
   ·
    km 7 d212 e247 i64 hq21 hq0

end PaperScanDeg7I
