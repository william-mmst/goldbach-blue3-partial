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

namespace PaperScanDeg7IUpper

lemma pos_of_mul_pos {P c : ℝ} (hc : 0 < c) (h : 0 < c * P) : 0 < P := by nlinarith

def prev (q : ℕ → ℝ) (d n : ℕ) : ℝ :=
  if d ≤ n then q (n - d) else 0

lemma coeff_5 (Q : Polynomial ℝ) (t : ℝ) (n : ℕ) :
    ((X ^ 7 + C t * X ^ 5 + C 1) * Q).coeff n =
      Q.coeff n + t * prev Q.coeff 5 n + prev Q.coeff 7 n := by
  simp only [prev, add_mul, mul_assoc, coeff_add, coeff_C_mul,
    coeff_X_pow_mul', one_mul]
  split_ifs <;> ring


lemma forced_val {q S : ℝ} (hq : 0 ≤ q) (hS : 0 < S)
    (h : q + S = 0 ∨ q + S = 1) : q = 1 - S := by
  rcases h with h | h <;> linarith

lemma kill_gt {q S : ℝ} (hq : 0 ≤ q) (hS : 1 < S)
    (h : q + S = 0 ∨ q + S = 1) : False := by
  rcases h with h | h <;> linarith

lemma step_pos {q S d : ℝ} (hq : 0 ≤ q) (h : q + S = 0 ∨ q + S = 1)
    (hS : S = d) (hd : 0 < d) : q = 1 - d := by
  rw [hS] at h; exact forced_val hq hd h

lemma step_kill {q S d : ℝ} (hq : 0 ≤ q) (h : q + S = 0 ∨ q + S = 1)
    (hS : S = d) (hd : 1 < d) : False := by
  rw [hS] at h; exact kill_gt hq hd h

lemma free_split {q S : ℝ} (h : q + S = 0 ∨ q + S = 1) (hS : S = 0) :
    q = 0 ∨ q = 1 := by
  rw [hS, add_zero] at h; exact h


def runJ (s : String) : Lean.Elab.Tactic.TacticM Unit := do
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
end PaperScanDeg7IUpper
