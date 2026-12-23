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

namespace PaperScanDeg7K

private def prev (q : ℕ → ℝ) (d n : ℕ) : ℝ :=
  if d ≤ n then q (n - d) else 0

private lemma coeff_5 (Q : Polynomial ℝ) (t : ℝ) (n : ℕ) :
    ((X ^ 7 + C t * X ^ 5 + C 1) * Q).coeff n =
      Q.coeff n + t * prev Q.coeff 5 n + prev Q.coeff 7 n := by
  simp only [prev, add_mul, mul_assoc, coeff_add, coeff_C_mul,
    coeff_X_pow_mul', one_mul]
  split_ifs <;> ring


private lemma coeff_2 (Q : Polynomial ℝ) (t : ℝ) (n : ℕ) :
    ((X ^ 7 + C t * X ^ 2 + C 1) * Q).coeff n =
      Q.coeff n + t * prev Q.coeff 2 n + prev Q.coeff 7 n := by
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


elab "hp" n:num p:num q:num : tactic => do
  let nn := n.getNat; let pp := p.getNat; let qq := q.getNat
  let rwstr ← if nn ≥ 7 then pure s!"rw [show prev q 5 {nn} = q {nn-5} from rfl, h{nn-5}, show prev q 7 {nn} = q {nn-7} from rfl, h{nn-7}]"
    else if nn ≥ 5 then pure s!"rw [show prev q 5 {nn} = q {nn-5} from rfl, h{nn-5}, show prev q 7 {nn} = (0:ℝ) from rfl]"
    else pure s!"rw [show prev q 5 {nn} = (0:ℝ) from rfl, show prev q 7 {nn} = (0:ℝ) from rfl]"
  runJ s!"(have hS : (1 / 2 : ℝ) * prev q 5 {nn} + prev q 7 {nn} = (({pp}:ℝ)/({qq}:ℝ)) := (by {rwstr}; norm_num); have h{nn} : q {nn} = 1 - (({pp}:ℝ)/({qq}:ℝ)) := step_pos (hqnn {nn}) (hrec {nn}) hS (by norm_num))"

elab "hk" n:num p:num q:num : tactic => do
  let nn := n.getNat; let pp := p.getNat; let qq := q.getNat
  let rwstr ← if nn ≥ 7 then pure s!"rw [show prev q 5 {nn} = q {nn-5} from rfl, h{nn-5}, show prev q 7 {nn} = q {nn-7} from rfl, h{nn-7}]"
    else if nn ≥ 5 then pure s!"rw [show prev q 5 {nn} = q {nn-5} from rfl, h{nn-5}, show prev q 7 {nn} = (0:ℝ) from rfl]"
    else pure s!"rw [show prev q 5 {nn} = (0:ℝ) from rfl, show prev q 7 {nn} = (0:ℝ) from rfl]"
  runJ s!"(have hS : (1 / 2 : ℝ) * prev q 5 {nn} + prev q 7 {nn} = (({pp}:ℝ)/({qq}:ℝ)) := (by {rwstr}; norm_num); exact step_kill (hqnn {nn}) (hrec {nn}) hS (by norm_num))"

elab "hf" n:num : tactic => do
  let nn := n.getNat
  let rwstr ← if nn ≥ 7 then pure s!"rw [show prev q 5 {nn} = q {nn-5} from rfl, h{nn-5}, show prev q 7 {nn} = q {nn-7} from rfl, h{nn-7}]"
    else if nn ≥ 5 then pure s!"rw [show prev q 5 {nn} = q {nn-5} from rfl, h{nn-5}, show prev q 7 {nn} = (0:ℝ) from rfl]"
    else pure s!"rw [show prev q 5 {nn} = (0:ℝ) from rfl, show prev q 7 {nn} = (0:ℝ) from rfl]"
  runJ s!"(have hS : (1 / 2 : ℝ) * prev q 5 {nn} + prev q 7 {nn} = 0 := (by {rwstr}; norm_num); rcases free_split (hrec {nn}) hS with h{nn} | h{nn})"

theorem no_k5_at_half (Q : Polynomial ℝ) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hQ0 : Q.coeff 0 = 1)
    (hR : ∀ i, ((X ^ 7 + C (1 / 2 : ℝ) * X ^ 5 + C 1) * Q).coeff i = 0 ∨
      ((X ^ 7 + C (1 / 2 : ℝ) * X ^ 5 + C 1) * Q).coeff i = 1) : False := by
  let q : ℕ → ℝ := fun n => Q.coeff n
  have hqnn : ∀ n, 0 ≤ q n := hQnn
  have h0 : q 0 = 1 := hQ0
  have hrec : ∀ n, q n + ((1 / 2 : ℝ) * prev q 5 n + prev q 7 n) = 0 ∨
      q n + ((1 / 2 : ℝ) * prev q 5 n + prev q 7 n) = 1 := by
    intro n; have h := hR n; rw [coeff_5 Q (1 / 2 : ℝ) n] at h
    simpa [q, add_assoc, add_left_comm, add_comm] using h
  hf 1
  ·
   hf 2
   ·
    hf 3
    ·
     hf 4
     ·
      hp 5 1 2
      hf 6
      ·
       hp 7 1 1
       hf 8
       ·
        hf 9
        ·
         hp 10 1 4
         hf 11
         ·
          hp 12 1 2
          hf 13
          ·
           hf 14
           ·
            hp 15 3 8
            hf 16
            ·
             hp 17 1 1
             hf 18
             ·
              hp 19 1 2
              hp 20 5 16
              hf 21
              ·
               hp 22 5 8
               hf 23
               ·
                hp 24 1 4
                hp 25 11 32
                hp 26 1 2
                hp 27 7 8
                hf 28
                ·
                 hp 29 3 4
                 hp 30 21 64
                 hp 31 1 1
                 hp 32 23 32
                 hp 33 1 2
                 hp 34 1 4
                 hp 35 43 128
                 hp 36 1 4
                 hp 37 13 16
                 hp 38 1 4
                 hp 39 21 32
                 hp 40 213 256
                 hk 41 9 8
                ·
                 hp 29 3 4
                 hp 30 21 64
                 hp 31 1 1
                 hp 32 23 32
                 hp 33 1 1
                 hp 34 1 4
                 hk 35 171 128
               ·
                hp 24 1 4
                hp 25 11 32
                hp 26 1 2
                hp 27 7 8
                hp 28 1 2
                hp 29 3 4
                hk 30 85 64
              ·
               hp 22 5 8
               hf 23
               ·
                hp 24 1 4
                hp 25 11 32
                hp 26 1 1
                hp 27 7 8
                hp 28 1 1
                hp 29 3 4
                hp 30 21 64
                hp 31 3 4
                hp 32 23 32
                hf 33
                ·
                 hp 34 1 4
                 hp 35 43 128
                 hp 36 3 8
                 hp 37 13 16
                 hp 38 1 4
                 hp 39 21 32
                 hp 40 85 256
                 hk 41 17 16
                ·
                 hp 34 1 4
                 hp 35 43 128
                 hp 36 3 8
                 hp 37 13 16
                 hp 38 3 4
                 hp 39 21 32
                 hk 40 341 256
               ·
                hp 24 1 4
                hp 25 11 32
                hp 26 1 1
                hp 27 7 8
                hk 28 3 2
             ·
              hp 19 1 2
              hp 20 5 16
              hf 21
              ·
               hp 22 5 8
               hp 23 1 2
               hp 24 1 4
               hk 25 43 32
              ·
               hp 22 5 8
               hp 23 1 2
               hp 24 1 4
               hk 25 43 32
            ·
             hp 17 1 1
             hf 18
             ·
              hp 19 1 2
              hp 20 5 16
              hp 21 1 2
              hp 22 5 8
              hp 23 1 1
              hp 24 1 4
              hp 25 11 32
              hp 26 3 4
              hp 27 7 8
              hp 28 1 2
              hp 29 3 4
              hp 30 21 64
              hp 31 7 8
              hp 32 23 32
              hp 33 1 2
              hp 34 1 4
              hp 35 107 128
              hp 36 5 16
              hp 37 13 16
              hp 38 3 8
              hp 39 21 32
              hp 40 149 256
              hk 41 35 32
             ·
              hp 19 1 2
              hp 20 5 16
              hp 21 1 2
              hp 22 5 8
              hk 23 3 2
           ·
            hp 15 3 8
            hf 16
            ·
             hp 17 1 1
             hf 18
             ·
              hp 19 1 1
              hp 20 5 16
              hp 21 1 1
              hp 22 5 8
              hf 23
              ·
               hf 24
               ·
                hp 25 11 32
                hf 26
                ·
                 hp 27 7 8
                 hf 28
                 ·
                  hp 29 3 8
                  hp 30 21 64
                  hf 31
                  ·
                   hp 32 23 32
                   hf 33
                   ·
                    hp 34 7 16
                    hp 35 43 128
                    hp 36 5 8
                    hp 37 13 16
                    hf 38
                    ·
                     hp 39 9 16
                     hp 40 85 256
                     hp 41 3 4
                     hp 42 97 128
                     hp 43 3 8
                     hp 44 13 32
                     hp 45 171 512
                     hp 46 9 16
                     hp 47 101 128
                     hp 48 9 16
                     hp 49 69 128
                     hp 50 981 1024
                     hp 51 13 16
                     hp 52 395 512
                     hp 53 21 32
                     hp 54 113 256
                     hp 55 939 2048
                     hp 56 71 128
                     hp 57 5 32
                     hp 58 23 64
                     hp 59 65 128
                     hp 60 2517 4096
                     hp 61 25 32
                     hp 62 1973 2048
                     hp 63 49 64
                     hk 64 279 256
                    ·
                     hp 39 9 16
                     hp 40 85 256
                     hp 41 3 4
                     hp 42 97 128
                     hp 43 7 8
                     hp 44 13 32
                     hk 45 683 512
                   ·
                    hp 34 7 16
                    hp 35 43 128
                    hp 36 5 8
                    hp 37 13 16
                    hp 38 1 2
                    hp 39 9 16
                    hk 40 341 256
                  ·
                   hp 32 23 32
                   hf 33
                   ·
                    hp 34 7 16
                    hp 35 43 128
                    hk 36 9 8
                   ·
                    hp 34 7 16
                    hp 35 43 128
                    hk 36 9 8
                 ·
                  hp 29 3 8
                  hp 30 21 64
                  hf 31
                  ·
                   hp 32 23 32
                   hp 33 1 2
                   hp 34 7 16
                   hk 35 171 128
                  ·
                   hp 32 23 32
                   hp 33 1 2
                   hp 34 7 16
                   hk 35 171 128
                ·
                 hp 27 7 8
                 hf 28
                 ·
                  hp 29 3 8
                  hp 30 21 64
                  hp 31 1 2
                  hp 32 23 32
                  hp 33 1 1
                  hp 34 7 16
                  hp 35 43 128
                  hp 36 7 8
                  hp 37 13 16
                  hp 38 1 2
                  hp 39 9 16
                  hp 40 85 256
                  hp 41 5 8
                  hp 42 97 128
                  hp 43 3 8
                  hp 44 13 32
                  hp 45 427 512
                  hp 46 5 8
                  hp 47 101 128
                  hp 48 11 16
                  hp 49 69 128
                  hp 50 725 1024
                  hp 51 25 32
                  hp 52 139 512
                  hp 53 17 32
                  hp 54 113 256
                  hp 55 939 2048
                  hp 56 73 128
                  hp 57 21 32
                  hp 58 29 64
                  hk 59 129 128
                 ·
                  hp 29 3 8
                  hp 30 21 64
                  hp 31 1 2
                  hp 32 23 32
                  hk 33 3 2
               ·
                hp 25 11 32
                hf 26
                ·
                 hp 27 7 8
                 hf 28
                 ·
                  hp 29 7 8
                  hp 30 21 64
                  hp 31 1 1
                  hp 32 23 32
                  hf 33
                  ·
                   hp 34 3 16
                   hp 35 43 128
                   hp 36 1 8
                   hp 37 13 16
                   hf 38
                   ·
                    hp 39 11 16
                    hp 40 85 256
                    hk 41 5 4
                   ·
                    hp 39 11 16
                    hp 40 85 256
                    hk 41 5 4
                  ·
                   hp 34 3 16
                   hp 35 43 128
                   hp 36 1 8
                   hp 37 13 16
                   hp 38 1 2
                   hp 39 11 16
                   hk 40 341 256
                 ·
                  hp 29 7 8
                  hp 30 21 64
                  hp 31 1 1
                  hp 32 23 32
                  hp 33 1 2
                  hp 34 3 16
                  hk 35 171 128
                ·
                 hp 27 7 8
                 hf 28
                 ·
                  hp 29 7 8
                  hp 30 21 64
                  hk 31 3 2
                 ·
                  hp 29 7 8
                  hp 30 21 64
                  hk 31 3 2
              ·
               hf 24
               ·
                hp 25 11 32
                hf 26
                ·
                 hp 27 7 8
                 hp 28 1 2
                 hp 29 3 8
                 hk 30 85 64
                ·
                 hp 27 7 8
                 hp 28 1 2
                 hp 29 3 8
                 hk 30 85 64
               ·
                hp 25 11 32
                hf 26
                ·
                 hp 27 7 8
                 hp 28 1 2
                 hp 29 7 8
                 hk 30 85 64
                ·
                 hp 27 7 8
                 hp 28 1 2
                 hp 29 7 8
                 hk 30 85 64
             ·
              hp 19 1 1
              hp 20 5 16
              hp 21 1 1
              hp 22 5 8
              hp 23 1 2
              hf 24
              ·
               hk 25 43 32
              ·
               hk 25 43 32
            ·
             hp 17 1 1
             hf 18
             ·
              hp 19 1 1
              hp 20 5 16
              hk 21 3 2
             ·
              hp 19 1 1
              hp 20 5 16
              hk 21 3 2
          ·
           hf 14
           ·
            hp 15 3 8
            hf 16
            ·
             hp 17 1 1
             hp 18 1 2
             hp 19 1 2
             hk 20 21 16
            ·
             hp 17 1 1
             hp 18 1 2
             hp 19 1 2
             hk 20 21 16
           ·
            hp 15 3 8
            hf 16
            ·
             hp 17 1 1
             hp 18 1 2
             hp 19 1 1
             hk 20 21 16
            ·
             hp 17 1 1
             hp 18 1 2
             hp 19 1 1
             hk 20 21 16
         ·
          hp 12 1 2
          hf 13
          ·
           hf 14
           ·
            hp 15 3 8
            hp 16 1 2
            hp 17 1 1
            hp 18 1 1
            hp 19 1 2
            hp 20 5 16
            hp 21 1 4
            hp 22 5 8
            hp 23 1 2
            hp 24 1 4
            hp 25 11 32
            hp 26 7 8
            hp 27 7 8
            hp 28 1 1
            hp 29 3 4
            hp 30 53 64
            hp 31 13 16
            hp 32 23 32
            hp 33 1 8
            hp 34 1 4
            hp 35 11 128
            hp 36 11 32
            hp 37 5 16
            hp 38 5 8
            hp 39 21 32
            hk 40 341 256
           ·
            hp 15 3 8
            hp 16 1 2
            hp 17 1 1
            hp 18 1 1
            hp 19 1 1
            hp 20 5 16
            hk 21 5 4
          ·
           hf 14
           ·
            hp 15 3 8
            hp 16 1 2
            hp 17 1 1
            hk 18 3 2
           ·
            hp 15 3 8
            hp 16 1 2
            hp 17 1 1
            hk 18 3 2
        ·
         hp 10 1 4
         hf 11
         ·
          hp 12 1 2
          hf 13
          ·
           hp 14 1 2
           hp 15 3 8
           hp 16 1 1
           hp 17 1 1
           hf 18
           ·
            hp 19 3 4
            hp 20 5 16
            hp 21 1 2
            hp 22 5 8
            hf 23
            ·
             hp 24 1 8
             hp 25 11 32
             hp 26 1 2
             hp 27 7 8
             hp 28 1 2
             hp 29 13 16
             hp 30 21 64
             hk 31 9 8
            ·
             hp 24 1 8
             hp 25 11 32
             hp 26 1 2
             hp 27 7 8
             hp 28 1 1
             hp 29 13 16
             hk 30 85 64
           ·
            hp 19 3 4
            hp 20 5 16
            hp 21 1 2
            hp 22 5 8
            hp 23 1 2
            hp 24 1 8
            hk 25 43 32
          ·
           hp 14 1 2
           hp 15 3 8
           hp 16 1 1
           hp 17 1 1
           hp 18 1 2
           hp 19 3 4
           hk 20 21 16
         ·
          hp 12 1 2
          hf 13
          ·
           hp 14 1 2
           hp 15 3 8
           hk 16 3 2
          ·
           hp 14 1 2
           hp 15 3 8
           hk 16 3 2
       ·
        hf 9
        ·
         hp 10 1 4
         hf 11
         ·
          hp 12 1 2
          hp 13 1 2
          hf 14
          ·
           hk 15 11 8
          ·
           hk 15 11 8
         ·
          hp 12 1 2
          hp 13 1 2
          hf 14
          ·
           hk 15 11 8
          ·
           hk 15 11 8
        ·
         hp 10 1 4
         hf 11
         ·
          hp 12 1 2
          hp 13 1 2
          hp 14 1 2
          hk 15 11 8
         ·
          hp 12 1 2
          hp 13 1 2
          hp 14 1 2
          hk 15 11 8
      ·
       hp 7 1 1
       hf 8
       ·
        hf 9
        ·
         hp 10 1 4
         hp 11 1 2
         hp 12 1 2
         hp 13 1 1
         hf 14
         ·
          hp 15 3 8
          hp 16 1 4
          hp 17 1 1
          hp 18 1 2
          hp 19 1 2
          hp 20 5 16
          hp 21 3 8
          hp 22 5 8
          hp 23 1 1
          hp 24 1 4
          hp 25 27 32
          hp 26 13 16
          hp 27 7 8
          hp 28 5 8
          hp 29 3 4
          hp 30 5 64
          hp 31 27 32
          hp 32 7 32
          hp 33 3 8
          hp 34 1 4
          hp 35 107 128
          hp 36 21 64
          hk 37 21 16
         ·
          hp 15 3 8
          hp 16 1 4
          hp 17 1 1
          hp 18 1 2
          hp 19 1 1
          hp 20 5 16
          hk 21 11 8
        ·
         hp 10 1 4
         hp 11 1 2
         hp 12 1 2
         hp 13 1 1
         hp 14 1 2
         hp 15 3 8
         hk 16 5 4
       ·
        hf 9
        ·
         hp 10 1 4
         hp 11 1 2
         hp 12 1 2
         hk 13 3 2
        ·
         hp 10 1 4
         hp 11 1 2
         hp 12 1 2
         hk 13 3 2
     ·
      hp 5 1 2
      hf 6
      ·
       hp 7 1 1
       hf 8
       ·
        hp 9 1 2
        hp 10 1 4
        hp 11 1 1
        hp 12 1 2
        hf 13
        ·
         hp 14 1 4
         hp 15 3 8
         hp 16 1 2
         hp 17 1 1
         hf 18
         ·
          hp 19 7 8
          hp 20 5 16
          hp 21 1 1
          hp 22 5 8
          hp 23 1 2
          hp 24 1 16
          hp 25 11 32
          hp 26 1 8
          hp 27 7 8
          hp 28 1 4
          hp 29 27 32
          hp 30 53 64
          hk 31 11 8
         ·
          hp 19 7 8
          hp 20 5 16
          hp 21 1 1
          hp 22 5 8
          hp 23 1 1
          hp 24 1 16
          hk 25 43 32
        ·
         hp 14 1 4
         hp 15 3 8
         hp 16 1 2
         hp 17 1 1
         hp 18 1 2
         hp 19 7 8
         hk 20 21 16
       ·
        hp 9 1 2
        hp 10 1 4
        hp 11 1 1
        hp 12 1 2
        hp 13 1 2
        hp 14 1 4
        hk 15 11 8
      ·
       hp 7 1 1
       hf 8
       ·
        hp 9 1 2
        hp 10 1 4
        hk 11 3 2
       ·
        hp 9 1 2
        hp 10 1 4
        hk 11 3 2
    ·
     hf 4
     ·
      hp 5 1 2
      hf 6
      ·
       hp 7 1 1
       hp 8 1 2
       hf 9
       ·
        hk 10 5 4
       ·
        hk 10 5 4
      ·
       hp 7 1 1
       hp 8 1 2
       hf 9
       ·
        hk 10 5 4
       ·
        hk 10 5 4
     ·
      hp 5 1 2
      hf 6
      ·
       hp 7 1 1
       hp 8 1 2
       hp 9 1 2
       hk 10 5 4
      ·
       hp 7 1 1
       hp 8 1 2
       hp 9 1 2
       hk 10 5 4
   ·
    hf 3
    ·
     hf 4
     ·
      hp 5 1 2
      hf 6
      ·
       hk 7 3 2
      ·
       hk 7 3 2
     ·
      hp 5 1 2
      hf 6
      ·
       hk 7 3 2
      ·
       hk 7 3 2
    ·
     hf 4
     ·
      hp 5 1 2
      hf 6
      ·
       hk 7 3 2
      ·
       hk 7 3 2
     ·
      hp 5 1 2
      hf 6
      ·
       hk 7 3 2
      ·
       hk 7 3 2
  ·
   hf 2
   ·
    hf 3
    ·
     hf 4
     ·
      hp 5 1 2
      hp 6 1 2
      hp 7 1 1
      hp 8 1 1
      hf 9
      ·
       hp 10 1 4
       hp 11 1 4
       hp 12 1 2
       hp 13 1 2
       hf 14
       ·
        hp 15 3 8
        hp 16 3 8
        hp 17 1 1
        hp 18 1 1
        hp 19 1 2
        hp 20 13 16
        hp 21 5 16
        hp 22 5 8
        hp 23 5 8
        hp 24 1 4
        hp 25 3 32
        hp 26 27 32
        hp 27 3 8
        hp 28 7 8
        hp 29 3 4
        hp 30 53 64
        hp 31 53 64
        hk 32 39 32
       ·
        hp 15 3 8
        hp 16 3 8
        hp 17 1 1
        hp 18 1 1
        hp 19 1 1
        hp 20 13 16
        hk 21 21 16
      ·
       hp 10 1 4
       hp 11 1 4
       hp 12 1 2
       hp 13 1 2
       hp 14 1 2
       hp 15 3 8
       hk 16 11 8
     ·
      hp 5 1 2
      hp 6 1 2
      hp 7 1 1
      hp 8 1 1
      hp 9 1 2
      hp 10 1 4
      hk 11 5 4
    ·
     hf 4
     ·
      hp 5 1 2
      hp 6 1 2
      hp 7 1 1
      hk 8 3 2
     ·
      hp 5 1 2
      hp 6 1 2
      hp 7 1 1
      hk 8 3 2
   ·
    hf 3
    ·
     hf 4
     ·
      hp 5 1 2
      hp 6 1 2
      hk 7 3 2
     ·
      hp 5 1 2
      hp 6 1 2
      hk 7 3 2
    ·
     hf 4
     ·
      hp 5 1 2
      hp 6 1 2
      hk 7 3 2
     ·
      hp 5 1 2
      hp 6 1 2
      hk 7 3 2

elab "gp" n:num p:num q:num : tactic => do
  let nn := n.getNat; let pp := p.getNat; let qq := q.getNat
  let rwstr ← if nn ≥ 7 then pure s!"rw [show prev q 5 {nn} = q {nn-5} from rfl, h{nn-5}, show prev q 7 {nn} = q {nn-7} from rfl, h{nn-7}]"
    else if nn ≥ 5 then pure s!"rw [show prev q 5 {nn} = q {nn-5} from rfl, h{nn-5}, show prev q 7 {nn} = (0:ℝ) from rfl]"
    else pure s!"rw [show prev q 5 {nn} = (0:ℝ) from rfl, show prev q 7 {nn} = (0:ℝ) from rfl]"
  runJ s!"(have hS : (1 / 5 : ℝ) * prev q 5 {nn} + prev q 7 {nn} = (({pp}:ℝ)/({qq}:ℝ)) := (by {rwstr}; norm_num); have h{nn} : q {nn} = 1 - (({pp}:ℝ)/({qq}:ℝ)) := step_pos (hqnn {nn}) (hrec {nn}) hS (by norm_num))"

elab "gk" n:num p:num q:num : tactic => do
  let nn := n.getNat; let pp := p.getNat; let qq := q.getNat
  let rwstr ← if nn ≥ 7 then pure s!"rw [show prev q 5 {nn} = q {nn-5} from rfl, h{nn-5}, show prev q 7 {nn} = q {nn-7} from rfl, h{nn-7}]"
    else if nn ≥ 5 then pure s!"rw [show prev q 5 {nn} = q {nn-5} from rfl, h{nn-5}, show prev q 7 {nn} = (0:ℝ) from rfl]"
    else pure s!"rw [show prev q 5 {nn} = (0:ℝ) from rfl, show prev q 7 {nn} = (0:ℝ) from rfl]"
  runJ s!"(have hS : (1 / 5 : ℝ) * prev q 5 {nn} + prev q 7 {nn} = (({pp}:ℝ)/({qq}:ℝ)) := (by {rwstr}; norm_num); exact step_kill (hqnn {nn}) (hrec {nn}) hS (by norm_num))"

elab "gf" n:num : tactic => do
  let nn := n.getNat
  let rwstr ← if nn ≥ 7 then pure s!"rw [show prev q 5 {nn} = q {nn-5} from rfl, h{nn-5}, show prev q 7 {nn} = q {nn-7} from rfl, h{nn-7}]"
    else if nn ≥ 5 then pure s!"rw [show prev q 5 {nn} = q {nn-5} from rfl, h{nn-5}, show prev q 7 {nn} = (0:ℝ) from rfl]"
    else pure s!"rw [show prev q 5 {nn} = (0:ℝ) from rfl, show prev q 7 {nn} = (0:ℝ) from rfl]"
  runJ s!"(have hS : (1 / 5 : ℝ) * prev q 5 {nn} + prev q 7 {nn} = 0 := (by {rwstr}; norm_num); rcases free_split (hrec {nn}) hS with h{nn} | h{nn})"

theorem no_k5_at_fifth (Q : Polynomial ℝ) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hQ0 : Q.coeff 0 = 1)
    (hR : ∀ i, ((X ^ 7 + C (1 / 5 : ℝ) * X ^ 5 + C 1) * Q).coeff i = 0 ∨
      ((X ^ 7 + C (1 / 5 : ℝ) * X ^ 5 + C 1) * Q).coeff i = 1) : False := by
  let q : ℕ → ℝ := fun n => Q.coeff n
  have hqnn : ∀ n, 0 ≤ q n := hQnn
  have h0 : q 0 = 1 := hQ0
  have hrec : ∀ n, q n + ((1 / 5 : ℝ) * prev q 5 n + prev q 7 n) = 0 ∨
      q n + ((1 / 5 : ℝ) * prev q 5 n + prev q 7 n) = 1 := by
    intro n; have h := hR n; rw [coeff_5 Q (1 / 5 : ℝ) n] at h
    simpa [q, add_assoc, add_left_comm, add_comm] using h
  gf 1
  ·
   gf 2
   ·
    gf 3
    ·
     gf 4
     ·
      gp 5 1 5
      gf 6
      ·
       gp 7 1 1
       gf 8
       ·
        gf 9
        ·
         gp 10 4 25
         gf 11
         ·
          gp 12 4 5
          gf 13
          ·
           gf 14
           ·
            gp 15 21 125
            gf 16
            ·
             gp 17 22 25
             gf 18
             ·
              gp 19 1 5
              gp 20 104 625
              gf 21
              ·
               gp 22 107 125
               gf 23
               ·
                gp 24 7 25
                gp 25 521 3125
                gp 26 4 5
                gp 27 539 625
                gf 28
                ·
                 gp 29 36 125
                 gp 30 2604 15625
                 gp 31 19 25
                 gp 32 538 625
                 gp 33 1 5
                 gp 34 7 25
                 gp 35 13021 78125
                 gp 36 19 25
                 gp 37 13456 15625
                 gp 38 2 5
                 gp 39 177 625
                 gp 40 377604 390625
                 gp 41 96 125
                 gp 42 67273 78125
                 gp 43 9 25
                 gp 44 4409 15625
                 gp 45 1184896 1953125
                 gp 46 477 625
                 gp 47 23873 390625
                 gp 48 9 25
                 gp 49 22068 78125
                 gp 50 7018229 9765625
                 gp 51 11956 15625
                 gp 52 1134981 1953125
                 gp 53 228 625
                 gk 54 422809 390625
                ·
                 gp 29 36 125
                 gp 30 2604 15625
                 gp 31 19 25
                 gp 32 538 625
                 gp 33 2 5
                 gp 34 7 25
                 gk 35 91146 78125
               ·
                gp 24 7 25
                gp 25 521 3125
                gp 26 4 5
                gp 27 539 625
                gp 28 1 5
                gp 29 36 125
                gk 30 18229 15625
              ·
               gp 22 107 125
               gf 23
               ·
                gp 24 7 25
                gp 25 521 3125
                gp 26 1 1
                gp 27 539 625
                gp 28 1 1
                gp 29 36 125
                gp 30 2604 15625
                gp 31 18 25
                gp 32 538 625
                gf 33
                ·
                 gp 34 7 25
                 gp 35 13021 78125
                 gp 36 96 125
                 gp 37 13456 15625
                 gp 38 7 25
                 gp 39 177 625
                 gp 40 65104 390625
                 gp 41 479 625
                 gp 42 67273 78125
                 gp 43 47 125
                 gp 44 4409 15625
                 gp 45 1731771 1953125
                 gp 46 2386 3125
                 gp 47 336373 390625
                 gp 48 224 625
                 gp 49 22068 78125
                 gp 50 6315104 9765625
                 gp 51 2391 3125
                 gp 52 275606 1953125
                 gp 53 228 625
                 gp 54 110309 390625
                 gp 55 34778646 48828125
                 gp 56 59727 78125
                 gp 57 1025608 1953125
                 gp 58 1131 3125
                 gk 59 391567 390625
                ·
                 gp 34 7 25
                 gp 35 13021 78125
                 gp 36 96 125
                 gp 37 13456 15625
                 gp 38 12 25
                 gp 39 177 625
                 gk 40 455729 390625
               ·
                gp 24 7 25
                gp 25 521 3125
                gp 26 1 1
                gp 27 539 625
                gk 28 6 5
             ·
              gp 19 1 5
              gp 20 104 625
              gf 21
              ·
               gp 22 107 125
               gp 23 1 5
               gp 24 7 25
               gk 25 3646 3125
              ·
               gp 22 107 125
               gp 23 1 5
               gp 24 7 25
               gk 25 3646 3125
            ·
             gp 17 22 25
             gf 18
             ·
              gp 19 1 5
              gp 20 104 625
              gp 21 1 5
              gp 22 107 125
              gp 23 1 1
              gp 24 7 25
              gp 25 521 3125
              gp 26 24 25
              gp 27 539 625
              gp 28 4 5
              gp 29 36 125
              gp 30 2604 15625
              gp 31 91 125
              gp 32 538 625
              gp 33 2 25
              gp 34 7 25
              gp 35 28646 78125
              gp 36 479 625
              gp 37 13456 15625
              gp 38 57 125
              gp 39 177 625
              gk 40 408854 390625
             ·
              gp 19 1 5
              gp 20 104 625
              gp 21 1 5
              gp 22 107 125
              gk 23 6 5
           ·
            gp 15 21 125
            gf 16
            ·
             gp 17 22 25
             gf 18
             ·
              gp 19 2 5
              gp 20 104 625
              gp 21 1 1
              gp 22 107 125
              gf 23
              ·
               gp 24 6 25
               gp 25 521 3125
               gp 26 3 5
               gp 27 539 625
               gf 28
               ·
                gp 29 37 125
                gp 30 2604 15625
                gp 31 21 25
                gp 32 538 625
                gp 33 2 5
                gp 34 174 625
                gp 35 13021 78125
                gp 36 92 125
                gp 37 13456 15625
                gp 38 7 25
                gp 39 886 3125
                gp 40 299479 390625
                gp 41 484 625
                gp 42 67273 78125
                gp 43 51 125
                gp 44 4408 15625
                gp 45 1497396 1953125
                gp 46 476 625
                gp 47 101998 390625
                gp 48 43 125
                gp 49 22069 78125
                gp 50 6236979 9765625
                gp 51 11962 15625
                gp 52 744356 1953125
                gp 53 231 625
                gp 54 344683 390625
                gp 55 35559896 48828125
                gp 56 59719 78125
                gp 57 947483 1953125
                gp 58 5633 15625
                gp 59 1254711 1953125
                gp 60 167174479 244140625
                gp 61 64348 390625
                gp 62 18296439 48828125
                gp 63 28398 78125
                gp 64 5726624 9765625
                gp 65 857591146 1220703125
                gp 66 1024691 1953125
                gp 67 107497832 244140625
                gp 68 376004 390625
                gp 69 34570687 48828125
                gp 70 4248033854 6103515625
                gp 71 993487 1953125
                gp 72 499754772 1220703125
                gp 73 188611 390625
                gp 74 150900231 244140625
                gp 75 2997747396 30517578125
                gp 76 19055628 48828125
                gp 77 2576430124 6103515625
                gp 78 1161652 1953125
                gp 79 814188747 1220703125
                gp 80 106431549479 152587890625
                gp 81 123012891 244140625
                gk 82 6209383246 6103515625
               ·
                gp 29 37 125
                gp 30 2604 15625
                gp 31 21 25
                gp 32 538 625
                gp 33 3 5
                gp 34 174 625
                gk 35 91146 78125
              ·
               gp 24 6 25
               gp 25 521 3125
               gp 26 3 5
               gp 27 539 625
               gp 28 1 5
               gp 29 37 125
               gk 30 18229 15625
             ·
              gp 19 2 5
              gp 20 104 625
              gp 21 1 1
              gp 22 107 125
              gp 23 1 5
              gp 24 6 25
              gk 25 3646 3125
            ·
             gp 17 22 25
             gf 18
             ·
              gp 19 2 5
              gp 20 104 625
              gk 21 6 5
             ·
              gp 19 2 5
              gp 20 104 625
              gk 21 6 5
          ·
           gf 14
           ·
            gp 15 21 125
            gf 16
            ·
             gp 17 22 25
             gp 18 1 5
             gp 19 1 5
             gk 20 729 625
            ·
             gp 17 22 25
             gp 18 1 5
             gp 19 1 5
             gk 20 729 625
           ·
            gp 15 21 125
            gf 16
            ·
             gp 17 22 25
             gp 18 1 5
             gp 19 2 5
             gk 20 729 625
            ·
             gp 17 22 25
             gp 18 1 5
             gp 19 2 5
             gk 20 729 625
         ·
          gp 12 4 5
          gf 13
          ·
           gf 14
           ·
            gp 15 21 125
            gp 16 1 5
            gp 17 22 25
            gp 18 1 1
            gp 19 1 5
            gp 20 104 625
            gp 21 4 25
            gp 22 107 125
            gp 23 4 5
            gp 24 7 25
            gp 25 521 3125
            gp 26 121 125
            gp 27 539 625
            gp 28 22 25
            gp 29 36 125
            gp 30 5729 15625
            gp 31 454 625
            gp 32 538 625
            gp 33 7 125
            gp 34 7 25
            gp 35 19271 78125
            gp 36 2396 3125
            gp 37 10331 15625
            gp 38 289 625
            gp 39 177 625
            gk 40 427604 390625
           ·
            gp 15 21 125
            gp 16 1 5
            gp 17 22 25
            gp 18 1 1
            gp 19 2 5
            gp 20 104 625
            gk 21 29 25
          ·
           gf 14
           ·
            gp 15 21 125
            gp 16 1 5
            gp 17 22 25
            gk 18 6 5
           ·
            gp 15 21 125
            gp 16 1 5
            gp 17 22 25
            gk 18 6 5
        ·
         gp 10 4 25
         gf 11
         ·
          gp 12 4 5
          gf 13
          ·
           gp 14 1 5
           gp 15 21 125
           gp 16 1 1
           gp 17 22 25
           gf 18
           ·
            gp 19 9 25
            gp 20 104 625
            gp 21 4 5
            gp 22 107 125
            gf 23
            ·
             gp 24 31 125
             gp 25 521 3125
             gp 26 17 25
             gp 27 539 625
             gp 28 1 5
             gp 29 184 625
             gp 30 2604 15625
             gp 31 102 125
             gp 32 538 625
             gp 33 12 25
             gp 34 871 3125
             gp 35 75521 78125
             gp 36 464 625
             gp 37 13456 15625
             gp 38 36 125
             gp 39 4429 15625
             gp 40 205729 390625
             gp 41 483 625
             gp 42 4773 78125
             gp 43 2 5
             gp 44 22041 78125
             gp 45 1575521 1953125
             gp 46 11906 15625
             gp 47 258248 390625
             gp 48 217 625
             gk 49 422844 390625
            ·
             gp 24 31 125
             gp 25 521 3125
             gp 26 17 25
             gp 27 539 625
             gp 28 2 5
             gp 29 184 625
             gk 30 18229 15625
           ·
            gp 19 9 25
            gp 20 104 625
            gp 21 4 5
            gp 22 107 125
            gp 23 1 5
            gp 24 31 125
            gk 25 3646 3125
          ·
           gp 14 1 5
           gp 15 21 125
           gp 16 1 1
           gp 17 22 25
           gp 18 1 5
           gp 19 9 25
           gk 20 729 625
         ·
          gp 12 4 5
          gf 13
          ·
           gp 14 1 5
           gp 15 21 125
           gk 16 6 5
          ·
           gp 14 1 5
           gp 15 21 125
           gk 16 6 5
       ·
        gf 9
        ·
         gp 10 4 25
         gf 11
         ·
          gp 12 4 5
          gp 13 1 5
          gf 14
          ·
           gk 15 146 125
          ·
           gk 15 146 125
         ·
          gp 12 4 5
          gp 13 1 5
          gf 14
          ·
           gk 15 146 125
          ·
           gk 15 146 125
        ·
         gp 10 4 25
         gf 11
         ·
          gp 12 4 5
          gp 13 1 5
          gp 14 1 5
          gk 15 146 125
         ·
          gp 12 4 5
          gp 13 1 5
          gp 14 1 5
          gk 15 146 125
      ·
       gp 7 1 1
       gf 8
       ·
        gf 9
        ·
         gp 10 4 25
         gp 11 1 5
         gp 12 4 5
         gp 13 1 1
         gf 14
         ·
          gp 15 21 125
          gp 16 4 25
          gp 17 22 25
          gp 18 4 5
          gp 19 1 5
          gp 20 104 625
          gp 21 21 125
          gp 22 107 125
          gp 23 22 25
          gp 24 7 25
          gp 25 1146 3125
          gp 26 604 625
          gp 27 539 625
          gp 28 107 125
          gp 29 36 125
          gp 30 3854 15625
          gp 31 2271 3125
          gp 32 413 625
          gp 33 39 625
          gp 34 7 25
          gp 35 23021 78125
          gp 36 11979 15625
          gp 37 12831 15625
          gp 38 288 625
          gp 39 302 625
          gk 40 421354 390625
         ·
          gp 15 21 125
          gp 16 4 25
          gp 17 22 25
          gp 18 4 5
          gp 19 2 5
          gp 20 104 625
          gk 21 146 125
        ·
         gp 10 4 25
         gp 11 1 5
         gp 12 4 5
         gp 13 1 1
         gp 14 1 5
         gp 15 21 125
         gk 16 29 25
       ·
        gf 9
        ·
         gp 10 4 25
         gp 11 1 5
         gp 12 4 5
         gk 13 6 5
        ·
         gp 10 4 25
         gp 11 1 5
         gp 12 4 5
         gk 13 6 5
     ·
      gp 5 1 5
      gf 6
      ·
       gp 7 1 1
       gf 8
       ·
        gp 9 1 5
        gp 10 4 25
        gp 11 1 1
        gp 12 4 5
        gf 13
        ·
         gp 14 4 25
         gp 15 21 125
         gp 16 4 5
         gp 17 22 25
         gf 18
         ·
          gp 19 46 125
          gp 20 104 625
          gp 21 22 25
          gp 22 107 125
          gp 23 1 5
          gp 24 154 625
          gp 25 521 3125
          gp 26 82 125
          gp 27 539 625
          gp 28 7 25
          gp 29 921 3125
          gp 30 15104 15625
          gp 31 514 625
          gp 32 538 625
          gp 33 61 125
          gp 34 4354 15625
          gp 35 56771 78125
          gp 36 463 625
          gp 37 956 15625
          gp 38 7 25
          gp 39 22146 78125
          gp 40 221354 390625
          gp 41 12081 15625
          gp 42 36023 78125
          gp 43 252 625
          gk 44 422704 390625
         ·
          gp 19 46 125
          gp 20 104 625
          gp 21 22 25
          gp 22 107 125
          gp 23 2 5
          gp 24 154 625
          gk 25 3646 3125
        ·
         gp 14 4 25
         gp 15 21 125
         gp 16 4 5
         gp 17 22 25
         gp 18 1 5
         gp 19 46 125
         gk 20 729 625
       ·
        gp 9 1 5
        gp 10 4 25
        gp 11 1 1
        gp 12 4 5
        gp 13 1 5
        gp 14 4 25
        gk 15 146 125
      ·
       gp 7 1 1
       gf 8
       ·
        gp 9 1 5
        gp 10 4 25
        gk 11 6 5
       ·
        gp 9 1 5
        gp 10 4 25
        gk 11 6 5
    ·
     gf 4
     ·
      gp 5 1 5
      gf 6
      ·
       gp 7 1 1
       gp 8 1 5
       gf 9
       ·
        gk 10 29 25
       ·
        gk 10 29 25
      ·
       gp 7 1 1
       gp 8 1 5
       gf 9
       ·
        gk 10 29 25
       ·
        gk 10 29 25
     ·
      gp 5 1 5
      gf 6
      ·
       gp 7 1 1
       gp 8 1 5
       gp 9 1 5
       gk 10 29 25
      ·
       gp 7 1 1
       gp 8 1 5
       gp 9 1 5
       gk 10 29 25
   ·
    gf 3
    ·
     gf 4
     ·
      gp 5 1 5
      gf 6
      ·
       gk 7 6 5
      ·
       gk 7 6 5
     ·
      gp 5 1 5
      gf 6
      ·
       gk 7 6 5
      ·
       gk 7 6 5
    ·
     gf 4
     ·
      gp 5 1 5
      gf 6
      ·
       gk 7 6 5
      ·
       gk 7 6 5
     ·
      gp 5 1 5
      gf 6
      ·
       gk 7 6 5
      ·
       gk 7 6 5
  ·
   gf 2
   ·
    gf 3
    ·
     gf 4
     ·
      gp 5 1 5
      gp 6 1 5
      gp 7 1 1
      gp 8 1 1
      gf 9
      ·
       gp 10 4 25
       gp 11 4 25
       gp 12 4 5
       gp 13 4 5
       gf 14
       ·
        gp 15 21 125
        gp 16 21 125
        gp 17 22 25
        gp 18 22 25
        gp 19 1 5
        gp 20 229 625
        gp 21 104 625
        gp 22 107 125
        gp 23 107 125
        gp 24 7 25
        gp 25 771 3125
        gp 26 3021 3125
        gp 27 414 625
        gp 28 539 625
        gp 29 36 125
        gp 30 4604 15625
        gp 31 11354 15625
        gp 32 513 625
        gp 33 38 625
        gp 34 12 25
        gp 35 21771 78125
        gp 36 59896 78125
        gp 37 11581 15625
        gp 38 7206 15625
        gp 39 177 625
        gk 40 423229 390625
       ·
        gp 15 21 125
        gp 16 21 125
        gp 17 22 25
        gp 18 22 25
        gp 19 2 5
        gp 20 229 625
        gk 21 729 625
      ·
       gp 10 4 25
       gp 11 4 25
       gp 12 4 5
       gp 13 4 5
       gp 14 1 5
       gp 15 21 125
       gk 16 146 125
     ·
      gp 5 1 5
      gp 6 1 5
      gp 7 1 1
      gp 8 1 1
      gp 9 1 5
      gp 10 4 25
      gk 11 29 25
    ·
     gf 4
     ·
      gp 5 1 5
      gp 6 1 5
      gp 7 1 1
      gk 8 6 5
     ·
      gp 5 1 5
      gp 6 1 5
      gp 7 1 1
      gk 8 6 5
   ·
    gf 3
    ·
     gf 4
     ·
      gp 5 1 5
      gp 6 1 5
      gk 7 6 5
     ·
      gp 5 1 5
      gp 6 1 5
      gk 7 6 5
    ·
     gf 4
     ·
      gp 5 1 5
      gp 6 1 5
      gk 7 6 5
     ·
      gp 5 1 5
      gp 6 1 5
      gk 7 6 5

elab "jp" n:num p:num q:num : tactic => do
  let nn := n.getNat; let pp := p.getNat; let qq := q.getNat
  let rwstr ← if nn ≥ 7 then pure s!"rw [show prev q 5 {nn} = q {nn-5} from rfl, h{nn-5}, show prev q 7 {nn} = q {nn-7} from rfl, h{nn-7}]"
    else if nn ≥ 5 then pure s!"rw [show prev q 5 {nn} = q {nn-5} from rfl, h{nn-5}, show prev q 7 {nn} = (0:ℝ) from rfl]"
    else pure s!"rw [show prev q 5 {nn} = (0:ℝ) from rfl, show prev q 7 {nn} = (0:ℝ) from rfl]"
  runJ s!"(have hS : (1 / 4 : ℝ) * prev q 5 {nn} + prev q 7 {nn} = (({pp}:ℝ)/({qq}:ℝ)) := (by {rwstr}; norm_num); have h{nn} : q {nn} = 1 - (({pp}:ℝ)/({qq}:ℝ)) := step_pos (hqnn {nn}) (hrec {nn}) hS (by norm_num))"

elab "jk" n:num p:num q:num : tactic => do
  let nn := n.getNat; let pp := p.getNat; let qq := q.getNat
  let rwstr ← if nn ≥ 7 then pure s!"rw [show prev q 5 {nn} = q {nn-5} from rfl, h{nn-5}, show prev q 7 {nn} = q {nn-7} from rfl, h{nn-7}]"
    else if nn ≥ 5 then pure s!"rw [show prev q 5 {nn} = q {nn-5} from rfl, h{nn-5}, show prev q 7 {nn} = (0:ℝ) from rfl]"
    else pure s!"rw [show prev q 5 {nn} = (0:ℝ) from rfl, show prev q 7 {nn} = (0:ℝ) from rfl]"
  runJ s!"(have hS : (1 / 4 : ℝ) * prev q 5 {nn} + prev q 7 {nn} = (({pp}:ℝ)/({qq}:ℝ)) := (by {rwstr}; norm_num); exact step_kill (hqnn {nn}) (hrec {nn}) hS (by norm_num))"

elab "jf" n:num : tactic => do
  let nn := n.getNat
  let rwstr ← if nn ≥ 7 then pure s!"rw [show prev q 5 {nn} = q {nn-5} from rfl, h{nn-5}, show prev q 7 {nn} = q {nn-7} from rfl, h{nn-7}]"
    else if nn ≥ 5 then pure s!"rw [show prev q 5 {nn} = q {nn-5} from rfl, h{nn-5}, show prev q 7 {nn} = (0:ℝ) from rfl]"
    else pure s!"rw [show prev q 5 {nn} = (0:ℝ) from rfl, show prev q 7 {nn} = (0:ℝ) from rfl]"
  runJ s!"(have hS : (1 / 4 : ℝ) * prev q 5 {nn} + prev q 7 {nn} = 0 := (by {rwstr}; norm_num); rcases free_split (hrec {nn}) hS with h{nn} | h{nn})"

theorem no_k5_at_quarter (Q : Polynomial ℝ) (hQnn : ∀ i, 0 ≤ Q.coeff i)
    (hQ0 : Q.coeff 0 = 1)
    (hR : ∀ i, ((X ^ 7 + C (1 / 4 : ℝ) * X ^ 5 + C 1) * Q).coeff i = 0 ∨
      ((X ^ 7 + C (1 / 4 : ℝ) * X ^ 5 + C 1) * Q).coeff i = 1) : False := by
  let q : ℕ → ℝ := fun n => Q.coeff n
  have hqnn : ∀ n, 0 ≤ q n := hQnn
  have h0 : q 0 = 1 := hQ0
  have hrec : ∀ n, q n + ((1 / 4 : ℝ) * prev q 5 n + prev q 7 n) = 0 ∨
      q n + ((1 / 4 : ℝ) * prev q 5 n + prev q 7 n) = 1 := by
    intro n; have h := hR n; rw [coeff_5 Q (1 / 4 : ℝ) n] at h
    simpa [q, add_assoc, add_left_comm, add_comm] using h
  jf 1
  ·
   jf 2
   ·
    jf 3
    ·
     jf 4
     ·
      jp 5 1 4
      jf 6
      ·
       jp 7 1 1
       jf 8
       ·
        jf 9
        ·
         jp 10 3 16
         jf 11
         ·
          jp 12 3 4
          jf 13
          ·
           jf 14
           ·
            jp 15 13 64
            jf 16
            ·
             jp 17 7 8
             jf 18
             ·
              jp 19 1 4
              jp 20 51 256
              jf 21
              ·
               jp 22 53 64
               jf 23
               ·
                jp 24 5 16
                jp 25 205 1024
                jp 26 3 4
                jp 27 27 32
                jf 28
                ·
                 jp 29 11 32
                 jp 30 819 4096
                 jp 31 3 4
                 jp 32 859 1024
                 jp 33 1 4
                 jp 34 41 128
                 jp 35 3277 16384
                 jp 36 23 32
                 jp 37 1721 2048
                 jp 38 7 16
                 jp 39 339 1024
                 jp 40 62259 65536
                 jp 41 3 4
                 jp 42 13761 16384
                 jp 43 27 64
                 jp 44 1339 4096
                 jp 45 150733 262144
                 jp 46 749 1024
                 jp 47 1475 16384
                 jp 48 101 256
                 jp 49 1345 4096
                 jp 50 717619 1048576
                 jp 51 379 512
                 jp 52 171047 262144
                 jp 53 215 512
                 jk 54 4415 4096
                ·
                 jp 29 11 32
                 jp 30 819 4096
                 jp 31 3 4
                 jp 32 859 1024
                 jp 33 1 2
                 jp 34 41 128
                 jk 35 19661 16384
               ·
                jp 24 5 16
                jp 25 205 1024
                jp 26 3 4
                jp 27 27 32
                jp 28 1 4
                jp 29 11 32
                jk 30 4915 4096
              ·
               jp 22 53 64
               jf 23
               ·
                jp 24 5 16
                jp 25 205 1024
                jp 26 1 1
                jp 27 27 32
                jp 28 1 1
                jp 29 11 32
                jp 30 819 4096
                jp 31 11 16
                jp 32 859 1024
                jf 33
                ·
                 jp 34 41 128
                 jp 35 3277 16384
                 jp 36 47 64
                 jp 37 1721 2048
                 jp 38 5 16
                 jp 39 339 1024
                 jp 40 13107 65536
                 jp 41 191 256
                 jp 42 13761 16384
                 jp 43 7 16
                 jp 44 1339 4096
                 jp 45 232653 262144
                 jp 46 375 512
                 jp 47 13763 16384
                 jp 48 101 256
                 jp 49 1345 4096
                 jp 50 619315 1048576
                 jp 51 3031 4096
                 jp 52 39975 262144
                 jp 53 429 1024
                 jp 54 1343 4096
                 jp 55 2968781 4194304
                 jp 56 12069 16384
                 jp 57 325715 524288
                 jp 58 415 1024
                 jk 59 266217 262144
                ·
                 jp 34 41 128
                 jp 35 3277 16384
                 jp 36 47 64
                 jp 37 1721 2048
                 jp 38 9 16
                 jp 39 339 1024
                 jk 40 78643 65536
               ·
                jp 24 5 16
                jp 25 205 1024
                jp 26 1 1
                jp 27 27 32
                jk 28 5 4
             ·
              jp 19 1 4
              jp 20 51 256
              jf 21
              ·
               jp 22 53 64
               jp 23 1 4
               jp 24 5 16
               jk 25 1229 1024
              ·
               jp 22 53 64
               jp 23 1 4
               jp 24 5 16
               jk 25 1229 1024
            ·
             jp 17 7 8
             jf 18
             ·
              jp 19 1 4
              jp 20 51 256
              jp 21 1 4
              jp 22 53 64
              jp 23 1 1
              jp 24 5 16
              jp 25 205 1024
              jp 26 15 16
              jp 27 27 32
              jp 28 3 4
              jp 29 11 32
              jp 30 819 4096
              jp 31 45 64
              jp 32 859 1024
              jp 33 1 8
              jp 34 41 128
              jp 35 7373 16384
              jp 36 187 256
              jp 37 1721 2048
              jp 38 33 64
              jp 39 339 1024
              jk 40 66355 65536
             ·
              jp 19 1 4
              jp 20 51 256
              jp 21 1 4
              jp 22 53 64
              jk 23 5 4
           ·
            jp 15 13 64
            jf 16
            ·
             jp 17 7 8
             jf 18
             ·
              jp 19 1 2
              jp 20 51 256
              jp 21 1 1
              jp 22 53 64
              jf 23
              ·
               jp 24 1 4
               jp 25 205 1024
               jp 26 1 2
               jp 27 27 32
               jf 28
               ·
                jp 29 23 64
                jp 30 819 4096
                jp 31 7 8
                jp 32 859 1024
                jp 33 1 2
                jp 34 81 256
                jp 35 3277 16384
                jp 36 43 64
                jp 37 1721 2048
                jp 38 1 4
                jp 39 85 256
                jp 40 45875 65536
                jp 41 49 64
                jp 42 13761 16384
                jp 43 33 64
                jp 44 669 2048
                jp 45 216269 262144
                jp 46 93 128
                jp 47 5571 16384
                jp 48 91 256
                jp 49 5381 16384
                jp 50 553779 1048576
                jp 51 1519 2048
                jp 52 89127 262144
                jp 53 445 1024
                jp 54 54255 65536
                jp 55 3198157 4194304
                jp 56 12061 16384
                jp 57 333907 524288
                jp 58 1637 4096
                jp 59 92149 131072
                jp 60 10482483 16777216
                jp 61 3901 16384
                jp 62 1376909 4194304
                jp 63 3391 8192
                jp 64 28663 65536
                jp 65 46582989 67108864
                jp 66 63889 131072
                jp 67 142377 262144
                jp 68 29767 32768
                jp 69 3407363 4194304
                jp 70 177845043 268435456
                jp 71 362167 524288
                jp 72 28190963 67108864
                jp 73 8773 16384
                jp 74 8452029 16777216
                jp 75 188927181 1073741824
                jp 76 1111183 4194304
                jp 77 64754157 134217728
                jp 78 223009 524288
                jp 79 2952693 4194304
                jp 80 2879992627 4294967296
                jp 81 2852077 4194304
                jp 82 1023741785 1073741824
                jp 83 3685679 4194304
                jp 84 79396459 134217728
                jp 85 11287284941 17179869184
                jp 86 6308671 16777216
                jp 87 366243677 1073741824
                jp 88 5877533 16777216
                jp 89 159642577 1073741824
                jp 90 14225896243 68719476736
                jp 91 75758359 134217728
                jp 92 8722576831 17179869184
                jp 93 52773863 67108864
                jp 94 3744091835 4294967296
                jp 95 233073986765 274877906944
                jp 96 1031017985 1073741824
                jp 97 31475436423 34359738368
                jp 98 131253739 268435456
                jp 99 4504083907 8589934592
                jp 100 276668576563 1099511627776
                jp 101 148399825 1073741824
                jp 102 47572524069 274877906944
                jp 103 44976389 268435456
                jp 104 3485076315 17179869184
                jp 105 3070428302541 4398046511104
                jp 106 5936534683 8589934592
                jp 107 131268554261 137438953472
                jk 108 574400533 536870912
               ·
                jp 29 23 64
                jp 30 819 4096
                jp 31 7 8
                jp 32 859 1024
                jp 33 3 4
                jp 34 81 256
                jk 35 19661 16384
              ·
               jp 24 1 4
               jp 25 205 1024
               jp 26 1 2
               jp 27 27 32
               jp 28 1 4
               jp 29 23 64
               jk 30 4915 4096
             ·
              jp 19 1 2
              jp 20 51 256
              jp 21 1 1
              jp 22 53 64
              jp 23 1 4
              jp 24 1 4
              jk 25 1229 1024
            ·
             jp 17 7 8
             jf 18
             ·
              jp 19 1 2
              jp 20 51 256
              jk 21 5 4
             ·
              jp 19 1 2
              jp 20 51 256
              jk 21 5 4
          ·
           jf 14
           ·
            jp 15 13 64
            jf 16
            ·
             jp 17 7 8
             jp 18 1 4
             jp 19 1 4
             jk 20 307 256
            ·
             jp 17 7 8
             jp 18 1 4
             jp 19 1 4
             jk 20 307 256
           ·
            jp 15 13 64
            jf 16
            ·
             jp 17 7 8
             jp 18 1 4
             jp 19 1 2
             jk 20 307 256
            ·
             jp 17 7 8
             jp 18 1 4
             jp 19 1 2
             jk 20 307 256
         ·
          jp 12 3 4
          jf 13
          ·
           jf 14
           ·
            jp 15 13 64
            jp 16 1 4
            jp 17 7 8
            jp 18 1 1
            jp 19 1 4
            jp 20 51 256
            jp 21 3 16
            jp 22 53 64
            jp 23 3 4
            jp 24 5 16
            jp 25 205 1024
            jp 26 61 64
            jp 27 27 32
            jp 28 7 8
            jp 29 11 32
            jp 30 1843 4096
            jp 31 179 256
            jp 32 859 1024
            jp 33 5 64
            jp 34 41 128
            jp 35 4301 16384
            jp 36 749 1024
            jp 37 1209 2048
            jp 38 17 32
            jp 39 339 1024
            jk 40 72499 65536
           ·
            jp 15 13 64
            jp 16 1 4
            jp 17 7 8
            jp 18 1 1
            jp 19 1 2
            jp 20 51 256
            jk 21 19 16
          ·
           jf 14
           ·
            jp 15 13 64
            jp 16 1 4
            jp 17 7 8
            jk 18 5 4
           ·
            jp 15 13 64
            jp 16 1 4
            jp 17 7 8
            jk 18 5 4
        ·
         jp 10 3 16
         jf 11
         ·
          jp 12 3 4
          jf 13
          ·
           jp 14 1 4
           jp 15 13 64
           jp 16 1 1
           jp 17 7 8
           jf 18
           ·
            jp 19 7 16
            jp 20 51 256
            jp 21 3 4
            jp 22 53 64
            jf 23
            ·
             jp 24 17 64
             jp 25 205 1024
             jp 26 5 8
             jp 27 27 32
             jp 28 1 4
             jp 29 91 256
             jp 30 819 4096
             jp 31 53 64
             jp 32 859 1024
             jp 33 9 16
             jp 34 325 1024
             jp 35 15565 16384
             jp 36 11 16
             jp 37 1721 2048
             jp 38 9 32
             jp 39 1359 4096
             jp 40 29491 65536
             jp 41 779 1024
             jp 42 1473 16384
             jp 43 63 128
             jp 44 5353 16384
             jp 45 224461 262144
             jp 46 1491 2048
             jp 47 12739 16384
             jp 48 375 1024
             jk 49 70675 65536
            ·
             jp 24 17 64
             jp 25 205 1024
             jp 26 5 8
             jp 27 27 32
             jp 28 1 2
             jp 29 91 256
             jk 30 4915 4096
           ·
            jp 19 7 16
            jp 20 51 256
            jp 21 3 4
            jp 22 53 64
            jp 23 1 4
            jp 24 17 64
            jk 25 1229 1024
          ·
           jp 14 1 4
           jp 15 13 64
           jp 16 1 1
           jp 17 7 8
           jp 18 1 4
           jp 19 7 16
           jk 20 307 256
         ·
          jp 12 3 4
          jf 13
          ·
           jp 14 1 4
           jp 15 13 64
           jk 16 5 4
          ·
           jp 14 1 4
           jp 15 13 64
           jk 16 5 4
       ·
        jf 9
        ·
         jp 10 3 16
         jf 11
         ·
          jp 12 3 4
          jp 13 1 4
          jf 14
          ·
           jk 15 77 64
          ·
           jk 15 77 64
         ·
          jp 12 3 4
          jp 13 1 4
          jf 14
          ·
           jk 15 77 64
          ·
           jk 15 77 64
        ·
         jp 10 3 16
         jf 11
         ·
          jp 12 3 4
          jp 13 1 4
          jp 14 1 4
          jk 15 77 64
         ·
          jp 12 3 4
          jp 13 1 4
          jp 14 1 4
          jk 15 77 64
      ·
       jp 7 1 1
       jf 8
       ·
        jf 9
        ·
         jp 10 3 16
         jp 11 1 4
         jp 12 3 4
         jp 13 1 1
         jf 14
         ·
          jp 15 13 64
          jp 16 3 16
          jp 17 7 8
          jp 18 3 4
          jp 19 1 4
          jp 20 51 256
          jp 21 13 64
          jp 22 53 64
          jp 23 7 8
          jp 24 5 16
          jp 25 461 1024
          jp 26 243 256
          jp 27 27 32
          jp 28 53 64
          jp 29 11 32
          jp 30 1075 4096
          jp 31 717 1024
          jp 32 603 1024
          jp 33 3 32
          jp 34 41 128
          jp 35 5837 16384
          jp 36 2995 4096
          jp 37 1721 2048
          jp 38 539 1024
          jp 39 595 1024
          jk 40 69939 65536
         ·
          jp 15 13 64
          jp 16 3 16
          jp 17 7 8
          jp 18 3 4
          jp 19 1 2
          jp 20 51 256
          jk 21 77 64
        ·
         jp 10 3 16
         jp 11 1 4
         jp 12 3 4
         jp 13 1 1
         jp 14 1 4
         jp 15 13 64
         jk 16 19 16
       ·
        jf 9
        ·
         jp 10 3 16
         jp 11 1 4
         jp 12 3 4
         jk 13 5 4
        ·
         jp 10 3 16
         jp 11 1 4
         jp 12 3 4
         jk 13 5 4
     ·
      jp 5 1 4
      jf 6
      ·
       jp 7 1 1
       jf 8
       ·
        jp 9 1 4
        jp 10 3 16
        jp 11 1 1
        jp 12 3 4
        jf 13
        ·
         jp 14 3 16
         jp 15 13 64
         jp 16 3 4
         jp 17 7 8
         jf 18
         ·
          jp 19 29 64
          jp 20 51 256
          jp 21 7 8
          jp 22 53 64
          jp 23 1 4
          jp 24 67 256
          jp 25 205 1024
          jp 26 37 64
          jp 27 27 32
          jp 28 5 16
          jp 29 365 1024
          jp 30 3891 4096
          jp 31 27 32
          jp 32 859 1024
          jp 33 19 32
          jp 34 1299 4096
          jp 35 11469 16384
          jp 36 699 1024
          jp 37 185 2048
          jp 38 33 128
          jp 39 5437 16384
          jp 40 31539 65536
          jp 41 1561 2048
          jp 42 8641 16384
          jp 43 515 1024
          jk 44 70563 65536
         ·
          jp 19 29 64
          jp 20 51 256
          jp 21 7 8
          jp 22 53 64
          jp 23 1 2
          jp 24 67 256
          jk 25 1229 1024
        ·
         jp 14 3 16
         jp 15 13 64
         jp 16 3 4
         jp 17 7 8
         jp 18 1 4
         jp 19 29 64
         jk 20 307 256
       ·
        jp 9 1 4
        jp 10 3 16
        jp 11 1 1
        jp 12 3 4
        jp 13 1 4
        jp 14 3 16
        jk 15 77 64
      ·
       jp 7 1 1
       jf 8
       ·
        jp 9 1 4
        jp 10 3 16
        jk 11 5 4
       ·
        jp 9 1 4
        jp 10 3 16
        jk 11 5 4
    ·
     jf 4
     ·
      jp 5 1 4
      jf 6
      ·
       jp 7 1 1
       jp 8 1 4
       jf 9
       ·
        jk 10 19 16
       ·
        jk 10 19 16
      ·
       jp 7 1 1
       jp 8 1 4
       jf 9
       ·
        jk 10 19 16
       ·
        jk 10 19 16
     ·
      jp 5 1 4
      jf 6
      ·
       jp 7 1 1
       jp 8 1 4
       jp 9 1 4
       jk 10 19 16
      ·
       jp 7 1 1
       jp 8 1 4
       jp 9 1 4
       jk 10 19 16
   ·
    jf 3
    ·
     jf 4
     ·
      jp 5 1 4
      jf 6
      ·
       jk 7 5 4
      ·
       jk 7 5 4
     ·
      jp 5 1 4
      jf 6
      ·
       jk 7 5 4
      ·
       jk 7 5 4
    ·
     jf 4
     ·
      jp 5 1 4
      jf 6
      ·
       jk 7 5 4
      ·
       jk 7 5 4
     ·
      jp 5 1 4
      jf 6
      ·
       jk 7 5 4
      ·
       jk 7 5 4
  ·
   jf 2
   ·
    jf 3
    ·
     jf 4
     ·
      jp 5 1 4
      jp 6 1 4
      jp 7 1 1
      jp 8 1 1
      jf 9
      ·
       jp 10 3 16
       jp 11 3 16
       jp 12 3 4
       jp 13 3 4
       jf 14
       ·
        jp 15 13 64
        jp 16 13 64
        jp 17 7 8
        jp 18 7 8
        jp 19 1 4
        jp 20 115 256
        jp 21 51 256
        jp 22 53 64
        jp 23 53 64
        jp 24 5 16
        jp 25 269 1024
        jp 26 973 1024
        jp 27 19 32
        jp 28 27 32
        jp 29 11 32
        jp 30 1459 4096
        jp 31 2867 4096
        jp 32 859 1024
        jp 33 91 1024
        jp 34 73 128
        jp 35 5197 16384
        jp 36 11981 16384
        jp 37 1401 2048
        jp 38 1081 2048
        jp 39 275 1024
        jk 40 70899 65536
       ·
        jp 15 13 64
        jp 16 13 64
        jp 17 7 8
        jp 18 7 8
        jp 19 1 2
        jp 20 115 256
        jk 21 307 256
      ·
       jp 10 3 16
       jp 11 3 16
       jp 12 3 4
       jp 13 3 4
       jp 14 1 4
       jp 15 13 64
       jk 16 77 64
     ·
      jp 5 1 4
      jp 6 1 4
      jp 7 1 1
      jp 8 1 1
      jp 9 1 4
      jp 10 3 16
      jk 11 19 16
    ·
     jf 4
     ·
      jp 5 1 4
      jp 6 1 4
      jp 7 1 1
      jk 8 5 4
     ·
      jp 5 1 4
      jp 6 1 4
      jp 7 1 1
      jk 8 5 4
   ·
    jf 3
    ·
     jf 4
     ·
      jp 5 1 4
      jp 6 1 4
      jk 7 5 4
     ·
      jp 5 1 4
      jp 6 1 4
      jk 7 5 4
    ·
     jf 4
     ·
      jp 5 1 4
      jp 6 1 4
      jk 7 5 4
     ·
      jp 5 1 4
      jp 6 1 4
      jk 7 5 4

theorem k2_dual (Q : Polynomial ℝ) (t : ℝ) (hQnn : ∀ i, 0 ≤ Q.coeff i) (hQ0 : Q.coeff 0 = 1)
    (hR : ∀ i, ((X ^ 7 + C t * X ^ 2 + C 1) * Q).coeff i = 0 ∨
      ((X ^ 7 + C t * X ^ 2 + C 1) * Q).coeff i = 1) :
    ∃ Q' : Polynomial ℝ, (∀ i, 0 ≤ Q'.coeff i) ∧ Q'.coeff 0 = 1 ∧
      (∀ i, ((X ^ 7 + C t * X ^ 5 + C 1) * Q').coeff i = 0 ∨
        ((X ^ 7 + C t * X ^ 5 + C 1) * Q').coeff i = 1) := by
  have hR0 : ((X ^ 7 + C t * X ^ 2 + C 1) * Q).coeff 0 = 1 := by
    rw [coeff_2 Q t 0]; simp [prev, hQ0]
  have hRne : (X ^ 7 + C t * X ^ 2 + C 1) * Q ≠ 0 := by
    intro h; rw [h, coeff_zero] at hR0; norm_num at hR0
  have hRlead : ((X ^ 7 + C t * X ^ 2 + C 1) * Q).leadingCoeff = 1 := by
    have h := hR ((X ^ 7 + C t * X ^ 2 + C 1) * Q).natDegree
    have hnz : ((X ^ 7 + C t * X ^ 2 + C 1) * Q).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hRne
    change ((X ^ 7 + C t * X ^ 2 + C 1) * Q).coeff ((X ^ 7 + C t * X ^ 2 + C 1) * Q).natDegree ≠ 0 at hnz
    change ((X ^ 7 + C t * X ^ 2 + C 1) * Q).coeff ((X ^ 7 + C t * X ^ 2 + C 1) * Q).natDegree = 1
    rcases h with h | h
    · exact absurd h hnz
    · exact h
  have hP2lead : (X ^ 7 + C t * X ^ 2 + C 1 : Polynomial ℝ).leadingCoeff = 1 := by
    have hdeg2 : (X ^ 7 + C t * X ^ 2 + C 1 : Polynomial ℝ).natDegree = 7 := by
      compute_degree!
    rw [leadingCoeff, hdeg2]
    simp [coeff_C_mul, coeff_one]
  have hQlead : Q.leadingCoeff = 1 := by
    have h := leadingCoeff_mul (X ^ 7 + C t * X ^ 2 + C 1 : Polynomial ℝ) Q
    rw [hP2lead, one_mul] at h
    rw [← h]; exact hRlead
  have hP2rev : (X ^ 7 + C t * X ^ 2 + C 1 : Polynomial ℝ).reverse =
      X ^ 7 + C t * X ^ 5 + C 1 := by
    ext n
    rw [coeff_reverse]
    have hdeg : (X ^ 7 + C t * X ^ 2 + C 1 : Polynomial ℝ).natDegree = 7 := by
      compute_degree!
    rw [hdeg]
    by_cases hn : n ≤ 7
    · rw [revAt_le hn]
      interval_cases n <;> simp [coeff_C_mul, coeff_one]
    · have hgt : 7 < n := by omega
      rw [revAt_eq_self_of_lt hgt]
      have h1 : (X ^ 7 + C t * X ^ 2 + C 1 : Polynomial ℝ).coeff n = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        omega
      have h2 : (X ^ 7 + C t * X ^ 5 + C 1 : Polynomial ℝ).coeff n = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        have : (X ^ 7 + C t * X ^ 5 + C 1 : Polynomial ℝ).natDegree = 7 := by
          compute_degree!
        omega
      rw [h1, h2]
  refine ⟨Q.reverse, ?_, ?_, ?_⟩
  · intro i
    rw [coeff_reverse]
    exact hQnn _
  · rw [coeff_zero_reverse]; exact hQlead
  · intro i
    have hrevprod : (X ^ 7 + C t * X ^ 5 + C 1) * Q.reverse =
        ((X ^ 7 + C t * X ^ 2 + C 1) * Q).reverse := by
      rw [reverse_mul_of_domain, hP2rev]
    rw [hrevprod, coeff_reverse]
    exact hR _

/-- Reversal reduction: any counterexample for the k=2 shape yields one for the
k=5 shape at the same t. -/
theorem no_k2_of_no_k5 (t : ℝ)
    (h5 : ∀ R : Polynomial ℝ, (∀ i, 0 ≤ R.coeff i) → R.coeff 0 = 1 →
      ¬ (∀ i, ((X ^ 7 + C t * X ^ 5 + C 1) * R).coeff i = 0 ∨
        ((X ^ 7 + C t * X ^ 5 + C 1) * R).coeff i = 1))
    (Q : Polynomial ℝ) (hQnn : ∀ i, 0 ≤ Q.coeff i) (hQ0 : Q.coeff 0 = 1)
    (hR : ∀ i, ((X ^ 7 + C t * X ^ 2 + C 1) * Q).coeff i = 0 ∨
      ((X ^ 7 + C t * X ^ 2 + C 1) * Q).coeff i = 1) : False := by
  obtain ⟨Q', h1, h2, h3⟩ := k2_dual Q t hQnn hQ0 hR
  exact h5 Q' h1 h2 h3

theorem no_k2_at_half (Q : Polynomial ℝ) (hQnn : ∀ i, 0 ≤ Q.coeff i) (hQ0 : Q.coeff 0 = 1)
    (hR : ∀ i, ((X ^ 7 + C (1 / 2 : ℝ) * X ^ 2 + C 1) * Q).coeff i = 0 ∨
      ((X ^ 7 + C (1 / 2 : ℝ) * X ^ 2 + C 1) * Q).coeff i = 1) : False := by
  obtain ⟨Q', h1, h2, h3⟩ := k2_dual Q (1 / 2 : ℝ) hQnn hQ0 hR
  exact no_k5_at_half Q' h1 h2 h3

theorem no_k2_at_fifth (Q : Polynomial ℝ) (hQnn : ∀ i, 0 ≤ Q.coeff i) (hQ0 : Q.coeff 0 = 1)
    (hR : ∀ i, ((X ^ 7 + C (1 / 5 : ℝ) * X ^ 2 + C 1) * Q).coeff i = 0 ∨
      ((X ^ 7 + C (1 / 5 : ℝ) * X ^ 2 + C 1) * Q).coeff i = 1) : False := by
  obtain ⟨Q', h1, h2, h3⟩ := k2_dual Q (1 / 5 : ℝ) hQnn hQ0 hR
  exact no_k5_at_fifth Q' h1 h2 h3

theorem no_k2_at_quarter (Q : Polynomial ℝ) (hQnn : ∀ i, 0 ≤ Q.coeff i) (hQ0 : Q.coeff 0 = 1)
    (hR : ∀ i, ((X ^ 7 + C (1 / 4 : ℝ) * X ^ 2 + C 1) * Q).coeff i = 0 ∨
      ((X ^ 7 + C (1 / 4 : ℝ) * X ^ 2 + C 1) * Q).coeff i = 1) : False := by
  obtain ⟨Q', h1, h2, h3⟩ := k2_dual Q (1 / 4 : ℝ) hQnn hQ0 hR
  exact no_k5_at_quarter Q' h1 h2 h3

end PaperScanDeg7K
