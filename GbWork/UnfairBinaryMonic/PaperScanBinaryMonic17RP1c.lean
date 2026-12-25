import Mathlib
import Lean
import GbWork.UnfairBinaryMonic.PaperScanBinaryMonic17RP1b
open Lean Elab Tactic Meta

open Polynomial

set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000

noncomputable section

namespace PaperScanDeg7IUpper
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

end PaperScanDeg7IUpper
