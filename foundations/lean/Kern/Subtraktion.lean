/-
  Block 1, Teil 3: Schriftliche Subtraktion.

  Stelle für Stelle von rechts nach links. Reicht die obere Ziffer nicht, leiht man sich
  einen Zehner von der nächsten Stelle: Die obere Ziffer bekommt 10 dazu, und an der
  nächsten Stelle ist 1 mehr abzuziehen. Hier zählt diese 1 zum Subtrahenden.
-/
import Kern.Stellenwert

namespace Kern

/-- Schriftliche Subtraktion `as − bs` mit geliehener 1 (`c` ist 0 oder 1), Einer zuerst.
    Fehlende Stellen von `bs` zählen als 0. -/
def subtrahiere : Nat → List Nat → List Nat → List Nat
  | _, [], _ => []
  | c, a :: as, bs =>
    if bs.headD 0 + c ≤ a then (a - (bs.headD 0 + c)) :: subtrahiere 0 as bs.tail
    else (a + 10 - (bs.headD 0 + c)) :: subtrahiere 1 as bs.tail

theorem wert_kopf (bs : List Nat) : wert bs = bs.headD 0 + 10 * wert bs.tail := by
  cases bs <;> simp [wert]

/-- **Satz 3.1 (Einmal leihen reicht)** Ist die untere Stelle eine Ziffer und die geliehene 1
    höchstens 1, so ist nach dem Leihen oben genug da: b + c ≤ a + 10. -/
theorem einmal_leihen_reicht {a b c : Nat} (hb : b < 10) (hc : c ≤ 1) : b + c ≤ a + 10 := by
  omega

/-- **Satz 3.2 (Das Verfahren rechnet richtig)** Ist der Subtrahend (samt geliehener 1) nicht
    größer als der Minuend, so ist das Ergebnis die Differenz. -/
theorem wert_subtrahiere (c : Nat) (as bs : List Nat) (hc : c ≤ 1) (ha : Ziffern as)
    (hb : Ziffern bs) (h : wert bs + c ≤ wert as) :
    wert (subtrahiere c as bs) = wert as - wert bs - c := by
  induction as generalizing c bs with
  | nil => simp [wert] at h; simp [subtrahiere, wert, h]
  | cons a as ih =>
    have ha0 : a < 10 := ha a (by simp)
    have ha' : Ziffern as := fun x hx => ha x (List.mem_cons_of_mem _ hx)
    have hbt : Ziffern bs.tail := fun x hx => hb x (List.mem_of_mem_tail hx)
    have hb0 : bs.headD 0 < 10 := by
      cases bs with
      | nil => simp
      | cons b bs => exact hb b (by simp)
    have hwa : wert (a :: as) = a + 10 * wert as := rfl
    rw [wert_kopf bs, hwa] at h
    rw [wert_kopf bs, hwa]
    by_cases hs : bs.headD 0 + c ≤ a
    · simp only [subtrahiere, hs, ↓reduceIte]; rw [wert, ih 0 bs.tail (by omega) ha' hbt (by omega)]
      omega
    · simp only [subtrahiere, hs, ↓reduceIte]; rw [wert, ih 1 bs.tail (by omega) ha' hbt (by omega)]
      omega

/-- **Satz 3.3 (Jede Stelle ist eine Ziffer)** -/
theorem subtrahiere_ziffern (c : Nat) (as bs : List Nat) (ha : Ziffern as) :
    Ziffern (subtrahiere c as bs) := by
  induction as generalizing c bs with
  | nil => simp [subtrahiere, Ziffern]
  | cons a as ih =>
    have ha0 := ha a (by simp)
    have ha' : Ziffern as := fun x hx => ha x (List.mem_cons_of_mem _ hx)
    intro d hd
    by_cases hs : bs.headD 0 + c ≤ a
    · simp only [subtrahiere, hs, ite_true, List.mem_cons] at hd
      rcases hd with hd | hd
      · omega
      · exact ih 0 bs.tail ha' d hd
    · simp only [subtrahiere, hs, ite_false, List.mem_cons] at hd
      rcases hd with hd | hd
      · omega
      · exact ih 1 bs.tail ha' d hd

/-- Die Differenz zweier Zahlen, schriftlich gerechnet. -/
theorem schriftlich_minus (m n : Nat) (h : n ≤ m) :
    wert (subtrahiere 0 (ziffern m) (ziffern n)) = m - n := by
  rw [wert_subtrahiere 0 _ _ (by omega) (ziffern_ziffern m) (ziffern_ziffern n)
    (by rw [wert_ziffern, wert_ziffern]; omega), wert_ziffern, wert_ziffern]
  omega

end Kern
