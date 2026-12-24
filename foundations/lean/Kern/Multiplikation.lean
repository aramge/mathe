/-
  Block 1, Teil 4: Schriftliche Multiplikation.

  Zuerst mal eine Ziffer: Stelle für Stelle von rechts, Ziffer mal Ziffer plus Übertrag.
  Dann für jede Ziffer des zweiten Faktors eine Zeile, jede um eine Stelle eingerückt, und
  die Zeilen schriftlich addiert.
-/
import Kern.Addition

namespace Kern

/-- Eine Zahl (Einer zuerst) mal die Ziffer `k`, mit Übertrag `c`. -/
def malZiffer (k : Nat) : Nat → List Nat → List Nat
  | c, [] => if c = 0 then [] else [c]
  | c, a :: as => (k * a + c) % 10 :: malZiffer k ((k * a + c) / 10) as

/-- **Satz 4.1** Mal eine Ziffer rechnet richtig: Ergebnis = Übertrag + k · Zahl. -/
theorem wert_malZiffer (k c : Nat) (as : List Nat) :
    wert (malZiffer k c as) = c + k * wert as := by
  induction as generalizing c with
  | nil => by_cases h : c = 0 <;> simp [malZiffer, wert, h]
  | cons a as ih =>
    simp only [malZiffer, wert, ih, Nat.mul_add]
    have := Nat.div_add_mod (k * a + c) 10
    rw [Nat.mul_left_comm k 10]
    omega

/-- **Satz 4.2 (Das Einmaleins reicht, der Übertrag ist höchstens 8)** Ziffer mal Ziffer plus
    Übertrag ist höchstens 9 · 9 + 8 = 89. Der nächste Übertrag ist also wieder höchstens 8,
    und jede Stelle des Ergebnisses ist eine Ziffer. -/
theorem malZiffer_ziffern (k c : Nat) (as : List Nat) (hk : k < 10) (hc : c ≤ 8)
    (ha : Ziffern as) : Ziffern (malZiffer k c as) := by
  induction as generalizing c with
  | nil => by_cases h : c = 0 <;> simp [malZiffer, Ziffern, h] <;> omega
  | cons a as ih =>
    have ha0 := ha a (by simp)
    have hka : k * a ≤ 81 := Nat.mul_le_mul (Nat.le_of_lt_succ hk) (Nat.le_of_lt_succ ha0)
    intro d hd
    simp only [malZiffer, List.mem_cons] at hd
    rcases hd with hd | hd
    · omega
    · exact ih ((k * a + c) / 10) (by omega) (fun x hx => ha x (List.mem_cons_of_mem _ hx)) d hd

/-- Schriftliche Multiplikation: je Ziffer des zweiten Faktors eine Zeile, die nächste um eine
    Stelle eingerückt (eine Null angehängt), und alles addiert. -/
def multipliziere (as : List Nat) : List Nat → List Nat
  | [] => []
  | b :: bs => addiere 0 (malZiffer b 0 as) (0 :: multipliziere as bs)

/-- **Satz 4.3 (Das Verfahren rechnet richtig)** Das Einrücken ist Satz 1.5: eine Null
    anhängen heißt mal 10. -/
theorem wert_multipliziere (as bs : List Nat) :
    wert (multipliziere as bs) = wert as * wert bs := by
  induction bs with
  | nil => simp [multipliziere, wert]
  | cons b bs ih =>
    rw [multipliziere, wert_addiere, wert_malZiffer, wert_null_anhaengen, ih, wert,
      Nat.mul_add, Nat.mul_left_comm (wert as) 10, Nat.mul_comm b]
    omega

/-- **Satz 4.4 (Jede Stelle ist eine Ziffer)** -/
theorem multipliziere_ziffern (as bs : List Nat) (ha : Ziffern as) (hb : Ziffern bs) :
    Ziffern (multipliziere as bs) := by
  induction bs with
  | nil => simp [multipliziere, Ziffern]
  | cons b bs ih =>
    have hb0 := hb b (by simp)
    have ih' := ih (fun x hx => hb x (List.mem_cons_of_mem _ hx))
    apply addiere_ziffern 0 _ _ (by omega) (malZiffer_ziffern b 0 as hb0 (by omega) ha)
    intro d hd
    simp only [List.mem_cons] at hd
    rcases hd with hd | hd
    · omega
    · exact ih' d hd

/-- Das Produkt zweier Zahlen, schriftlich gerechnet. -/
theorem schriftlich_mal (m n : Nat) :
    wert (multipliziere (ziffern m) (ziffern n)) = m * n := by
  rw [wert_multipliziere, wert_ziffern, wert_ziffern]

end Kern
