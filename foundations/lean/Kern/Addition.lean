/-
  Block 1, Teil 2: Schriftliche Addition.

  Das Verfahren auf dem Papier: Stelle für Stelle von rechts nach links, Ziffer plus Ziffer
  plus Übertrag; die Einerziffer der Summe kommt ins Ergebnis, die Zehnerziffer wird
  Übertrag der nächsten Stelle.
-/
import Kern.Stellenwert

namespace Kern

/-- Schriftliche Addition mit Übertrag `c`, Einer zuerst. Ist eine Zahl kürzer, zählen ihre
    fehlenden Stellen als 0. -/
def addiere : Nat → List Nat → List Nat → List Nat
  | c, [], [] => if c = 0 then [] else [c]
  | c, a :: as, [] => (a + c) % 10 :: addiere ((a + c) / 10) as []
  | c, [], b :: bs => (b + c) % 10 :: addiere ((b + c) / 10) [] bs
  | c, a :: as, b :: bs => (a + b + c) % 10 :: addiere ((a + b + c) / 10) as bs

/-- **Satz 2.1** Das Verfahren rechnet richtig, für beliebige Stellenwerte und Überträge. -/
theorem wert_addiere (c : Nat) (as bs : List Nat) :
    wert (addiere c as bs) = c + wert as + wert bs := by
  induction as generalizing c bs with
  | nil =>
    induction bs generalizing c with
    | nil => by_cases h : c = 0 <;> simp [addiere, wert, h]
    | cons b bs ih => simp only [addiere, wert, ih]; omega
  | cons a as ih =>
    cases bs with
    | nil => simp only [addiere, wert, ih]; omega
    | cons b bs => simp only [addiere, wert, ih]; omega

/-- **Satz 2.2 (Übertrag höchstens 1)** Sind beide Zahlen aus Ziffern und ist der Übertrag
    0 oder 1, so ist jede Stelle des Ergebnisses eine Ziffer: Mehr als 9 + 9 + 1 = 19 kann
    an keiner Stelle stehen, also ist der nächste Übertrag wieder 0 oder 1. -/
theorem addiere_ziffern (c : Nat) (as bs : List Nat) (hc : c ≤ 1)
    (ha : Ziffern as) (hb : Ziffern bs) : Ziffern (addiere c as bs) := by
  induction as generalizing c bs with
  | nil =>
    induction bs generalizing c with
    | nil =>
      by_cases h : c = 0
      · simp [addiere, h, Ziffern]
      · simp [addiere, h, Ziffern]; omega
    | cons b bs ih =>
      have hb0 := hb b (by simp)
      intro d hd
      simp only [addiere, List.mem_cons] at hd
      rcases hd with hd | hd
      · omega
      · exact ih ((b + c) / 10) (by omega) (fun x hx => hb x (List.mem_cons_of_mem _ hx)) d hd
  | cons a as ih =>
    have ha0 := ha a (by simp)
    have ha' : Ziffern as := fun x hx => ha x (List.mem_cons_of_mem _ hx)
    cases bs with
    | nil =>
      intro d hd
      simp only [addiere, List.mem_cons] at hd
      rcases hd with hd | hd
      · omega
      · exact ih ((a + c) / 10) [] (by omega) ha' (by simp [Ziffern]) d hd
    | cons b bs =>
      have hb0 := hb b (by simp)
      intro d hd
      simp only [addiere, List.mem_cons] at hd
      rcases hd with hd | hd
      · omega
      · exact ih ((a + b + c) / 10) bs (by omega) ha'
          (fun x hx => hb x (List.mem_cons_of_mem _ hx)) d hd

/-- Die Summe zweier Zahlen, schriftlich gerechnet, ohne Anfangsübertrag. -/
theorem schriftlich_plus (m n : Nat) : wert (addiere 0 (ziffern m) (ziffern n)) = m + n := by
  rw [wert_addiere, wert_ziffern, wert_ziffern]; omega

end Kern
