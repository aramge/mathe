/-
  Block 2: Ganze Zahlen.

  Lean baut die ganzen Zahlen (`Int`) aus den natürlichen: Eine ganze Zahl ist entweder eine
  natürliche Zahl n (`Int.ofNat n`) oder die Gegenzahl −(n + 1) einer positiven Zahl
  (`Int.negSucc n`). Plus, mal und „kleiner als“ sind darauf erklärt. Die Rechengesetze
  beweist Lean selbst, ohne Bibliothek; Abschnitt 6 gibt ihnen Namen und Nummern.

  Die schriftlichen Verfahren aus Block 1 bleiben bei den natürlichen Zahlen. Mit negativen
  Zahlen rechnet man über Beträge und setzt das Vorzeichen danach.
-/
import Kern.Subtraktion
import Kern.Multiplikation

namespace Kern

/-! ## 6 Rechengesetze in ℤ

  Lean beweist sie selbst (`Int.add_comm` usw.). Hier bekommen sie Namen und Nummern. -/

/-- **Satz 6.1 (Vertauschungsgesetz)** -/
theorem vertauschung_ganz (a b : Int) : a + b = b + a ∧ a * b = b * a :=
  ⟨Int.add_comm a b, Int.mul_comm a b⟩

/-- **Satz 6.2 (Verbindungsgesetz)** -/
theorem verbindung_ganz (a b c : Int) : a + b + c = a + (b + c) ∧ a * b * c = a * (b * c) :=
  ⟨Int.add_assoc a b c, Int.mul_assoc a b c⟩

/-- **Satz 6.3 (Verteilungsgesetz)** -/
theorem verteilung_ganz (a b c : Int) :
    a * (b + c) = a * b + a * c ∧ (a + b) * c = a * c + b * c :=
  ⟨Int.mul_add a b c, Int.add_mul a b c⟩

/-- **Satz 6.4 (Gegenzahl)** Zu jeder ganzen Zahl a gibt es −a mit −a + a = 0. -/
theorem gegenzahl_plus (a : Int) : -a + a = 0 :=
  Int.add_left_neg a

/-- **Satz 6.5 (Null und Eins)** -/
theorem null_und_eins_ganz (a : Int) : a + 0 = a ∧ a * 1 = a ∧ 0 * a = 0 :=
  ⟨Int.add_zero a, Int.mul_one a, Int.zero_mul a⟩

/-! ## 7 Ganze Zahlen -/

/-- **Satz 7.1 (Zwei Sorten)** Jede ganze Zahl ist eine natürliche Zahl oder deren
    Gegenzahl. -/
theorem ganz_oder_gegenzahl (a : Int) : ∃ n : Nat, a = n ∨ a = -(n : Int) :=
  Int.eq_nat_or_neg a

/-- **Satz 7.2 (Einbettung)** Mit natürlichen Zahlen rechnet man in ℤ wie in ℕ: Summe und
    Produkt sind dieselben, und „kleiner oder gleich“ gilt in ℤ genau dann, wenn es in ℕ gilt.
    Darum gilt Block 1 weiter, ohne neuen Beweis. -/
theorem einbettung (m n : Nat) :
    ((m + n : Nat) : Int) = m + n ∧ ((m * n : Nat) : Int) = m * n ∧
      ((m : Int) ≤ n ↔ m ≤ n) :=
  ⟨Int.natCast_add m n, Int.natCast_mul m n, Int.ofNat_le⟩

/-- **Satz 7.3 (Jede ganze Zahl hat einen Vorgänger)** Hier gilt P3 nicht mehr: 0 ist der
    Nachfolger von −1. -/
theorem vorgaenger (a : Int) : (a - 1) + 1 = a ∧ (-1 : Int) + 1 = 0 := by
  constructor <;> omega

/-- **Satz 7.4 (Die Gegenzahl ist eindeutig)** a + (−a) = 0, und die Gegenzahl ist die einzige Zahl mit dieser
    Eigenschaft. Die Gegenzahl der Gegenzahl ist die Zahl selbst. -/
theorem gegenzahl (a b : Int) :
    a + -a = 0 ∧ (b + a = 0 → b = -a) ∧ - -a = a := by
  refine ⟨Int.add_right_neg a, fun h => ?_, Int.neg_neg a⟩
  omega

/-! ## 8 Plus und minus -/

/-- **Satz 8.1 (Minus ist plus Gegenzahl)** -/
theorem minus_ist_plus_gegenzahl (a b : Int) : a - b = a + -b :=
  Int.sub_eq_add_neg

/-- **Satz 8.2 (Kleinere minus größere)** Ist n größer als m, so ist m − n die Gegenzahl von
    n − m: Man rechnet „größere minus kleinere“ und setzt ein Minus davor. -/
theorem kleiner_minus_groesser (m n : Nat) (h : m ≤ n) :
    (m : Int) - n = -((n - m : Nat) : Int) := by
  omega

/-- **Satz 8.3 (Schriftlich minus, auch mit negativem Ergebnis)** Ist die untere Zahl nicht
    größer, rechnet man wie in Block 1. Sonst vertauscht man die Zahlen, rechnet schriftlich
    und setzt ein Minus vor das Ergebnis. -/
theorem schriftlich_minus_ganz (m n : Nat) :
    (m : Int) - n =
      if n ≤ m then (wert (subtrahiere 0 (ziffern m) (ziffern n)) : Int)
      else -(wert (subtrahiere 0 (ziffern n) (ziffern m)) : Int) := by
  by_cases h : n ≤ m
  · simp only [h, ↓reduceIte]; rw [schriftlich_minus m n h]; omega
  · simp only [h, ↓reduceIte]; rw [schriftlich_minus n m (by omega)]; omega

/-- **Satz 8.4 (Plus mit Vorzeichen)** Zwei negative Zahlen: Beträge addieren, Minus davor.
    Eine negative und eine positive: positive minus Betrag der negativen, dann weiter mit
    Satz 8.2. -/
theorem plus_mit_vorzeichen (m n : Nat) :
    -(m : Int) + -(n : Int) = -((m + n : Nat) : Int) ∧ -(m : Int) + n = (n : Int) - m := by
  constructor <;> omega

/-! ## 9 Mal -/

/-- **Satz 9.1 (Minus mal plus gibt minus)** Beweis wie auf dem Papier: (−a)·b + a·b =
    (−a + a)·b = 0·b = 0, also ist (−a)·b die Gegenzahl von a·b (Satz 7.4). -/
theorem minus_mal_plus (a b : Int) : -a * b = -(a * b) := by
  apply (gegenzahl (a * b) (-a * b)).2.1
  rw [← (verteilung_ganz _ _ _).2, gegenzahl_plus, (null_und_eins_ganz b).2.2]

/-- **Satz 9.2 (Plus mal minus gibt minus)** -/
theorem plus_mal_minus (a b : Int) : a * -b = -(a * b) := by
  rw [(vertauschung_ganz _ _).2, minus_mal_plus, (vertauschung_ganz _ _).2]

/-- **Satz 9.3 (Minus mal minus gibt plus)** Nach 9.1 und 9.2 zweimal die Gegenzahl, nach 7.4
    also die Zahl selbst. -/
theorem minus_mal_minus (a b : Int) : -a * -b = a * b := by
  rw [minus_mal_plus, plus_mal_minus, Int.neg_neg]

/-- **Satz 9.4 (Schriftlich mal mit Vorzeichen)** Der Betrag des Produkts ist das Produkt der
    Beträge, schriftlich gerechnet wie in Block 1. Das Vorzeichen kommt aus 9.1 bis 9.3. -/
theorem schriftlich_mal_ganz (a b : Int) :
    (a * b).natAbs = wert (multipliziere (ziffern a.natAbs) (ziffern b.natAbs)) := by
  rw [schriftlich_mal, Int.natAbs_mul]

/-! ## 10 Ordnung -/

/-- **Satz 10.1 (Negative Zahlen liegen links der 0)** -/
theorem links_der_null (n : Nat) : -(n : Int) ≤ 0 ∧ (0 : Int) ≤ n := by
  constructor <;> omega

/-- **Satz 10.2 (Spiegeln an der 0)** Ist a < b, so ist −b < −a: Weil 3 < 5, ist −5 < −3. -/
theorem spiegeln (a b : Int) (h : a < b) : -b < -a :=
  Int.neg_lt_neg h

end Kern
