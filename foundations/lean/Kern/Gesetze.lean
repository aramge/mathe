/-
  Block 1, Teil 0: Rechengesetze der natürlichen Zahlen.

  Lean beweist sie selbst, im eigenen Kern (`Nat.add_comm` usw.), aus den Peano-Axiomen und
  den rekursiven Definitionen von plus und mal. Hier bekommen sie einen Namen im Kern und eine
  Nummer, damit jede Nummer im Pamphlet genau einen Lean-Satz hat. Die Beweise sind darum
  jeweils ein Verweis.
-/
namespace Kern

/-- **Satz 0.1 (Vertauschungsgesetz)** -/
theorem vertauschung (a b : Nat) : a + b = b + a ∧ a * b = b * a :=
  ⟨Nat.add_comm a b, Nat.mul_comm a b⟩

/-- **Satz 0.2 (Verbindungsgesetz)** -/
theorem verbindung (a b c : Nat) : a + b + c = a + (b + c) ∧ a * b * c = a * (b * c) :=
  ⟨Nat.add_assoc a b c, Nat.mul_assoc a b c⟩

/-- **Satz 0.3 (Verteilungsgesetz)** -/
theorem verteilung (a b c : Nat) : a * (b + c) = a * b + a * c ∧ (a + b) * c = a * c + b * c :=
  ⟨Nat.mul_add a b c, Nat.add_mul a b c⟩

/-- **Satz 0.4 (Null und Eins)** 0 ändert beim Addieren nichts, 1 beim Malnehmen nichts, und
    mal 0 ergibt 0. -/
theorem null_und_eins (a : Nat) : a + 0 = a ∧ a * 1 = a ∧ a * 0 = 0 :=
  ⟨Nat.add_zero a, Nat.mul_one a, Nat.mul_zero a⟩

/-- **Satz 0.5 (Minus in den natürlichen Zahlen)** Ist b nicht größer als a, so ist a − b die
    Zahl, die mit b zusammen a ergibt. Ist b größer, so setzt Lean a − b = 0; das ist eine
    Festlegung, keine Differenz. Darum verlangen alle Sätze über minus b ≤ a. -/
theorem minus_nat (a b : Nat) : (b ≤ a → a - b + b = a) ∧ (a < b → a - b = 0) :=
  ⟨Nat.sub_add_cancel, fun h => Nat.sub_eq_zero_of_le (Nat.le_of_lt h)⟩

end Kern
