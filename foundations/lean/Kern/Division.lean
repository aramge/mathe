/-
  Block 1, Teil 3: Division mit Rest und schriftliche Division.

  Bei der schriftlichen Division liest man den Dividenden von *links* nach rechts. Darum
  schreiben wir ihn hier als Liste mit der höchsten Stelle zuerst, so wie er dasteht:
  [1, 2, 3] ist 123.
-/
import Kern.Stellenwert

namespace Kern

/-- **Satz 3.1 (Division mit Rest)** Zu jeder Zahl a und jedem Teiler b > 0 gibt es den
    Quotienten q und den Rest r mit a = b · q + r und r < b. -/
theorem division_mit_rest (a b : Nat) (hb : 0 < b) :
    a = b * (a / b) + a % b ∧ a % b < b :=
  ⟨(Nat.div_add_mod a b).symm, Nat.mod_lt a hb⟩

/-- **Satz 3.2 (Quotient und Rest sind eindeutig)** -/
theorem division_eindeutig {a b q r : Nat} (h : a = b * q + r) (hr : r < b) :
    q = a / b ∧ r = a % b := by
  subst h
  have hb : 0 < b := by omega
  constructor
  · rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hr]
    omega
  · rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

/-- Wert einer Ziffernfolge mit der höchsten Stelle zuerst, beginnend mit `acc`:
    `wertL acc [d₁, d₂] = (10·acc + d₁)·10 + d₂`. -/
def wertL : Nat → List Nat → Nat
  | acc, [] => acc
  | acc, d :: ds => wertL (10 * acc + d) ds

/-- Schriftliche Division durch b, mitgeführter Rest r. Je Schritt: Rest mal 10 plus die
    nächste Ziffer („herunterholen“), davon passt `x / b` mal der Teiler hinein; das ist
    die nächste Ziffer des Ergebnisses, `x % b` der neue Rest. Ergebnis: Ziffern des
    Quotienten (höchste zuerst) und der Rest am Ende. -/
def teile (b : Nat) : Nat → List Nat → List Nat × Nat
  | r, [] => ([], r)
  | r, d :: ds =>
    let x := 10 * r + d
    let e := teile b (x % b) ds
    (x / b :: e.1, e.2)

theorem wertL_hoch (acc : Nat) (ds : List Nat) :
    wertL acc ds = acc * 10 ^ ds.length + wertL 0 ds := by
  induction ds generalizing acc with
  | nil => simp [wertL]
  | cons d ds ih =>
    simp only [wertL, List.length_cons]
    rw [ih (10 * acc + d), ih (10 * 0 + d), Nat.pow_succ]
    simp only [Nat.mul_zero, Nat.zero_add, Nat.add_mul]
    rw [Nat.mul_comm 10 acc, Nat.mul_assoc, Nat.mul_comm 10 (10 ^ ds.length)]
    omega

theorem teile_laenge (b r : Nat) (ds : List Nat) : (teile b r ds).1.length = ds.length := by
  induction ds generalizing r with
  | nil => simp [teile]
  | cons d ds ih => simp [teile, ih]

/-- **Satz 3.3 (Die schriftliche Division rechnet richtig)** Beginnt man mit dem Rest r,
    so gilt am Ende: b · Quotient + Rest = Wert von „r, dann die Ziffern“. Für r = 0 ist das
    der Dividend. -/
theorem teile_richtig (b : Nat) (r : Nat) (ds : List Nat) :
    b * wertL 0 (teile b r ds).1 + (teile b r ds).2 = wertL r ds := by
  induction ds generalizing r with
  | nil => simp [teile, wertL]
  | cons d ds ih =>
    simp only [teile, wertL]
    have hx := Nat.div_add_mod (10 * r + d) b
    have ihr := ih ((10 * r + d) % b)
    rw [wertL_hoch ((10 * r + d) % b)] at ihr
    rw [wertL_hoch (10 * 0 + (10 * r + d) / b), wertL_hoch (10 * r + d), teile_laenge,
      Nat.mul_zero, Nat.zero_add, Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc, ihr,
      ← Nat.add_assoc, ← Nat.add_mul, hx]

/-- **Satz 3.4 (Die Divisortabelle reicht)** Ist der mitgeführte Rest kleiner als der
    Teiler und ist die heruntergeholte Stelle eine Ziffer, so ist die nächste Ziffer des
    Ergebnisses höchstens 9. Man braucht also nie mehr als die Vielfachen 1·b bis 9·b. -/
theorem ziffer_des_quotienten {b r d : Nat} (hr : r < b) (hd : d < 10) :
    (10 * r + d) / b < 10 := by
  apply Nat.div_lt_of_lt_mul
  omega

/-- **Satz 3.5 (Ablesen aus der Tabelle)** Die Ziffer `x / b` ist das größte k mit
    k · b ≤ x: Man nimmt die größte Zeile der Tabelle, die nicht über x hinausgeht. -/
theorem tabelle_ablesen (x b : Nat) (hb : 0 < b) :
    x / b * b ≤ x ∧ x < (x / b + 1) * b := by
  constructor
  · exact Nat.div_mul_le_self x b
  · rw [Nat.add_mul, Nat.one_mul]
    have h1 := Nat.div_add_mod x b
    have h2 := Nat.mod_lt x hb
    have h3 : x / b * b = b * (x / b) := Nat.mul_comm _ _
    omega

/-- **Satz 3.6** Jeder Rest unterwegs ist kleiner als der Teiler, also jede Ziffer des
    Ergebnisses eine Ziffer. -/
theorem teile_ziffern (b : Nat) (hb : 0 < b) (r : Nat) (hr : r < b) (ds : List Nat)
    (hd : ∀ d ∈ ds, d < 10) :
    (∀ q ∈ (teile b r ds).1, q < 10) ∧ (teile b r ds).2 < b := by
  induction ds generalizing r with
  | nil => simpa [teile] using hr
  | cons d ds ih =>
    have hd0 := hd d (by simp)
    have := ih ((10 * r + d) % b) (Nat.mod_lt _ hb) (fun x hx => hd x (List.mem_cons_of_mem _ hx))
    simp only [teile, List.mem_cons]
    refine ⟨?_, this.2⟩
    intro q hq
    rcases hq with hq | hq
    · subst hq; exact ziffer_des_quotienten hr hd0
    · exact this.1 q hq

/-- **Satz 3.7 (Ergebnis der schriftlichen Division)** Mit Anfangsrest 0 liefert das
    Verfahren genau den Quotienten und den Rest von Satz 3.1. -/
theorem schriftlich_geteilt (b : Nat) (hb : 0 < b) (ds : List Nat) (hd : ∀ d ∈ ds, d < 10) :
    wertL 0 (teile b 0 ds).1 = wertL 0 ds / b ∧ (teile b 0 ds).2 = wertL 0 ds % b :=
  division_eindeutig (teile_richtig b 0 ds).symm (teile_ziffern b hb 0 hb ds hd).2

end Kern
