/-
  Block 3: Dezimalzahlen.

  Eine Dezimalzahl ist ein Paar: die Ziffern ohne Komma, gelesen als ganze Zahl z, und die
  Zahl k der Stellen nach dem Komma. 3,75 ist das Paar (375, 2): 375 Hundertstel. Mehr braucht
  es nicht; Brüche kommen erst in Block 5.

  Zwei Paare heißen gleich, wenn sie nach dem Angleichen der Stellen dieselben Ziffern haben:
  (z, k) = (z', k') heißt z · 10^k' = z' · 10^k. So ist 3,5 = 3,50, obwohl die Paare (35, 1)
  und (350, 2) verschieden sind.

  Die Taktik `grind` rechnet Gleichungen mit plus und mal aus wie auf dem Papier: ausmultiplizieren,
  zusammenfassen, Voraussetzungen einsetzen. Wie `omega` liefert sie einen Beweis, den Lean
  prüft.
-/
import Kern.Ganz

namespace Kern

/-- **Definition (Dezimalzahl)** -/
structure Dez where
  z : Int
  k : Nat
deriving Repr

namespace Dez

/-- **Definition (Gleich)** Gleich viele Stellen herstellen, dann die Ziffern vergleichen. -/
def gleich (a b : Dez) : Prop := a.z * 10 ^ b.k = b.z * 10 ^ a.k

/-- **Definition (Kleiner)** -/
def kleiner (a b : Dez) : Prop := a.z * 10 ^ b.k < b.z * 10 ^ a.k

/-- n Nullen hinten anhängen: 3,5 wird 3,50. -/
def nullen (a : Dez) (n : Nat) : Dez := ⟨a.z * 10 ^ n, a.k + n⟩

/-- **Definition (Plus)** Komma unter Komma: beide auf die größere Stellenzahl bringen, dann
    die Ziffern addieren. -/
def plus (a b : Dez) : Dez :=
  ⟨a.z * 10 ^ (max a.k b.k - a.k) + b.z * 10 ^ (max a.k b.k - b.k), max a.k b.k⟩

/-- Die Gegenzahl: −3,75 ist (−375, 2). -/
def gegen (a : Dez) : Dez := ⟨-a.z, a.k⟩

/-- **Definition (Minus)** -/
def minus (a b : Dez) : Dez := plus a (gegen b)

/-- **Definition (Mal)** Ohne Komma malnehmen, die Stellen nach dem Komma zusammenzählen. -/
def mal (a b : Dez) : Dez := ⟨a.z * b.z, a.k + b.k⟩

/-- Hilfssatz: Zehnerpotenzen sind positiv. -/
theorem pot_pos (k : Nat) : (0 : Int) < 10 ^ k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Int.pow_succ]; omega

/-- Hilfssatz: Auffüllen auf n Stellen. -/
theorem pot_auffuellen {k n : Nat} (h : k ≤ n) :
    (10 : Int) ^ (n - k) * 10 ^ k = 10 ^ n := by
  rw [← Int.pow_add, Nat.sub_add_cancel h]

/-- Hilfssatz: Man darf eine Zehnerpotenz auf beiden Seiten wegstreichen. -/
theorem kuerzen {x y : Int} (k : Nat) (h : x * 10 ^ k = y * 10 ^ k) : x = y :=
  Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (pot_pos k)) h

/-! ## 11 Gleichheit -/

/-- **Satz 11.1 (Nullen anhängen)** Hinten angehängte Nullen ändern die Zahl nicht:
    3,5 = 3,50 = 3,500. -/
theorem nullen_anhaengen (a : Dez) (n : Nat) : gleich (nullen a n) a := by
  simp only [gleich, nullen]; grind

/-- **Satz 11.2 (Gleich ist verlässlich)** Jede Zahl ist sich selbst gleich, man darf die
    Seiten tauschen, und was einer dritten gleich ist, ist untereinander gleich. -/
theorem gleich_verlaesslich (a b c : Dez) :
    gleich a a ∧ (gleich a b → gleich b a) ∧ (gleich a b → gleich b c → gleich a c) := by
  refine ⟨rfl, fun h => h.symm, fun h₁ h₂ => ?_⟩
  simp only [gleich] at *
  apply kuerzen b.k
  grind

/-- Hilfssätze: 11.2 in der Form, in der man es beim Umformen braucht. -/
theorem symm {a b : Dez} (h : gleich a b) : gleich b a := (gleich_verlaesslich a b a).2.1 h
theorem trans {a b c : Dez} (h₁ : gleich a b) (h₂ : gleich b c) : gleich a c :=
  (gleich_verlaesslich a b c).2.2 h₁ h₂
theorem refl (a : Dez) : gleich a a := (gleich_verlaesslich a a a).1

/-- **Satz 11.3 (Angleichen)** Zwei Dezimalzahlen lassen sich durch angehängte Nullen auf
    gleich viele Stellen bringen, nämlich auf die Stellenzahl der längeren. -/
theorem angleichen (a b : Dez) :
    gleich (nullen a (max a.k b.k - a.k)) a ∧ gleich (nullen b (max a.k b.k - b.k)) b ∧
      (nullen a (max a.k b.k - a.k)).k = (nullen b (max a.k b.k - b.k)).k := by
  refine ⟨nullen_anhaengen _ _, nullen_anhaengen _ _, ?_⟩
  simp only [nullen]; omega

/-- **Satz 11.4 (Ganze Zahlen sind Dezimalzahlen)** Die ganze Zahl m ist (m, 0). Gleichheit,
    plus und mal sind dabei dieselben wie in ℤ. -/
theorem ganz_ist_dezimal (m n : Int) :
    (gleich ⟨m, 0⟩ ⟨n, 0⟩ ↔ m = n) ∧ plus ⟨m, 0⟩ ⟨n, 0⟩ = ⟨m + n, 0⟩ ∧
      mal ⟨m, 0⟩ ⟨n, 0⟩ = ⟨m * n, 0⟩ := by
  simp [gleich, plus, mal]

/-! ## 12 Vergleichen -/

/-- **Satz 12.1 (Vergleichen bei gleich vielen Stellen)** Haben beide Zahlen gleich viele
    Stellen nach dem Komma, vergleicht man die Ziffern wie ganze Zahlen. -/
theorem vergleich_gleiche_stellen (a b : Dez) (h : a.k = b.k) :
    kleiner a b ↔ a.z < b.z := by
  simp only [kleiner, h]
  exact Int.mul_lt_mul_right (pot_pos b.k)

/-- **Satz 12.2 (Angleichen ändert den Vergleich nicht)** Ersetzt man beide Zahlen durch
    gleiche, bleibt die kleinere die kleinere. Mit 11.3 und 12.1 kann man also immer
    vergleichen. -/
theorem vergleich_angleichen (a a' b b' : Dez) (ha : gleich a a') (hb : gleich b b') :
    kleiner a b ↔ kleiner a' b' := by
  simp only [gleich, kleiner] at *
  have hp : (0 : Int) < 10 ^ a'.k * 10 ^ b'.k := Int.mul_pos (pot_pos _) (pot_pos _)
  have hq : (0 : Int) < 10 ^ a.k * 10 ^ b.k := Int.mul_pos (pot_pos _) (pot_pos _)
  have e₁ : a.z * 10 ^ b.k * (10 ^ a'.k * 10 ^ b'.k) =
      a'.z * 10 ^ b'.k * (10 ^ a.k * 10 ^ b.k) := by grind
  have e₂ : b.z * 10 ^ a.k * (10 ^ a'.k * 10 ^ b'.k) =
      b'.z * 10 ^ a'.k * (10 ^ a.k * 10 ^ b.k) := by grind
  constructor
  · intro h
    have h' := Int.mul_lt_mul_of_pos_right h hp
    rw [e₁, e₂] at h'
    exact (Int.mul_lt_mul_right hq).1 h'
  · intro h
    have h' := Int.mul_lt_mul_of_pos_right h hq
    rw [← e₁, ← e₂] at h'
    exact (Int.mul_lt_mul_right hp).1 h'

/-- **Satz 12.3 (Mehr Stellen heißt nicht größer)** 0,45 hat mehr Ziffern als 0,5 und ist
    doch kleiner. -/
theorem mehr_stellen_nicht_groesser :
    kleiner ⟨45, 2⟩ ⟨5, 1⟩ ∧ ¬ kleiner ⟨5, 1⟩ ⟨45, 2⟩ := by
  simp only [kleiner]; decide

/-! ## 13 Plus und minus -/

/-- **Satz 13.1 (Komma unter Komma)** Bei gleich vielen Stellen addiert und subtrahiert man
    die Ziffern wie ganze Zahlen; das Komma bleibt, wo es ist. -/
theorem komma_unter_komma (a b : Dez) (h : a.k = b.k) :
    plus a b = ⟨a.z + b.z, a.k⟩ ∧ minus a b = ⟨a.z - b.z, a.k⟩ := by
  simp [plus, minus, gegen, h, Int.sub_eq_add_neg]

/-- Hilfssatz: Plus ist gleich der Summe über Kreuz (ohne Angleichen auf die größere
    Stellenzahl). -/
theorem plus_kreuz (a b : Dez) :
    gleich (plus a b) ⟨a.z * 10 ^ b.k + b.z * 10 ^ a.k, a.k + b.k⟩ := by
  simp only [gleich, plus]
  have ha := pot_auffuellen (Nat.le_max_left a.k b.k)
  have hb := pot_auffuellen (Nat.le_max_right a.k b.k)
  rw [Int.pow_add]
  grind

/-- **Satz 13.2 (Plus hängt nicht von der Schreibweise ab)** Ersetzt man die Summanden durch
    gleiche, etwa 3,5 durch 3,50, ist auch die Summe gleich. -/
theorem plus_schreibweise (a a' b b' : Dez) (ha : gleich a a') (hb : gleich b b') :
    gleich (plus a b) (plus a' b') := by
  have h₁ := plus_kreuz a b
  have h₂ := plus_kreuz a' b'
  have h₃ : gleich ⟨a.z * 10 ^ b.k + b.z * 10 ^ a.k, a.k + b.k⟩
      ⟨a'.z * 10 ^ b'.k + b'.z * 10 ^ a'.k, a'.k + b'.k⟩ := by
    simp only [gleich, Int.pow_add] at *; grind
  exact trans h₁ (trans h₃ (symm h₂))

/-- **Satz 13.3 (Rechengesetze für plus)** Vertauschen ändert die Summe nicht, und es ist
    gleich, welche zwei Summanden man zuerst zusammenfasst. -/
theorem plus_gesetze (a b c : Dez) :
    plus a b = plus b a ∧ gleich (plus (plus a b) c) (plus a (plus b c)) := by
  constructor
  · simp only [plus, Nat.max_comm b.k a.k, Int.add_comm]
  · have h₁ := plus_schreibweise _ _ c c (plus_kreuz a b) (refl c)
    have h₂ := plus_schreibweise a a _ _ (refl a) (plus_kreuz b c)
    have h₃ := plus_kreuz ⟨a.z * 10 ^ b.k + b.z * 10 ^ a.k, a.k + b.k⟩ c
    have h₄ := plus_kreuz a ⟨b.z * 10 ^ c.k + c.z * 10 ^ b.k, b.k + c.k⟩
    have h₅ : gleich
        ⟨(a.z * 10 ^ b.k + b.z * 10 ^ a.k) * 10 ^ c.k + c.z * 10 ^ (a.k + b.k),
          a.k + b.k + c.k⟩
        ⟨a.z * 10 ^ (b.k + c.k) + (b.z * 10 ^ c.k + c.z * 10 ^ b.k) * 10 ^ a.k,
          a.k + (b.k + c.k)⟩ := by
      simp only [gleich, Int.pow_add]; grind
    exact trans h₁ (trans h₃ (trans h₅ (symm (trans h₂ h₄))))

/-! ## 14 Mal -/

/-- **Satz 14.1 (Mal hängt nicht von der Schreibweise ab)** 0,5 · 1,2 und 0,50 · 1,2 sind
    gleich, obwohl beim zweiten eine Stelle mehr gezählt wird. -/
theorem mal_schreibweise (a a' b b' : Dez) (ha : gleich a a') (hb : gleich b b') :
    gleich (mal a b) (mal a' b') := by
  simp only [gleich, mal, Int.pow_add] at *; grind

/-- **Satz 14.2 (Rechengesetze für mal)** Vertauschungs- und Verbindungsgesetz gelten sogar
    für die Paare selbst, das Verteilungsgesetz bis auf die Schreibweise. -/
theorem mal_gesetze (a b c : Dez) :
    mal a b = mal b a ∧ mal (mal a b) c = mal a (mal b c) ∧
      gleich (mal a (plus b c)) (plus (mal a b) (mal a c)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [mal, Int.mul_comm a.z, Nat.add_comm a.k]
  · simp only [mal, Int.mul_assoc, Nat.add_assoc]
  · have h₁ := mal_schreibweise a a _ _ (refl a) (plus_kreuz b c)
    have h₂ := plus_kreuz (mal a b) (mal a c)
    have h₃ : gleich (mal a ⟨b.z * 10 ^ c.k + c.z * 10 ^ b.k, b.k + c.k⟩)
        ⟨(mal a b).z * 10 ^ (mal a c).k + (mal a c).z * 10 ^ (mal a b).k,
          (mal a b).k + (mal a c).k⟩ := by
      simp only [gleich, mal, Int.pow_add]; grind
    exact trans h₁ (trans h₃ (symm h₂))

/-- **Satz 14.3 (Komma verschieben)** Mal 10 rückt das Komma eine Stelle nach rechts:
    10 · 3,75 = 37,5. -/
theorem mal_zehn (z : Int) (k : Nat) : gleich (mal ⟨10, 0⟩ ⟨z, k + 1⟩) ⟨z, k⟩ := by
  simp only [gleich, mal]; grind

/-- **Satz 14.4 (Mal macht nicht immer größer)** Ist a kleiner als 1, so ist a · b kleiner
    als b, für jede positive Zahl b. Beispiel: 0,5 · 8 = 4. -/
theorem mal_nicht_immer_groesser (a b : Dez) (ha1 : kleiner a ⟨1, 0⟩)
    (hb : 0 < b.z) : kleiner (mal a b) b := by
  simp only [kleiner, mal] at *
  have hb' : 0 < b.z * 10 ^ b.k := Int.mul_pos hb (pot_pos _)
  have h := Int.mul_lt_mul_of_pos_right (by omega : a.z < 10 ^ a.k) hb'
  rw [Int.pow_add]
  have e₁ : a.z * b.z * 10 ^ b.k = a.z * (b.z * 10 ^ b.k) := by grind
  have e₂ : b.z * (10 ^ a.k * 10 ^ b.k) = 10 ^ a.k * (b.z * 10 ^ b.k) := by grind
  rw [e₁, e₂]; exact h

/-! ## 15 Teilen -/

/-- **Satz 15.1 (Beim Teilen das Komma in beiden Zahlen verschieben)** x ist genau dann das
    Ergebnis von a : b, wenn es das Ergebnis von (10 · a) : (10 · b) ist. So wird aus
    1,5 : 0,25 erst 15 : 2,5, dann 150 : 25. -/
theorem teilen_komma_verschieben (x a b : Dez) :
    gleich (mal x b) a ↔ gleich (mal x (mal ⟨10, 0⟩ b)) (mal ⟨10, 0⟩ a) := by
  simp only [gleich, mal, Nat.zero_add]
  constructor
  · intro h; grind
  · intro h
    apply Int.eq_of_mul_eq_mul_left (by decide : (10 : Int) ≠ 0)
    grind

/-- Hilfssatz: Jede Zehnerpotenz lässt beim Teilen durch 3 den Rest 1. -/
theorem pot_rest_drei (k : Nat) : (10 : Int) ^ k % 3 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Int.pow_succ, Int.mul_emod, ih]; decide

/-- **Satz 15.2 (Ein Drittel ist keine Dezimalzahl)** Keine Dezimalzahl ergibt mal 3 genau 1.
    1 : 3 = 0,333… bricht nicht ab; dafür braucht es Brüche (Block 5). -/
theorem drittel_keine_dezimalzahl : ¬ ∃ x : Dez, gleich (mal x ⟨3, 0⟩) ⟨1, 0⟩ := by
  intro ⟨x, h⟩
  simp only [gleich, mal, Nat.add_zero] at h
  have := pot_rest_drei x.k
  omega

end Dez
end Kern
