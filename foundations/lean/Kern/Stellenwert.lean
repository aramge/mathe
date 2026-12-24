/-
  Block 1, Teil 1: Stellenwert.

  Ausgangspunkt sind die natürlichen Zahlen von Lean (`Nat`): 0 ist eine Zahl, und zu jeder
  Zahl n gibt es den Nachfolger n + 1 (Peano). Addition, Multiplikation, Division mit Rest
  sind darauf rekursiv definiert. Mehr wird nicht vorausgesetzt, auch keine Bibliothek.

  Eine Ziffernfolge schreiben wir als Liste, die *Einerstelle zuerst*:
  [3, 2, 1] ist die Zahl 123. So ist die erste Stelle immer die Einerstelle, und die
  Rechnungen laufen von rechts nach links, wie auf dem Papier.
-/
namespace Kern

/-- Wert einer Ziffernfolge (Einer zuerst): `wert [d₀, d₁, d₂] = d₀ + 10·d₁ + 100·d₂`. -/
def wert : List Nat → Nat
  | [] => 0
  | d :: ds => d + 10 * wert ds

/-- Jede Stelle ist eine Ziffer 0 … 9. -/
def Ziffern (ds : List Nat) : Prop := ∀ d ∈ ds, d < 10

/-- Keine führende Null: die höchste Stelle ist nicht 0. Die Zahl 0 ist die leere Folge. -/
def Normiert (ds : List Nat) : Prop := ∀ h, ds.getLast? = some h → h ≠ 0

/-- Die Ziffern einer Zahl, Einer zuerst: Rest bei Division durch 10, dann weiter mit dem
    Quotienten. -/
def ziffern (n : Nat) : List Nat :=
  if h : n = 0 then [] else n % 10 :: ziffern (n / 10)
termination_by n
decreasing_by omega

theorem ziffern_null : ziffern 0 = [] := by
  unfold ziffern; simp

theorem ziffern_pos {n : Nat} (h : n ≠ 0) : ziffern n = n % 10 :: ziffern (n / 10) := by
  rw [ziffern]; simp [h]

/-- **Satz 1.1** Die Ziffern einer Zahl ergeben wieder die Zahl. -/
theorem wert_ziffern (n : Nat) : wert (ziffern n) = n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases h : n = 0
    · subst h; simp [ziffern_null, wert]
    · rw [ziffern_pos h, wert, ih (n / 10) (by omega)]
      omega

/-- **Satz 1.2** Jede Stelle von `ziffern n` ist eine Ziffer. -/
theorem ziffern_ziffern (n : Nat) : Ziffern (ziffern n) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases h : n = 0
    · subst h; simp [ziffern_null, Ziffern]
    · rw [ziffern_pos h]
      intro d hd
      simp only [List.mem_cons] at hd
      rcases hd with hd | hd
      · omega
      · exact ih (n / 10) (by omega) d hd

theorem normiert_cons {d : Nat} {ds : List Nat} (h : Normiert ds) (hd : ds = [] → d ≠ 0) :
    Normiert (d :: ds) := by
  intro x hx
  cases ds with
  | nil => simp at hx; subst hx; exact hd rfl
  | cons e es =>
    apply h x
    simpa [List.getLast?_cons_cons] using hx

/-- **Satz 1.3** `ziffern n` hat keine führende Null. -/
theorem ziffern_normiert (n : Nat) : Normiert (ziffern n) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases h : n = 0
    · subst h; simp [ziffern_null, Normiert]
    · rw [ziffern_pos h]
      apply normiert_cons (ih (n / 10) (by omega))
      intro he
      have : n / 10 = 0 := by
        have := wert_ziffern (n / 10); rw [he, wert] at this; omega
      omega

theorem normiert_tail {d : Nat} {ds : List Nat} (h : Normiert (d :: ds)) : Normiert ds := by
  intro x hx
  cases ds with
  | nil => simp at hx
  | cons e es => exact h x (by simpa [List.getLast?_cons_cons] using hx)

theorem wert_pos_of_normiert {ds : List Nat} (hz : Ziffern ds) (hn : Normiert ds)
    (hne : ds ≠ []) : wert ds ≠ 0 := by
  induction ds with
  | nil => exact absurd rfl hne
  | cons d ds ih =>
    cases ds with
    | nil =>
      have := hn d (by simp); simp [wert]; omega
    | cons e es =>
      have := ih (fun x hx => hz x (List.mem_cons_of_mem _ hx)) (normiert_tail hn) (by simp)
      simp only [wert] at this ⊢; omega

/-- **Satz 1.4 (Eindeutigkeit)** Eine Ziffernfolge ohne führende Null ist die einzige
    Darstellung ihrer Zahl: Wer Ziffern hinschreibt, schreibt genau `ziffern` ihres Werts. -/
theorem ziffern_wert {ds : List Nat} (hz : Ziffern ds) (hn : Normiert ds) :
    ziffern (wert ds) = ds := by
  induction ds with
  | nil => simp [wert, ziffern_null]
  | cons d ds ih =>
    have hd : d < 10 := hz d (by simp)
    have hz' : Ziffern ds := fun x hx => hz x (List.mem_cons_of_mem _ hx)
    have hpos : wert (d :: ds) ≠ 0 := wert_pos_of_normiert hz hn (by simp)
    rw [ziffern_pos hpos]
    have h1 : wert (d :: ds) % 10 = d := by simp only [wert]; omega
    have h2 : wert (d :: ds) / 10 = wert ds := by simp only [wert]; omega
    rw [h1, h2, ih hz' (normiert_tail hn)]

/-- **Satz 1.5 (Null anhängen)** Eine Null als neue Einerstelle macht die Zahl zehnmal so
    groß. -/
theorem wert_null_anhaengen (ds : List Nat) : wert (0 :: ds) = 10 * wert ds := by
  simp [wert]

/-- **Satz 1.6 (Führende Null streichen)** Eine Null als höchste Stelle ändert den Wert nicht:
    0123 ist 123. -/
theorem wert_fuehrende_null (ds : List Nat) : wert (ds ++ [0]) = wert ds := by
  induction ds with
  | nil => simp [wert]
  | cons d ds ih => simp [wert, ih]

end Kern
