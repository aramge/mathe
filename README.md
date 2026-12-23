# Mathematik — Merkblätter, Übungsblätter, Lernkarten

Material aus der Einzelnachhilfe am Gymnasium in Schleswig-Holstein: ganze Zahlen,
schriftliches Rechnen, Brüche, Dezimalzahlen, Prozente, Verhältnisse, Einheiten, Fläche und
Volumen, dazu Ansätze zu Algebra, Analysis und Stochastik. Alles in LaTeX für A4 gesetzt
und zum Ausdrucken gedacht.

Die fertigen Blätter stehen als PDF unter https://www.ramge-pm.de/mathe/.

## Bauen

Neben diesem Repo muss [learning-tools](https://github.com/aramge/learning-tools) liegen
(Präambel, Layouts, Skripte); anderswo: `make TOOLS=…`. Gesetzt wird mit `lualatex` in
Latin Modern.

- `make` baut alles, `make -j4` vier zugleich, `make basics` nur einen Ordner.
- `make test` zeigt die eingebetteten Schriften.
- `make check-private` prüft auf Privates. Einmal je Klon: `git config core.hooksPath .githooks`.

## Ordner

| Ordner | Inhalt |
|---|---|
| `basics/` | Grundlagen Klasse 5–7, je Thema Merkblatt, Übungen, Lernkarten; `basics/book/` als Band |
| `algebra/`, `calculus/`, `probability/` | weiterführender Stoff |
| `flashcards/` | Kartenliste `cards.tsv`, Plan `schedule.tsv`, Ausschneidebögen |
| `teaching/` | Didaktik: Fehlerkatalog, Lernmethoden, Merkblatt für Eltern |
| `curricula/` | eigene Übersichten über Lehrpläne (nur Verweise, keine Auszüge) |
| `aids/`, `templates/` | Taschenrechner-Notizen, Vorlagen |

© 2026 Axel Ramge, [CC BY-SA 4.0](LICENSE).
