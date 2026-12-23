# Hinweise für Claude

Überblick und Bauanleitung in [README.md](README.md). Diese Datei hält fest, was dort nicht
steht oder sich leicht übersehen lässt.

## Herkunft

Am 23.12.2026 aus dem deutschen Teil von `NgarumaVTC/math` herausgelöst, mit Historie.
Seitdem eigenständig: Nichts wird mehr für Tanzania übersetzt, und der Stoff darf weit über
das hinausgehen, was eine Berufsschule braucht. Werkzeug (Präambel, Layouts, Skripte,
wortlose Hilfsmittel) liegt im Nachbar-Repo `learning-tools`, gefunden über `TOOLS`
(Standard `../learning-tools`).

## Öffentlich

Das Repo ist öffentlich. Das private Nachhilfe-Repo daneben hält Schülerinnen, Schule,
Verein, Eltern, Termine, Abrechnung und fremdes Material.

- Keine Namen von Schülerinnen, Eltern, Lehrkräften oder Verwandten, keinen Schulnamen, keinen
  Wohnort. Im Text heißt es „eine Schülerin der 6. Klasse“, „die Mutter“, „die Lehrerin“.
- Bezugsgröße ist „Gymnasium Schleswig-Holstein, Fachanforderungen 2024“ bzw. „das
  schulinterne Fachcurriculum“, ohne die Schule zu nennen.
- Keine Links ins private Repo und keine lokalen Pfade. Was dort liegt, wird als
  „(nicht öffentlich)“ erwähnt, nicht verlinkt.
- `check_private.py` aus learning-tools prüft das, Sperrlisten laut `.check-private`. Vor
  jedem Commit läuft es als Hook (`git config core.hooksPath .githooks`). Meldet es etwas,
  wird umformuliert, nicht die Sperrliste gekürzt.
- Fremdes Material (Lehrpläne, Schulbücher, Abituraufgaben) kommt nicht hierher, nur Verweise.

## Sprache

- Alles Gesetzte ist **deutsch**. Deutsche Anführungszeichen „…“, Komma als Dezimaltrennung
  (`$3{,}58$`).
- Pfade, Ordner- und Dateinamen, Skript-Schalter und Make-Ziele bleiben **englisch**, wie
  beim Umzug übernommen. Seit 23.12.2026 ohne Sprachendung: `praeambel.tex` setzt ohne
  `.en`/`.sw` im Dateinamen deutsch, `cut_out.py` ebenso.
- LaTeX-Makros (`\blattkopf`, `\aufgabe`, `\knickkante`) und Farbnamen sind deutsch.
- Die Begriffsliste `basics/glossary/glossary.tsv` braucht es hier nur noch für die Fach-IDs
  der Lernkarten und die wenigen Blätter mit `\begriff`.

## Veröffentlichen

Nur auf https://www.ramge-pm.de/mathe/, nur deutsch, nur was in `www/release.list` steht
(`make publish`, über `www-publish` aus homelab). Die Liste ist einsprachig: Quelle, Zielname,
Titel; Dateien aus learning-tools mit `tools:`.

## Schrift

Ausschließlich Latin Modern, gesetzt mit `lualatex` über `praeambel.tex` aus learning-tools (`tex/`). `make test`
darf nur `lmroman*`, `latinmodern-math`, `lmmono*` und bei `pdflatex` `lm*.pfb` melden.
Taucht etwas anderes auf, ist eine fremde Schrift hereingerutscht: melden, nicht
stillschweigend ersetzen. `curricula/primary/notes.tex` ist ein Org-Export, aber mit
`\input{praeambel}`; wie er neu erzeugt wird, steht im Kopf von `notes.org`.

## Satz-Dateien (learning-tools, `tex/`)

`praeambel.tex` lädt jedes Dokument. `arbeitsblatt.tex` (Aufgaben links, Lösungen rechts,
senkrechte Knickkante) und `loesung-unten.tex` (Lösung unter `\knickkante` oder mit
`\loesungsseite` auf der Rückseite) **schließen sich aus**. Dazu `fusszeile.tex`,
`raster.tex`, `lernkarten.tex`, `karteikarten.tex`, `chili.tex`.
`begriffe.tex` mit `begriffe.lua` liest die Begriffsliste (`\begriff`, `\begriffstabelle`,
`\prueftabelle`; nur `lualatex`). Linien in deren `longtable` nur als `\arrayrulecolor` +
`\hline`: ein `\noalign{\color…\hrule}` nahm der Prüfliste jeden Seitenumbruch.
`kartendaten.tex` mit `kartendaten.lua` liest die Attribute der Lernkarten aus
`flashcards/cards.tsv` und `schedule.tsv` (`\kartenstufe`, `\kartenfach`; nur `lualatex`);
`lernkarten.tex` und `karteikarten.tex` laden es.

Gefunden werden sie über `TEXINPUTS` aus dem `Makefile`: `\input{praeambel}`, keine relativen
Pfade. Kein Blatt darf so heißen wie eine Datei in `tex/` von learning-tools.
Änderungen dort betreffen auch `NgarumaVTC/math`: dort mitbauen.

## Blätter

- Ein Ordner je Blatt, darin `.tex`, `.pdf` und `notes.org`. `make` findet jedes `.tex`
  von allein.
- Jede `notes.org` beginnt mit `#+title:` und `#+author:`, hat eine Lede vor der ersten
  Überschrift und endet mit `* Herkunft` (woher, mit Datum). Gebaute Blätter haben
  `* Erprobt` — nur, was in der Stunde tatsächlich passiert ist.
- Höchstens drei Aufgaben je Stundenblatt, sonst `…-a` und `…-b`. Passen Aufgabe und Lösung
  nicht bequem auf eine Seite, `\loesungsseite` statt quetschen: Schreibraum geht vor
  Blattzahl. Mehr Stoff bekommt `\zeitplan` und `\sollbruchstelle`.
- Jeder Aufgabenzettel bekommt das schwache 5-mm-Raster (`raster.tex`).
- Die Merkblätter in `basics/` sind zugleich Kapitel von `basics/book/basics-book.tex`:
  Weiche `\ifdefined\imbuch\else … \fi`, eine Zeile `\kapitel` im Buch, Pakete auch in dessen
  Präambel.
- Lernkarten: `\karte{ID}{Frage}{Antwort}` im Faltblatt, die Attribute (Fach, Leitidee,
  Thema; Klasse, Modul, Woche je Schulart) nur in `flashcards/cards.tsv` und
  `schedule.tsv`, nie in der Quelle. IDs (auch Nachträge `K0109.1`) vergibt
  `ids.py` aus learning-tools (`flashcards/`), `--check` prüft auch die Tabellen; die
  Ausschneidebögen erzeugt dessen `cut_out.py`, nicht von Hand ändern. Die Kartenliste
  ist seit 23.12.2026 unabhängig von der in `NgarumaVTC/math`; gleiche IDs bedeuten nichts.
- Die zehn Fehler aus `teaching/error-catalogue/` heißen **F1 bis F10**, nie nach ihrem Rang.

## Zwei Fallen beim Setzen

`\checkmark` gibt es nur in Latin Modern Math: im Textmodus fällt es still weg (Log:
`Missing character`). Im Fließtext ausschreiben.

Eine `tabular` in `\merkkasten` oder `\aufgabe` muss `2\tabcolsep` ≈ 4,2 mm zwischen je zwei
Spalten mitrechnen. Aufgabenspalte 114 mm, Merkkasten 104 mm.

## PDFs im Git

Gebaute PDFs werden committet. `make` ohne Ziel baut alles, aber dank `SOURCE_DATE_EPOCH`
für committete Quellen byte-gleich. Erst die Quelle committen, dann bauen und das PDF
getrennt committen, sonst trägt die Fußzeile den Hash mit „+“.

## Werkzeuge

NixOS: Was nicht im Pfad liegt, gibt es meist über `nix shell nixpkgs#poppler-utils -c …`.
