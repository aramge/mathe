/- Prüfung: Auf welchen Axiomen ruht jeder Satz? Erlaubt sind nur die drei Standardaxiome
   von Lean (propext, Quot.sound, Classical.choice); `sorryAx` darf nie auftauchen. -/
import Kern

open Kern

#print axioms wert_ziffern
#print axioms ziffern_ziffern
#print axioms ziffern_normiert
#print axioms ziffern_wert
#print axioms wert_null_anhaengen
#print axioms wert_addiere
#print axioms addiere_ziffern
#print axioms schriftlich_plus
#print axioms division_mit_rest
#print axioms division_eindeutig
#print axioms teile_richtig
#print axioms ziffer_des_quotienten
#print axioms tabelle_ablesen
#print axioms teile_ziffern
#print axioms schriftlich_geteilt

-- Beispiele: 478 + 356 (Einer zuerst) und 8574 : 7
#eval addiere 0 [8, 7, 4] [6, 5, 3]   -- [4, 3, 8] = 834
#eval teile 7 0 [8, 5, 7, 4]          -- ([1, 2, 2, 4], 6): 8574 = 7 · 1224 + 6
