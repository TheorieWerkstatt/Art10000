# Quellcode einfügen

Dieses Archiv ist **nur das GitHub-Gerüst**, kein vollständiger Beweisstand.

Kopiere die Originaldateien unverändert ins Repository-Stammverzeichnis:

- `Bridge.lean`, `MachinBounds.lean`, `Data.lean`, `ScaleBinary.lean`
- `MachinBlocks.lean`, `MachinBlockCerts.lean`, `MachinIntegerCerts.lean`, `Certificate.lean`
- `Art10000.lean` mit A03–A08 und den vier finalen Theoremen.

Achtung: Die finale Abschlussbrücke muss in `Art10000.lean` enthalten sein oder von dort importiert werden, bevor `Art10000Final.lean` sie mit `#check` abfragt. Bei getrennter Datei `Art10000Bridge.lean` stattdessen diese in `Art10000Final.lean` importieren. Keine doppelten Definitionen im Namespace verwenden.

Die Originaldatei `Pi10000Cert.lean` kann zusätzlich übernommen werden, wenn sie im Projekt vorhanden ist.

Danach lokal `lake update`, `lake exe cache get`, `lake build` ausführen. Die durch `lake update` erzeugte `lake-manifest.json` committen. Erst ein erfolgreicher GitHub-Actions-Lauf bestätigt den gesamten neuen Build.
