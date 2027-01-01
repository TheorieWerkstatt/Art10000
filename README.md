# Art10000

[![DOI](https://zenodo.org/badge/github/1520915321.svg)](https://doi.org/10.5281/zenodo.25880912)

**Formale mathematische Fehleranalyse der endlichen Bruchreihe gegenüber \(\zeta(2)=\pi^2/6\), auf Grundlage des P10000-Zertifikats.** Die Beweise sind für Lean 4 mit Mathlib ausgelegt und sollen durch den GitHub-Build reproduzierbar geprüft werden.

## Ziel

Art10000 verbindet eine exakte rationale Einschließung von \(\pi^2/6\) mit einer beweisbaren Restfehlerschranke für die endliche Bruchreihe

\[
S_m=\sum_{k=1}^{m}\frac{1}{k^2},\qquad R_m=\zeta(2)-S_m,\qquad m\geq1.
\]

## Grundlage: P10000

Das zugrunde liegende Zertifikat liefert für die natürliche Zahl `certK`:

\[
\mathrm{certK}\leq25\pi\,10^{10000}<\mathrm{certK}+1.
\]

Damit werden die rationalen Art10000-Grenzen definiert als

\[
L_A=\frac{\mathrm{certK}^2}{3750\,10^{20000}},\qquad
U_A=\frac{(\mathrm{certK}+1)^2}{3750\,10^{20000}}.
\]

Es gilt

\[
L_A\leq\frac{\pi^2}{6}<U_A.
\]

Die **exakte** Intervallbreite ist

\[
\Delta_A=U_A-L_A=\frac{2\,\mathrm{certK}+1}{3750\,10^{20000}}.
\]

Zusätzlich wird die rationale Schranke \(\Delta_A<\frac{419}{10000}\,10^{-10000}\) behandelt.

## Beweisaufbau

- **A03–A04:** Positivität und Übertragung der P10000-Einschließung auf \(\pi^2/6\).
- **A05:** Rationale Intervallgrenzen, exakte Breite und obere Breitenschranke.
- **A07:** Trigonometrische und polynomiale Herleitung der Basler Identität \(\zeta(2)=\pi^2/6\).
- **A08:** Einschließung der Partialsummen und Restfehler.
- **Abschlussbrücke:** Instanziierung der allgemeinen Aussagen mit dem echten `certK` und `P10000_zertifiziert`.

Für \(m\geq1\) ist die angestrebte zertifizierte Restfehlerschranke

\[
0<R_m<U_A-L_A\,\frac{2m(2m-1)}{(2m+1)^2}.
\]

## Formale Prüfung

Die zentralen Abschluss-Theoreme heißen:

- `Art10000_final_rational_bounds`
- `Art10000_final_interval_width`
- `Art10000_final_interval_width_sharp`
- `Art10000_final_tail_error`

Für die Reproduktion im Lean-Projekt:

```bash
lake exe cache get
lake build
```

Axiomabhängigkeiten lassen sich in Lean mit `#print axioms` für die vier Haupttheoreme ausgeben. **Ein grüner Build und die tatsächliche Axiomausgabe sind die maßgeblichen Prüfnachweise; diese README ersetzt sie nicht.**

## Projektgrundsatz

Keine Gleitkomma-Näherung wird als mathematischer Beweis ausgegeben. Die Intervallgrenzen sind rational definiert, die Schlussfolgerungen werden in Lean formalisiert. Die bestehenden Definitionen und Theoremnamen von P10000 bleiben unverändert.

## Bezug

P10000-Repository: [TheorieWerkstatt/Pi10000Cert](https://github.com/TheorieWerkstatt/Pi10000Cert).

Öffentliche, nichtkommerzielle Veröffentlichung zur nachvollziehbaren mathematischen Prüfung und fachlichen Diskussion.
