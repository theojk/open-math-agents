# Sierpińskis 5/n-formodning – status ved pause 28. november 2026

Målet er å bevise den opprinnelige formodningen i Lean eller å finne et Lean-verifisert moteksempel. H2 og hovedformodningen er fortsatt åpne. Prosjektmappen er `C:\math\sierpinski-h2` og Git-grenen er `math/sierpinski-h2` i `theojk/open-math-agents`.

## Dette har Lean kontrollert

Skriv et gjenværende primtall som $p=1+278460t$. Vi skal finne positive heltall $x,y,z$ slik at $5/p=1/x+1/y+1/z$.

- Alle primtallsindekser og alle $t$ med $\gcd(t,43890)=1$ har en oppsplitting. [Beviset for disse indeksene](SierpinskiPrimeIndexCover.lean).
- Hvis $t=qr$ der $q,r$ er primtall, finnes oppsplittingen også når $q=r$. Lean kontrollerte 207 polynomidentiteter for restklasser og 31 eksplisitte løsninger for små indekser. [Beviset for to primfaktorer](SierpinskiSemiprimeIndexCover.lean).
- Hvis $t=q^e$ der $q$ er et primtall, gjelder resultatet for enhver naturlig eksponent $e$. En gjenværende indeks må ha formen $t=qrw$ med $w>1$. Paret $q,r$ består enten av to forskjellige primtall fra $\{2,3,5,7,11,19\}$ eller av $19$ og $23$. Faktoren $w$ kan være delelig med $q$ eller $r$. [De 16 faktorparene og beviset for primtallspotenser](SierpinskiIndexFactorSupport.lean).

Lean har også kontrollert at både hovedformodningen og H2 er ekvivalente med sine gjenværende tilfeller blant disse faktorparene. Navnene på setningene er `universal_iff_factored_index` og `h2_iff_factored_index`. Kontrollen på cc2 brukte `--trust=0` og rapporterte bare `propext`, `Classical.choice` og `Quot.sound`. [Koblingen til hovedformodningen og H2](SierpinskiFactoredIndexReduction.lean).

## Arbeidet som gjenstår

For hvert av de 16 parene har vi undersøkt $p=1+278460dR$, der $d=qr$. [Data for alle faktorparene](sierpinski_factor_pair_candidates.json) inneholder 801 polynomidentiteter og de små unntakstilfellene. [Kontrollprogrammet](sierpinski_check_factor_pairs.py) har kontrollert identitetene koeffisient for koeffisient og sjekket restklassene med heltallsaritmetikk. Lean-formaliseringen av denne tabellen gjenstår.

For 15 av de 16 parene dekker tabellen alle tilfeller der $R$ er innbyrdes primisk med modulen i parets siste trinn. Tabellen dekker også alle primtall $R$ for disse 15 parene. For $d=437=19\cdot23$ gjenstår $R\equiv39139,83029,89959\pmod{99330}$ under samme forutsetninger. Kontrollprogrammet sjekker denne restlisten eksplisitt.

## Gjenopptakelse

1. Kjør `python research/sierpinski_check_factor_pairs.py` fra prosjektroten. Forvent 801 identiteter, 16 par og SHA-256 `e338c37d6bd05749bc0efd7d42f464e50cc2ebec0407e6188eade8adf0c8898c`.
2. Bruk restklassekontrollen i `SierpinskiSemiprimeIndexCover.lean` på den lagrede tabellen. For $d=437$ skal Lean kunne returnere enten en oppsplitting eller medlemskap i listen over tre restklasser.
3. Undersøk først $R=19^a23^b$ i denne siste grenen. De tre restklassene gir $R\bmod301\in\{9,254,261\}$. Et endelig søk i potensene til $19$ og $23$ modulo $301=7\cdot43$ traff ingen av dem. Dette gir et konkret neste Lean-lemma. Tilfellet med vilkårlig primtall $R$ er fremdeles åpent i denne grenen.

Claude på cc3 har førsteprioritet ved nye selvstendige bevisforsøk. cc1 brukes til uavhengig kontroll og cc2 til Lean. [Arbeidsdelingen](../AGENTS.md).
