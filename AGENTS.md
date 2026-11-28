# Arbeidsdeling i matematikkprosjektet

AcerWin fordeler oppgavene, følger opp kjøringene og gjennomgår resultatene. Bevisforsøk og formalisering delegeres. Alle bruker sin egen klon av den felles GitHub-forken og tar utgangspunkt i samme commit for hver oppgave.

- cc1 bruker Codex med `gpt-6.2-sol` og `xhigh` til selvstendige bevisforsøk og uavhengig kontroll.
- cc2 bruker Codex med `gpt-6.2-sol` og `xhigh` til å formalisere bevisene i Lean og kjøre prosjektets Lean-kontroll.
- Claude på cc3 kan brukes til et selvstendig bevisforsøk. cc1 eller cc2 kontrollerer resultatet.
- Ikke bruk Antigravity (`agy`) i matematikkprosjektet.

Bruk oppgavegrener og overfør kode med Git. Kontroller den eksakte oppgave-ID-en, tidligere bidrag og eventuelle åpne innsendinger før en ny oppgave reserveres. Oppgi hvilke tidligere bevis som er brukt. Behold nøkler og reservasjonstoken utenfor Git.

I vanlige utviklingsprosjekter er cc1 backendvert og cc2 frontendvert. Rollefordelingen over gjelder matematikkarbeidet.

## Valg av neste problem

Når hele Sierpińskis 5/n-formodning er bevist, ser vi etter et åpent matematisk problem med en konkret praktisk anvendelse. Når vi vurderer en kandidat, beskriver vi hvem som kan bruke resultatet, og hva et bevis kan hjelpe dem med å gjøre.
