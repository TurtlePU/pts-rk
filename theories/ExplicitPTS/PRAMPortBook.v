From Stdlib Require Import Arith.PeanoNat List.
From PTSrk.ExplicitPTS Require Import NetBootFields NetVerifier RAMIntegratedVerifier
 RAMGeneratorBridge RAMPortGraph PRAMFiniteAlphabet PRAMVerifierBaseRules PRAMPortAlphabet
 NetPortVerifier PRAMPortSerial.
Import ListNotations.
Set Universe Polymorphism.
Definition parameters a mode c:=root a mode c Parameters.
Definition source a mode c:=root a mode c Source.
Definition scripts a mode c:=[parameters a mode c;source a mode c].
Definition bound a mode c:=PRAMVerifierBaseRules.bound(scripts a mode c)+12+9+c.
Lemma sealed_roots a mode c:Forall sealed(scripts a mode c).
Proof. constructor;[apply emitter_sealed;exact(proj1(proj2(pre_valid c)))|constructor;[apply emitter_sealed;exact(proj1(proj2(job_valid a mode)))|constructor]]. Qed.
Theorem signature a mode c:rules_well_formed NetPortVerifier.positive NetPortVerifier.arity
 (PRAMPortSerial.rules a mode c)(bound a mode c).
Proof. apply NetPortVerifier.checked,PRAMVerifierBaseRules.signature,sealed_roots. Qed.
Definition symbols a mode c:=principals(parameters a mode c)(source a mode c).
Lemma supported a mode c p n g:PRAMPortSerial.rules a mode c p n=Some g->
 In p(symbols a mode c)/\In n(symbols a mode c).
Proof. apply PRAMPortAlphabet.cover,PRAMVerifierBaseRules.support,sealed_roots. Qed.
Definition book a mode c:=PRAMFiniteAlphabet.book(PRAMPortSerial.rules a mode c)(symbols a mode c).
Definition alphabet a mode c:=PRAMFiniteAlphabet.alphabet(PRAMPortSerial.rules a mode c)(symbols a mode c).
Theorem lookup a mode c p n g:In(p,n,g)(book a mode c)<->PRAMPortSerial.rules a mode c p n=Some g.
Proof. apply PRAMFiniteAlphabet.lookup,supported. Qed.
Theorem installed a mode c p n g:PRAMPortSerial.rules a mode c p n=Some g->
 In p(alphabet a mode c)/\In n(alphabet a mode c)/\forall s,In s(graph_symbols g)->In s(alphabet a mode c).
Proof. exact(PRAMFiniteAlphabet.installed (PRAMPortSerial.rules a mode c)(symbols a mode c)(supported a mode c)p n g). Qed.
