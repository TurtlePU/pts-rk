(** Static receivers for a processed head. Only the widths of its source
    typing, original and label tables enter the construction. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticTermTowerBounds
 ArithmeticFiniteSetActions ArithmeticIteratedEnvironmentBounds ArithmeticModelCarrier ArithmeticStandardProgressSetup ArithmeticDomainSyntax.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptRoundPropagation Require Bank Supply.
From ManuscriptFiringDomain Require Operand.
From ManuscriptPrincipalLambda Require Body.
From AgreementIntegration Require AgreementRebase.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn:=rename_term.
Local Abbreviation act:=ErasureFunctionViews.acted.
Local Abbreviation le G a b:=(derives G(Le a b)).
Definition seed(e:env):=Add(Add(e 0)(e 2))(e 4).
Definition raw_width e:=it 374(seed e).
Definition stage e:=it 36(raw_width e).
Definition width e:=Workspace.price(stage e).
Lemma prices G e:(le G(e 0)(seed e)*le G(e 2)(seed e)*le G(e 4)(seed e))%type.
Proof.
 pose(left:=ArithmeticAdditionCancellation.extend_right G(Add(e 0)(e 2))(e 4)).
 exact(transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G(e 0)(e 2))left,
 transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G(e 0)(e 2))left,ArithmeticDigitBounds.extend_left G(Add(e 0)(e 2))(e 4)).
Qed.
Lemma raw_in G e:le G(e 2)(raw_width e).
Proof. exact(transitive _ _ _ _ (snd(fst(prices G e)))(ArithmeticTermTowerBounds.increasing 374 G(seed e))). Qed.
Lemma to_stage G e:le G(seed e)(stage e).
Proof. apply(ArithmeticTermTowerBounds.increasing 410). Qed.
Lemma to_width G e:le G(stage e)(width e).
Proof. apply(ArithmeticTermTowerBounds.increasing 256). Qed.
Lemma raw_ren e f:rn f(raw_width e)=raw_width(act f e).
Proof. unfold raw_width;rewrite ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Lemma stage_ren e f:rn f(stage e)=stage(act f e).
Proof. unfold stage;rewrite ArithmeticTermTowerBounds.iterate_rename,raw_ren;reflexivity. Qed.
Lemma width_ren e f:rn f(width e)=width(act f e).
Proof. unfold width,Workspace.price;rewrite ArithmeticTermTowerBounds.iterate_rename,stage_ren;reflexivity. Qed.
Record bank G (e p:env):Type:={
 old:derives G(Body.models e);source:derives G(model(e 2)(e 3)(Succ(e 2)));
 raw:derives G(model(raw_width e)(p 0)(Succ(raw_width e)));
 temporary:derives G(TypingProgram.model(stage e)(p 0)(Succ(raw_width e))(p 1));
 six:derives G(TypingProgram.model(width e)(p 0)(Succ(raw_width e))(p 2));
 labels:derives G(CertificateLabels.model(width e)(p 3))
}.
Arguments old {_ _ _}. Arguments source {_ _ _}. Arguments raw {_ _ _}.
Arguments temporary {_ _ _}. Arguments six {_ _ _}. Arguments labels {_ _ _}.
Lemma move G J f e p (m:moves G J f)(B:bank G e p):bank J(act f e)(act f p).
Proof.
 destruct B as [o src r s d l];constructor;
 first[pose proof(m _ o)as h;rewrite Body.models_ren in h;exact h
 |pose proof(m _ src)as h;rewrite model_rename in h;exact h
 |pose proof(m _ r)as h;rewrite model_rename in h;cbn [rename_term]in h;rewrite !raw_ren in h;exact h
 |pose proof(m _ s)as h;rewrite model_ren in h;cbn [rename_term]in h;rewrite stage_ren,raw_ren in h;exact h
 |pose proof(m _ d)as h;rewrite model_ren in h;cbn [rename_term]in h;rewrite width_ren,raw_ren in h;exact h
 |pose proof(m _ l)as h;rewrite Operand.label_ren,width_ren in h;exact h].
Qed.
Definition staged G e p op xs(B:bank G e p)(r:derives G(fact(p 1)(Succ(stage e))op xs)):derives G(fact(p 2)(Succ(width e))op xs):=
 AgreementRebase.store _ _ _ _ _ _ _ _ _ _ _ (raw B)(raw B)(reflexive _ _)(temporary B)(six B)(to_width G e)r.
Definition original G e p op xs(B:bank G e p)(r:derives G(fact(e 3)(Succ(e 2))op xs)):derives G(fact(p 0)(Succ(raw_width e))op xs):=
 ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (raw_in G e)(source B)(raw B)r.
Lemma paired G e p n D E c s h T g (B:bank G e p)(r:derives G(CertificateLabels.paired(e 4)(e 5)(e 0)(e 1)n D E c s h T g)):
 derives G(CertificateLabels.paired(width e)(p 3)(width e)(p 2)n D E c s h T g).
Proof.
 pose(cap:=transitive _ _ _ _ (to_stage G e)(to_width G e)).
 apply and_intro.
 - eapply AgreementRebase.store;[exact(source B)|exact(raw B)|exact(raw_in _ _)|exact(and_left _ _ _(old B))|exact(six B)|
   exact(transitive _ _ _ _(fst(fst(prices G e)))cap)|exact(and_left _ _ _ r)].
 - eapply(Bank.copy_fact _ CertificateLabels.program);[exact(transitive _ _ _ _(snd(prices G e))cap)|apply reflexive|
   apply ArithmeticStandardProgressSetup.included_identity|exact(and_right _ _ _(old B))|exact(labels B)|exact(and_right _ _ _ r)].
Qed.
Definition kinds i:=match i with 2=>Supply.labels|_=>Supply.typing end.
Definition levels e i:=match i with 0=>stage e|_=>width e end.
Lemma allocate G e Z (orig:derives G(Body.models e))(src:derives G(model(e 2)(e 3)(Succ(e 2))))
 (use:forall J f,moves G J f->forall p,bank J(act f e)p->
 (forall i,i<4->le J(p i)(Supply.price(width(act f e))))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Supply.open_one Supply.raw G(raw_width e)Zero Zero);intros J f m P cp raw0.
 change(derives J(model(rn f(raw_width e))P(Succ(rn f(raw_width e)))))in raw0.
 rewrite raw_ren in raw0,cp.
 eapply(Supply.collect 3 J kinds(levels(act f e))(raw_width(act f e))P);intros I g l a ready.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;pose(both:=Supply.join _ _ _ _ _ m l).
 pose(ef:=act(fun j=>g(f j))e);pose(p:=fun j=>nth j[rn g P;a 0;a 1;a 2]Zero).
 assert(raw2:rn g(raw_width(act f e))=raw_width ef)by(unfold raw_width,seed,ef,acted;rewrite ArithmeticTermTowerBounds.iterate_rename;cbn [rn];rewrite !rename_term_comp;reflexivity).
 assert(st:rn g(stage(act f e))=stage ef)by(unfold stage;rewrite ArithmeticTermTowerBounds.iterate_rename,raw2;reflexivity).
 assert(wi:rn g(width(act f e))=width ef)by(unfold width,Workspace.price;rewrite ArithmeticTermTowerBounds.iterate_rename,st;reflexivity).
 apply(use I _ both p).
 - constructor.
   + pose proof(both _ orig)as t;rewrite Body.models_ren in t;exact t.
   + pose proof(both _ src)as t;rewrite model_rename in t;exact t.
   + pose proof(l _ raw0)as t;rewrite model_rename in t;cbn [rn]in t;rewrite !raw2 in t;exact t.
   + pose proof(snd(ready 0 ltac:(lia)))as t;unfold Supply.real,RoundLogic.mapped,levels,kinds in t;rewrite st,raw2 in t;exact t.
   + pose proof(snd(ready 1 ltac:(lia)))as t;unfold Supply.real,RoundLogic.mapped,levels,kinds in t;rewrite wi,raw2 in t;exact t.
   + pose proof(snd(ready 2 ltac:(lia)))as t;unfold Supply.real,RoundLogic.mapped,levels,kinds in t;rewrite wi in t;exact t.
 - intros [|[|[|[|i]]]] small;try lia.
   + pose proof(l _ cp)as d;change(le I(rn g P)(Supply.price(rn g(raw_width(act f e)))))in d;rewrite raw2 in d.
     eapply transitive;[exact d|];apply ArithmeticIteratedEnvironmentBounds.capacity_monotone;exact(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 36 I(raw_width ef))(to_width I ef)).
   + pose proof(fst(ready 0 ltac:(lia)))as d;change(le I(a 0)(Supply.price(rn g(stage(act f e)))))in d;rewrite st in d.
     eapply transitive;[exact d|];apply ArithmeticIteratedEnvironmentBounds.capacity_monotone,to_width.
   + pose proof(fst(ready 1 ltac:(lia)))as d;change(le I(a 1)(Supply.price(rn g(width(act f e)))))in d;rewrite wi in d;exact d.
   + pose proof(fst(ready 2 ltac:(lia)))as d;change(le I(a 2)(Supply.price(rn g(width(act f e)))))in d;rewrite wi in d;exact d.
Qed.
Print Assumptions allocate.
