(** Issue a request on the actual operand mark captured at an original
    application, after any number of typed binder introductions. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticDomainSyntax ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedDeclarationTransport ArithmeticSelectedProductRoot ArithmeticSelectedProductPrefix
 ArithmeticRankedLookupInterfaces ArithmeticTypingOffsetParameters ArithmeticFusedSelectedContext ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedQueryLambda
 ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyChoice ArithmeticOccurrenceRouteAlternatives ArithmeticOccurrenceCopyDescent ArithmeticOriginalApplicationOccurrences
 ArithmeticWorkerBodyLabelledLambda ArithmeticVariableIndexObservation ArithmeticParallelHistorySortAgreement ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticCapturedBetaEndpoint ArithmeticSourceStageSelection ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
From PTSrk.SelfConsistency Require Import ArithmeticTypedOffsetPrefix ArithmeticFusedSelectedTypedMarkQuery ArithmeticFusedOccurrenceCopyHead ArithmeticFusedPathDeclarationSelectedCall ArithmeticFusedPathDeclarationProductReceipt ArithmeticFusedSelectedTypedMarkRegister ArithmeticFusedSelectedTypedMarkLookup ArithmeticFusedSelectedTypedMarkWitness ArithmeticFusedSelectedIndexedPosition ArithmeticFusedSelectedPathLambda ArithmeticFusedSelectedOffsetReading ArithmeticFusedOccurrenceCopyCanonicalQuery ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedSelectedOperandLookup ArithmeticFusedOccurrenceCopyInterface ArithmeticSelectedLambdaComparison ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticRankedCompactRows ArithmeticFusedOccurrenceCopyRequests ArithmeticRankStampWitness ArithmeticRankedRedexCases ArithmeticFusedOccurrenceCopyInduction ArithmeticSelectedStampProgram ArithmeticRankStampNodes.
Module ArithmeticFusedPathDeclarationSelectedQuery.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation pos:=ArithmeticFusedSelectedContext.position. Local Abbreviation ctx:=ArithmeticFusedSelectedContext.state. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation root:=ArithmeticSelectedProductRoot.root. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation picked:=ArithmeticFusedOccurrenceCopyChoice.picked. Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp). Local Abbreviation var:=(unary TVar).
Local Abbreviation typed:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation num:=ArithmeticWorkerBodyLabelledLambda.number.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Ltac field H:=first[exact H|exact(and_left _ _ _ H)|let q:=constr:(and_right _ _ _ H) in field q].
Definition named G P (b:fs) N E k t T z (M:derives G(conditions P))(C:derives G(cm b))(ch:derives G(picked b k t))(ty:derives G(typed P N E t T))
 (go:forall J f c,mv G J f->derives J(Eq(rn f t)(var c))->
 derives J(num(rename_parameters f P)c(rn f k))->derives J(rename_formula f z)):derives G z.
Proof.
 eapply (ArithmeticOccurrenceRouteAlternatives.open_branch ArithmeticFusedOccurrenceCopyChoice.language G true b k t Zero Zero Zero _ ch).
 intros J f s m _ name;pose (Y:=rename_parameters f P).
 pose proof(m _ M)as mm;rewrite conditions_rename in mm.
 pose proof(m _ ty)as tt0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in tt0.
 assert (tt1:derives J(typed Y(rn f N)(rn f E)(var(s 0))(rn f T))) by
 (eapply ArithmeticFactTransport.transport;[|exact tt0];repeat first[split|exact tt|apply eq_reflexivity|eapply and_left;exact name]).
 pose (nn:=and_right _ _ _ name).
 eapply (ArithmeticVariableIndexObservation.observe J Y(rn f N)(rn f E)(s 0)(rn f T)_ mm tt1);intros K g j mg natj.
 pose proof (mg _ tt1)as typ;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in typ.
 pose proof (mg _ mm)as mk;rewrite conditions_rename in mk.
 pose proof (mg _ (m _ (and_left _ _ _ C)))as model;rewrite !ArithmeticCheckerFacts.model_rename in model.
 assert (stored:derives J(ArithmeticCheckerFacts.fact(rn f(b 1))(Succ(rn f(b 0))) Natural [s 0;rn f k])) by exact nn.
 pose proof(mg _ stored)as natk;rewrite ArithmeticCheckerFacts.fact_rename in natk.
 pose (W:=rename_parameters g Y);pose (eq:=ArithmeticParallelHistorySortAgreement.number K (syntax_bound W)(syntax_table W)(rn g(rn f(b 0)))(rn g(rn f(b 1)))
 (rn g(s 0))(rn g(s 0))j(rn g(rn f k))(original_model _ _ mk)model(eq_reflexivity _ _)natj natk).
 assert(nat0:derives K(num W (rn g(s 0))(rn g(rn f k)))) by
 (eapply ArithmeticFactTransport.transport;[|exact natj];repeat first[split|exact tt|apply eq_reflexivity|exact eq]).
 rewrite ArithmeticDomainSyntax.rename_formula_comp;eapply(go K (fun i=>g(f i))(rn g(s 0))(ArithmeticSourceStageSelection.compose _ _ _ _ _ m mg)).
 - pose proof(mg (Eq(rn f t)(var(s 0)))(and_left _ _ _ name))as shape0;cbn[rename_formula]in shape0;rewrite ArithmeticArgumentPruning.unary_rename,rename_term_comp in shape0;exact shape0.
 - unfold W,Y in nat0;rewrite ArithmeticCapturedBetaEndpoint.model_comp,rename_term_comp in nat0;exact nat0.
Qed.
Local Abbreviation receipt:=ArithmeticFusedPathDeclarationProductReceipt.receipt. Local Abbreviation lookup:=ArithmeticFusedSelectedOperandLookup.motive.
Local Abbreviation rankmodel:=ArithmeticUniformStampObservers.models. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key.
Local Abbreviation request p n t l i j:=(key(ArithmeticFusedOccurrenceCopyShiftQuery.motive lookup)true p n t l i j).
Local Abbreviation reading:=ArithmeticFusedOccurrenceCopyInterface.reading. Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation pre:=ArithmeticTypedOffsetPrefix.state.
Local Abbreviation lam:=(binary TLam). Local Abbreviation srt:=(unary TSort). Local Abbreviation signed:=ArithmeticFusedSelectedTypedMarkWitness.signed.
Local Abbreviation anchor:=ArithmeticFusedSelectedIndexedPosition.anchor. Local Abbreviation model:=ArithmeticRankedRedexCases.model_at.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Ltac take m h law:=let e:=fresh in pose proof(m _ h)as e;rewrite law in e;exact e.
Definition grades_at G X n k C D A B g d N E fn x T o z b
 (mx:derives G(ready X))(root:derives G(receipt(obs X)n k C D A B g))(ch:derives G(cm b))
 (prefix:derives G(pre(prefixes X)(Succ n)C d E))(depth:derives G(Eq(Add(Succ n)d)N))(ix:derives G(Eq z(Add k d)))
 (origin:derives G(orig X N E fn x T o))(selected:derives G(picked b z fn)):derives G(grades(obs X)n D A B(o 2)(o 3)(o 4)(o 5)).
Proof.
 pose(fun0:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ origin)))).
 eapply(named G(obs X)b N E z fn(pi(o 0)(o 1))_(and_left _ _ _ mx)ch selected fun0);intros J f c m shape nat0;rewrite ArithmeticRankedLookupInterfaces.grades_ren.
 assert(num0:derives J(num(obs(ren f X))c(Add(rn f k)(rn f d))))by(eapply ArithmeticFactTransport.transport;[|exact nat0];repeat first[split|exact tt|apply eq_reflexivity|exact(m _ ix)]).
 eapply(ArithmeticFusedPathDeclarationSelectedCall.at_application J(ren f X)(rn f n)(rn f k)(rn f C)(rn f D)(rn f A)(rn f B)(rn f g)(rn f d)(rn f N)(rn f E)(rn f fn)(rn f x)(rn f T)(rr f o)c);
 first[exact num0|exact shape|exact(m _ depth)|take m mx ArithmeticSelectedStampLeaves.ready_ren|take m root ArithmeticFusedPathDeclarationProductReceipt.receipt_ren|
 take m prefix ArithmeticTypedOffsetPrefix.state_rename|take m origin ArithmeticOriginalApplicationOccurrences.origin_ren].
Qed.
Definition answer G X p n D u V l g hf A t B ca av cb bv a i b j
 (mx:derives G(ready X))(mp:derives G(rankmodel p))(room:derives G(Le(ArithmeticRankStampWitness.carrier(obs X))(p 1)))
 (ty:derives G(typed(obs X)n D u V))(mark:derives G(payload X n D u g l hf))(lambda:derives G(Eq u(lam A t)))
 (paid:derives G(grades(obs X)n D A B ca av cb bv))(ask:derives G(grades(obs X)n D A B a i b j))(actual:derives G(reading(src X)n u l av bv)):
 derives G(request p n u l i j).
Proof.
 pose(eq:=ArithmeticRankedLookupInterfaces.compare _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (and_left _ _ _ mx)paid ask(eq_reflexivity _ _)).
 pose(read:=ArithmeticFusedSelectedPathLambda.grades G(src X)n u l av bv i j actual(and_left _ _ _ eq)(and_right _ _ _ eq)).
 pose(row:=ArithmeticFusedSelectedTypedMarkRegister.register _ _ _ _ _ _ _ _ _ _ mx mp room ty mark).
 apply ArithmeticFusedOccurrenceCopyCanonicalQuery.at_lambda;eapply(ArithmeticFusedSelectedOffsetReading.register_row G(src X)(pars p)n n u l i j Zero g hf A t);
 [exact(and_left _ _ _ (and_right _ _ _ mx))|exact(and_left _ _ _ (and_right _ _ _ mp))|exact read|exact row|exact lambda].
Qed.
Definition at_anchor G X P w N E b c n x fn arg T o D A B g
 (mx:derives G(ready X))(root:derives G(receipt(obs X)(w 3)(w 4)(w 1)D A B g))(models:derives G(cm(box w)))(start:derives G(Eq(w 0)(Succ(w 3))))
 (local:derives G(anchor X P w N E b c n x))(origin:derives G(orig X N E fn arg T o))(selected:derives G(picked(box w)c fn)):
 derives G(grades(obs X)(w 3)D A B(o 2)(o 3)(o 4)(o 5)).
Proof.
 pose(st:=and_right _ _ _ local). pose(pre0:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ st))). pose(raised:=addition_left _ _ _ b start).
 assert(prefix:derives G(pre(prefixes X)(Succ(w 3))(w 1)b E)).
 {apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ pre0)];eqs|apply and_intro;[exact(and_left _ _ _ (and_right _ _ _ pre0))|apply and_intro;[|exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ pre0)))]]].
  eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ pre0)))];eqs. }
 eapply grades_at;[exact mx|exact root|exact models|exact prefix|eapply transitivity;[apply symmetry;exact raised|apply symmetry;exact(and_left _ _ _ st)]|
 exact(and_left _ _ _ local)|exact origin|exact selected].
Qed.
Theorem lambda G X P w p N E b c n x fn arg T o D V A t B g ca av cb bv hf
 (mx:derives G(ready X))(root:derives G(receipt(obs X)(w 3)(w 4)(w 1)D A B g))(ch:derives G(cm(box w)))(start:derives G(Eq(w 0)(Succ(w 3))))
 (local:derives G(anchor X P w N E b c n x))(origin:derives G(orig X N E fn arg T o))(selected:derives G(picked(box w)c fn))
 (mp:derives G(rankmodel p))(room:derives G(Le(ArithmeticRankStampWitness.carrier(obs X))(p 1)))
 (ty:derives G(typed(obs X)(w 3)D(w 5)V))(mark:derives G(payload X(w 3)D(w 5)(w 7)(w 6)hf))(lambda:derives G(Eq(w 5)(lam A t)))
 (paid:derives G(grades(obs X)(w 3)D A B ca av cb bv))(actual:derives G(reading(src X)(w 3)(w 5)(w 6)av bv)):
 derives G(request p(w 3)(w 5)(w 6)(o 3)(o 5)).
Proof.
 eapply answer;[exact mx|exact mp|exact room|exact ty|exact mark|exact lambda|exact paid|
 exact(at_anchor _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mx root ch start local origin selected)|exact actual].
Qed.
Local Abbreviation book:=ArithmeticFusedSelectedTypedMarkQuery.book. Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap.
Theorem neutral G X Z P w p N E b c n x fn arg T o D A B g hf
 (mx:derives G(ready X))(root:derives G(receipt(obs X)(w 3)(w 4)(w 1)D A B g))(ch:derives G(cm(box w)))(start:derives G(Eq(w 0)(Succ(w 3))))
 (local:derives G(anchor X P w N E b c n x))(origin:derives G(orig X N E fn arg T o))(selected:derives G(picked(box w)c fn))
 (mp:derives G(rankmodel p))(room:derives G(Le(ArithmeticRankStampWitness.carrier(obs X))(p 1)))(slots:derives G(book X Z w(p 31)))(bound:p 30=cap X w)
 (ty:derives G(typed(obs X)(w 3)D(w 5)(pi A B)))(mark:derives G(signed X Z(w 3)D(w 5)(pi A B)(w 7)(w 6)hf))(rigid:derives G(Not(shape true(w 5)))):
 derives G(request p(w 3)(w 5)(w 6)(o 3)(o 5)).
Proof.
 pose(paid:=at_anchor _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mx root ch start local origin selected).
 pose(row:=ArithmeticFusedSelectedTypedMarkRegister.register _ _ _ _ _ _ _ _ _ _ mx mp room ty(and_left _ _ _ mark)).
 eapply ArithmeticFusedOccurrenceCopyShiftQuery.source;[exact(ArithmeticRankedCompactRows.field _ _ _ _ _ _ _ _ 1 row)|exact(ArithmeticRankedCompactRows.field _ _ _ _ _ _ _ _ 2 row)|exact(ArithmeticRankedCompactRows.field _ _ _ _ _ _ _ _ 3 row)|].
 apply ArithmeticFusedOccurrenceCopyCanonicalQuery.at_neutral;[|exact rigid].
 eapply ArithmeticFusedSelectedTypedMarkLookup.issue;[exact slots|exact bound|exact ty|exact(and_left _ _ _ mark)|exact(and_right _ _ _ mark)|exact paid].
Qed.
End ArithmeticFusedPathDeclarationSelectedQuery.
Print Assumptions ArithmeticFusedPathDeclarationSelectedQuery.lambda.
Print Assumptions ArithmeticFusedPathDeclarationSelectedQuery.neutral.
