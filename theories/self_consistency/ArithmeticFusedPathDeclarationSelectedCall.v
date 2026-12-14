(** At an original signed application under a typed prefix, the selected
    variable's actual two prices type the replacement product in its
    own context. The mark observer is the physical captured checker. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedProgram ArithmeticTypedSourceTransfer
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedDeclarationTransport ArithmeticTypingOffsetParameters ArithmeticTypedOffsetPrefix ArithmeticRankedCopiedPrefix
 ArithmeticRankedLookupInterfaces ArithmeticRankStampNodes ArithmeticWorkerBodyLabelledLambda ArithmeticOriginalApplicationOccurrences ArithmeticApplicationGradeDecoration
 ArithmeticFusedPathDeclarationProductReceipt ArithmeticFusedPathDeclarationRootProduct ArithmeticSourceModelWitnesses ArithmeticDigitBounds ArithmeticCallCongruence ArithmeticNaturalInjectivity
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticFusedPathDeclarationSelectedProduct ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence
 ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationAllocation.
Module ArithmeticFusedPathDeclarationSelectedCall.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Module R:=ArithmeticFusedPathDeclarationProductReceipt.ArithmeticFusedPathDeclarationProductReceipt. Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module H:=ArithmeticFusedPathDeclarationHead.ArithmeticFusedPathDeclarationHead.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation pre:=ArithmeticTypedOffsetPrefix.state.
Local Abbreviation var:=(unary TVar). Local Abbreviation pi:=(binary TPi). Local Abbreviation srt:=(unary TSort).
Local Abbreviation ranks:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation num:=ArithmeticWorkerBodyLabelledLambda.number.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation pt:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation wide:=ArithmeticFusedPathDeclarationAllocation.wide.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption]. Local Ltac take m h law:=let e:=fresh in pose proof(m _ h)as e;rewrite law in e;exact e.
Definition recode G Q n D U a i c x (mq:derives G(conditions Q))(old:derives G(sorted Q n D U a i))(new:derives G(num Q c x))(same:derives G(Eq x i)):
 derives G(sorted Q n D U c x).
Proof.
 assert(price:derives G(num Q c i))by(eapply ArithmeticFactTransport.transport;[|exact new];eqs).
 pose(code:=ArithmeticNaturalInjectivity.natural_injective _ _ _ _ _ _ (original_model _ _ mq)(and_right _ _ _ old)price).
 apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ old)];repeat first[split|exact tt|apply eq_reflexivity|apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact code]]|exact new].
Qed.
Definition variable_fields G X n k C D L B g U V a i b j d N E c U1 V1 a1 i1 b1 j1
 (mx:derives G(ready X))(root:derives G(R.fields(obs X)n k C D L B g U V a i b j))
 (ctx:derives G(pre(prefixes X)(Succ n)C d E))(depth:derives G(Eq(Add(Succ n)d)N))
 (fn:derives G(ty(obs X)N E(var c)(pi U1 V1)))(gr:derives G(ranks(obs X)N E U1 V1 a1 i1 b1 j1))(selected:derives G(num(obs X)c(Add k d))):
 derives G(ranks(obs X)n D L B a1  i1  b1  j1 ).
Proof.
 pose(mq:=and_left _ _ _ mx). pose(frame:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ mx))). pose(incl:=and_left _ _ _ (and_right _ _ _ frame)).
 pose(up:=symmetry _ _ _ depth). assert(subj:derives G(ty(obs X)(Add(Succ n)d)E(var c)(pi U1  V1 )))by(eapply ArithmeticFactTransport.transport;[|exact fn];eqs).
 pose(local:=ArithmeticFusedPathDeclarationRootProduct.retime _ _ _ _ _ _ _ _ _ _ _ up gr).
 pose(sc:=ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1 fn). pose(nmax:=ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 fn).
 pose(bnd:=transitive _ _ _ _ (right_equality _ _ _ _ depth(ArithmeticDigitBounds.extend_left _ _ _))(transitive _ _ _ _ nmax(and_right _ _ _ (and_right _ _ _ frame)))).
 pose(fields:=and_right _ _ _ root). pose(pair:=and_right _ _ _ fields). pose(left:=and_left _ _ _ pair). pose(right:=and_right _ _ _ pair).
 pose(match0:=ArithmeticRankedCopiedPrefix.matches G(prefixes X)(obs X)(Succ n)C d E k c U V U1  V1 a i b j a1  i1  b1  j1 g
 (and_left _ _ _ frame)(ArithmeticTypedSourceTransfer.joint _ _ mq)bnd(ArithmeticSelectedDeclarationTransport.enough _ _ _ _ frame sc)ctx
 (ArithmeticTypedSourceTransfer.numeric _ _ _ Lookup _ incl(and_left _ _ _ root))(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ incl(and_left _ _ _ fields))
 (ArithmeticRankedLookupInterfaces.copy _ _ _ _ _ _ _ _ _ _ _ incl left)subj selected local).
 apply and_intro;eapply recode;[exact mq|exact(and_left _ _ _ right)|exact(and_right _ _ _ (and_left _ _ _ gr))|exact(and_left _ _ _ match0)|
 exact mq|exact(and_right _ _ _ right)|exact(and_right _ _ _ (and_right _ _ _ gr))|exact(and_right _ _ _ match0)].
Qed.
Theorem variable G X n k C D L B g d N E c U1 V1 a1 i1 b1 j1
 (mx:derives G(ready X))(root:derives G(R.receipt(obs X)n k C D L B g))(ctx:derives G(pre(prefixes X)(Succ n)C d E))(depth:derives G(Eq(Add(Succ n)d)N))
 (fn:derives G(ty(obs X)N E(var c)(pi U1 V1)))(gr:derives G(ranks(obs X)N E U1 V1 a1 i1 b1 j1))(selected:derives G(num(obs X)c(Add k d))):
 derives G(ranks(obs X)n D L B a1 i1 b1 j1).
Proof.
 eapply R.open0;[exact root|];intros J f U V a i b j m fields;rewrite ArithmeticRankedLookupInterfaces.grades_ren.
 pose proof(m _ fn)as typed;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename in typed.
 eapply(variable_fields J(ren f X)(rn f n)(rn f k)(rn f C)(rn f D)(rn f L)(rn f B)(rn f g)U V a i b j(rn f d)(rn f N)(rn f E)(rn f c)(rn f U1)(rn f V1)(rn f a1)(rn f i1)(rn f b1)(rn f j1));
 first[exact fields|exact(m _ depth)|exact typed|take m mx ArithmeticSelectedStampLeaves.ready_ren|take m ctx ArithmeticTypedOffsetPrefix.state_rename|
 take m gr ArithmeticRankedLookupInterfaces.grades_ren|take m selected ArithmeticWorkerBodyLabelledLambda.number_rename].
Qed.
Definition at_fields G X n k C D L B g U V a i b j d N E f x T o c
 (mx:derives G(ready X))(root:derives G(R.fields(obs X)n k C D L B g U V a i b j))
 (ctx:derives G(pre(prefixes X)(Succ n)C d E))(depth:derives G(Eq(Add(Succ n)d)N))
 (origin:derives G(orig X N E f x T o))(head:derives G(Eq f(var c)))(selected:derives G(num(obs X)c(Add k d))):
 derives G(ranks(obs X)n D L B(o 2)(o 3)(o 4)(o 5)).
Proof.
 pose(typ:=and_left _ _ _ origin). pose(fn:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ typ))). pose(gr:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ typ)))).
 assert(typed:derives G(ty(obs X)N E(var c)(pi(o 0)(o 1))))by(eapply ArithmeticFactTransport.transport;[|exact fn];eqs).
 exact(variable_fields _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mx root ctx depth typed gr selected).
Qed.
Theorem at_application G X n k C D L B g d N E f x T o c
 (mx:derives G(ready X))(root:derives G(R.receipt(obs X)n k C D L B g))(ctx:derives G(pre(prefixes X)(Succ n)C d E))(depth:derives G(Eq(Add(Succ n)d)N))
 (origin:derives G(orig X N E f x T o))(head:derives G(Eq f(var c)))(selected:derives G(num(obs X)c(Add k d))):
 derives G(ranks(obs X)n D L B(o 2)(o 3)(o 4)(o 5)).
Proof.
 eapply R.open0;[exact root|];intros J z U V a i b j m fields;rewrite ArithmeticRankedLookupInterfaces.grades_ren.
 pose proof(m _ head)as hd;cbn[rename_formula]in hd;rewrite ArithmeticArgumentPruning.unary_rename in hd.
 eapply(at_fields J(ren z X)(rn z n)(rn z k)(rn z C)(rn z D)(rn z L)(rn z B)(rn z g)U V a i b j(rn z d)(rn z N)(rn z E)(rn z f)(rn z x)(rn z T)(fun i=>rn z(o i))(rn z c));
 first[exact fields|exact(m _ depth)|exact hd|take m mx ArithmeticSelectedStampLeaves.ready_ren|take m ctx ArithmeticTypedOffsetPrefix.state_rename|
 take m origin ArithmeticOriginalApplicationOccurrences.origin_ren|take m selected ArithmeticWorkerBodyLabelledLambda.number_rename].
Qed.
Theorem captured G Q F T A v r p q root s D C V0 L B S W R0 H0 d N E f x U o c (X:=Settings(dst F T A)S W R0 H0)
 (base:H.basis G Q F T A(wide v)v r p q root s D C)(point:derives G(pt Q F r(s 0)(s 2)(s 1)D(s 3)V0))(product:derives G(Eq V0(pi L B)))
 (mx:derives G(ready X))(ctx:derives G(pre(prefixes X)(Succ(s 0))(s 1)d E))(depth:derives G(Eq(Add(Succ(s 0))d)N))
 (origin:derives G(orig X N E f x U o))(head:derives G(Eq f(var c)))(selected:derives G(num(obs X)c(Add(s 2)d))):
 derives G(ranks(obs X)(s 0)D L B(o 2)(o 3)(o 4)(o 5)).
Proof. eapply at_application;[exact mx|exact(ArithmeticFusedPathDeclarationSelectedProduct.physical _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ base point product)|exact ctx|exact depth|exact origin|exact head|exact selected]. Qed.
End ArithmeticFusedPathDeclarationSelectedCall.
Print Assumptions ArithmeticFusedPathDeclarationSelectedCall.captured.
