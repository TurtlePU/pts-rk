(** The operator of a reached application identifies the entire original
    declaration classifier, through both the retained prefix and the
    binders traversed inside the copied term. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer ArithmeticNormalizedProgram ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationLookupProvider ArithmeticFusedPathDeclarationLookupOffset ArithmeticFusedPathDeclarationAllocation
 ArithmeticFusedPathDeclarationSourceGrade ArithmeticFusedPathDeclarationSelectedSort ArithmeticFusedPathDeclarationSourcePrefix ArithmeticFusedPathDeclarationProductTransport
 ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicTargetWindow ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicOffsetSite
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedDeclarationTransport ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetSetup ArithmeticTypingOffsetParameters
 ArithmeticTypedOffsetPrefix ArithmeticTypedSourcePackets ArithmeticOriginalApplicationOccurrences ArithmeticRankStampNodes ArithmeticWorkerBodyLabelledLambda
 ArithmeticTermTowerBounds ArithmeticDiscreteOrder ArithmeticFactTransport ArithmeticModelCarrier ArithmeticDigitBounds ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticSourceModelWitnesses ArithmeticProjectedBinderOffsets ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks
 ArithmeticOffsetShiftNodeView ArithmeticTypingOffsetOperations.
Module ArithmeticFusedPathDeclarationSelectedSpine.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters. Module H:=ArithmeticFusedPathDeclarationHead.ArithmeticFusedPathDeclarationHead.
Module S0:=ArithmeticFusedPathDeclarationSourcePrefix.ArithmeticFusedPathDeclarationSourcePrefix. Module Pr:=ArithmeticFusedPathDeclarationProductTransport.ArithmeticFusedPathDeclarationProductTransport.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation pi:=(binary TPi). Local Abbreviation var:=(unary TVar). Local Abbreviation srt:=(unary TSort).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation src:=ArithmeticSelectedDeclarationTransport.source. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset. Local Abbreviation pre:=ArithmeticTypedOffsetPrefix.state. Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation wide:=ArithmeticFusedPathDeclarationAllocation.wide. Local Abbreviation pt:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation get Q C k T:=(fact(syntax_table Q)(Succ(syntax_bound Q))Lookup[C;k;T]). Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption]. Local Ltac take m h law:=let v:=fresh in pose proof(m _ h)as v;rewrite law in v;exact v.
Local Opaque iterate.
Definition local_offset G X n k C d N E f x T o c Y g (mx:derives G(ready X))(decl:derives G(get(obs X)C k Y))(form:derives G(ty(obs X)(Succ n)C Y(srt g)))
 (ctx:derives G(pre(prefixes X)(Succ n)C d E))(depth:derives G(Eq(Add(Succ n)d)N))
 (origin:derives G(orig X N E f x T o))(head:derives G(Eq f(var c)))(selected:derives G(num(obs X)c(Add k d))):
 derives G(off(prefixes X)Zero d Y(pi(o 0)(o 1))).
Proof.
 pose(typ:=and_left _ _ _ origin). pose(fn:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ typ))).
 pose(mq:=and_left _ _ _ mx). pose(frame:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ mx))). pose(incl:=and_left _ _ _ (and_right _ _ _ frame)).
 pose(up:=symmetry _ _ _ depth). assert(subj:derives G(ty(obs X)(Add(Succ n)d)E(var c)(pi(o 0)(o 1))))by(eapply ArithmeticFactTransport.transport;[|exact fn];eqs).
 pose(sc:=ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1 fn). pose(nmax:=ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 fn).
 pose(bnd:=transitive _ _ _ _ (right_equality _ _ _ _ depth(ArithmeticDigitBounds.extend_left _ _ _))(transitive _ _ _ _ nmax(and_right _ _ _ (and_right _ _ _ frame)))).
 exact(ArithmeticFusedPathDeclarationLookupOffset.lookup_at G(prefixes X)(obs X)(Succ n)C d E k c Y(srt g)(pi(o 0)(o 1))
 (and_left _ _ _ frame)(ArithmeticTypedSourceTransfer.joint _ _ mq)bnd(ArithmeticSelectedDeclarationTransport.enough _ _ _ _ frame sc)ctx
 (ArithmeticTypedSourceTransfer.numeric _ _ _ Lookup _ incl decl)(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ incl form)subj selected).
Qed.
Definition formed G Q F T A v r p q root s D C K Y (base:H.basis G Q F T A(wide v)v r p q root s D C)
 (mx:derives G(conditions K))(size:derives G(Le(syntax_bound K)(iterate 433 v)))(lk:derives G(get K(s 1)(s 2)Y))(offset:derives G(off F Zero(Succ(s 2))(r 3)Y)):
 derives G(And(get(dst F T A)(s 1)(s 2)Y)(ty(dst F T A)(Succ(s 0))(s 1)Y(srt(r 7)))).
Proof.
 pose(cfg:=H.ready base). pose(mf:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ cfg)))).
 pose(st:=and_left _ _ _ (H.physical base)). pose(hit:=and_left _ _ _ (and_right _ _ _ (H.physical base))). pose(bx:=ArithmeticFusedSymbolicTargetWindow.fields _ _ _ _ _ st).
 pose(cap:=and_left _ _ _ (and_right _ _ _ bx)). pose(rc:=transitive _ _ _ _ (ArithmeticFusedPathDeclarationSelectedSort.context_order _ _ _ _ _ _ _ _ hit)cap).
 pose(prefix:=S0.travel _ _ _ _ _ _ _ _ _ _ _ _ _ cfg(and_left _ _ _ (H.start base))(H.cut0 base)(H.ctx base)rc hit).
 pose(op:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ st)))))).
 pose(room:=ArithmeticFusedPathDeclarationSourceGrade.amount _ _ _ _ _ _ _ _ cfg(ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Substitute[s 2;s 3;s 4;s 6]0 op))).
 pose(pay:=transitive _ _ _ _ size(transitive _ _ _ _ (height_monotone 433 3413 ltac:(lia) G v)(and_left _ _ _ (H.funds base)))).
 pose(start:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ cfg))))).
 pose(depth:=ArithmeticFusedSymbolicVariableDepth.lift G(r 0)(s 2)(s 0)(Succ(s 2))(Succ(s 0))(and_left _ _ _ prefix)(eq_reflexivity _ _)(eq_reflexivity _ _)).
 apply and_intro;[exact(ArithmeticModelCarrier.original_fact G(syntax_bound K)(O.out_bound F)(syntax_table K)(O.out_original F)Lookup[s 1;s 2;Y]pay
 (original_model _ _ mx)(original_model _ _ (and_left _ _ _ (and_right _ _ _ cfg)))lk)|].
 pose(t:=ArithmeticFusedPathDeclarationSourceGrade.offset_type G F(r 0)(r 1)(r 3)(r 7)(r 8)(Succ(s 2))(s 1)Y mf
 (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ start)))(and_right _ _ _ (and_right _ _ _ start))(and_right _ _ _ prefix)offset room(S0.room _ _ _ _ _ _ _ _ cfg cap)).
 eapply ArithmeticFactTransport.transport;[|exact t];eqs.
Qed.

Theorem through G Q F T A v r p q root s D C V0 P R W B d N E f x U o c Z (X:=Settings(dst F T A)P R W B)
 (base:H.basis G Q F T A(wide v)v r p q root s D C)(hit:derives G(pt Q F r(s 0)(s 2)(s 1)D(s 3)V0))
 (mx:derives G(ready X))(ctx:derives G(pre(prefixes X)(Succ(s 0))(s 1)d E))(depth:derives G(Eq(Add(Succ(s 0))d)N))
 (origin:derives G(orig X N E f x U o))(head:derives G(Eq f(var c)))(selected:derives G(num(obs X)c(Add(s 2)d)))
 (use:forall J z Y,mv G J z->derives J(get(obs(ren z X))(rn z(s 1))(rn z(s 2))Y)->derives J(ty(obs(ren z X))(Succ(rn z(s 0)))(rn z(s 1))Y(srt(rn z(r 7))))->
 derives J(off(O.rename_parameters z F)Zero(Succ(rn z(s 2)))(rn z(r 3))Y)->
 derives J(off(O.rename_parameters z F)Zero(rn z(s 2))(rn z(r 3))(rn z V0))->
 derives J(off(prefixes(ren z X))Zero(rn z d)Y(pi(rn z(o 0))(rn z(o 1))))->derives J(rename_formula z Z)):derives G Z.
Proof.
 eapply(ArithmeticFusedPathDeclarationLookupProvider.provide _ _ _ _ _ _ _ _ _ _ _ _ _ _ base).
 intros J z K Y m room cap lk direct.
 pose(b:=H.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m base);rewrite ArithmeticFusedPathDeclarationAllocation.wide_ren in b.
 pose(localdeclare:=formed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b room cap lk direct).
 pose proof(m _ hit)as pt0;rewrite ArithmeticFusedSymbolicOffsetEvidence.point_ren in pt0.
 pose(target:=and_right _ _ _ (and_right _ _ _ (and_left _ _ _ pt0))).
 pose proof(m _ head)as literal;cbn[rename_formula]in literal;rewrite ArithmeticArgumentPruning.unary_rename in literal.
 eapply(use J z Y m);[exact(and_left _ _ _ localdeclare)|exact(and_right _ _ _ localdeclare)|exact direct|exact target|].
 eapply(local_offset J(ren z X)(rn z(s 0))(rn z(s 2))(rn z(s 1))(rn z d)(rn z N)(rn z E)(rn z f)(rn z x)(rn z U)(fun i=>rn z(o i))(rn z c)Y(rn z(r 7)));
 first[exact(and_left _ _ _ localdeclare)|exact(and_right _ _ _ localdeclare)|exact(m _ depth)|exact literal|take m selected ArithmeticWorkerBodyLabelledLambda.number_rename|
 take m mx ArithmeticSelectedStampLeaves.ready_ren|take m ctx ArithmeticTypedOffsetPrefix.state_rename|take m origin ArithmeticOriginalApplicationOccurrences.origin_ren].
Qed.
End ArithmeticFusedPathDeclarationSelectedSpine.
Print Assumptions ArithmeticFusedPathDeclarationSelectedSpine.through.
